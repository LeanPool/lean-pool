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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P004

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock332.B0009 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1120


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 275), mark6, mark275, template61, [
      (EN.Certificate.SharedKeys.v11267, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 276), mark6, mark276, template61, [
       (EN.Certificate.SharedKeys.v11339, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 278), mark6, mark278, template61, [
       (EN.Certificate.SharedKeys.v11326, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 280), mark6, mark280, template61, [
       (EN.Certificate.SharedKeys.v11332, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 281), mark6, mark281, template62, [
       (EN.Certificate.SharedKeys.v11486, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 282), mark6, mark282, template62, [
       (EN.Certificate.SharedKeys.v11493, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 284), mark6, mark284, template62, [
       (EN.Certificate.SharedKeys.v11499, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 285), mark6, mark285, template62, [
       (EN.Certificate.SharedKeys.v11524, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 287), mark6, mark287, template62, [
       (EN.Certificate.SharedKeys.v11504, maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 288), mark6, mark288, template62, [
       (EN.Certificate.SharedKeys.v11511, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 290), mark6, mark290, template62, [
       (EN.Certificate.SharedKeys.v11517, maskMove72)]⟩,
     ⟨(blockIndex 6), (blockIndex 291), mark6, mark291, template63, [
       (EN.Certificate.SharedKeys.v11641, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 292), mark6, mark292, template63, [
       (EN.Certificate.SharedKeys.v11648, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 294), mark6, mark294, template63, [
       (EN.Certificate.SharedKeys.v11654, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 295), mark6, mark295, template63, [
       (EN.Certificate.SharedKeys.v11616, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 296), mark6, mark296, template63, [
       (EN.Certificate.SharedKeys.v11679, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 298), mark6, mark298, template63, [
       (EN.Certificate.SharedKeys.v11659, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 299), mark6, mark299, template63, [
       (EN.Certificate.SharedKeys.v11666, maskMove76)]⟩,
     ⟨(blockIndex 6), (blockIndex 301), mark6, mark301, template63, [
       (EN.Certificate.SharedKeys.v11672, maskMove76)]⟩,
     ⟨(blockIndex 7), (blockIndex 7), mark7, mark7, template64, [
       (EN.Certificate.SharedKeys.v16001, maskMove80), (EN.Certificate.SharedKeys.v16834,
       maskMove853)]⟩,
     ⟨(blockIndex 7), (blockIndex 8), mark7, mark8, template65, [
       (EN.Certificate.SharedKeys.v04137, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), mark7, mark9, template64, [
       (EN.Certificate.SharedKeys.v16002, maskMove80), (EN.Certificate.SharedKeys.v16836,
       maskMove853)]⟩,
     ⟨(blockIndex 7), (blockIndex 12), mark7, mark12, template65, [
       (EN.Certificate.SharedKeys.v04143, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 13), mark7, mark13, template64, [
       (EN.Certificate.SharedKeys.v16003, maskMove80), (EN.Certificate.SharedKeys.v16837,
       maskMove853)]⟩,
     ⟨(blockIndex 7), (blockIndex 14), mark7, mark14, template64, [
       (EN.Certificate.SharedKeys.v16003, maskMove83), (EN.Certificate.SharedKeys.v16835,
       maskMove854)]⟩,
     ⟨(blockIndex 7), (blockIndex 15), mark7, mark15, template65, [
       (EN.Certificate.SharedKeys.v04149, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 16), mark7, mark16, template64, [
       (EN.Certificate.SharedKeys.v16004, maskMove80), (EN.Certificate.SharedKeys.v16838,
       maskMove853)]⟩,
     ⟨(blockIndex 7), (blockIndex 19), mark7, mark19, template66, [
       (EN.Certificate.SharedKeys.v04130, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 20), mark7, mark20, template67, [
       (EN.Certificate.SharedKeys.v16046, maskMove85), (EN.Certificate.SharedKeys.v17135,
       maskMove855)]⟩,
     ⟨(blockIndex 7), (blockIndex 21), mark7, mark21, template66, [
       (EN.Certificate.SharedKeys.v04136, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), mark7, mark22, template67, [
       (EN.Certificate.SharedKeys.v16047, maskMove85), (EN.Certificate.SharedKeys.v17137,
       maskMove855)]⟩,
     ⟨(blockIndex 7), (blockIndex 25), mark7, mark25, template66, [
       (EN.Certificate.SharedKeys.v04142, maskMove2)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1120
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11200


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 108), mark61, mark108, template301, [
      (EN.Certificate.SharedKeys.v24365, maskMove188), (EN.Certificate.SharedKeys.v27120,
      maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 109), mark61, mark109, template301, [
       (EN.Certificate.SharedKeys.v24366, maskMove188), (EN.Certificate.SharedKeys.v27121,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 110), mark61, mark110, template301, [
       (EN.Certificate.SharedKeys.v24367, maskMove188), (EN.Certificate.SharedKeys.v27122,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 111), mark61, mark111, template301, [
       (EN.Certificate.SharedKeys.v24366, maskMove189), (EN.Certificate.SharedKeys.v27119,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 112), mark61, mark112, template301, [
       (EN.Certificate.SharedKeys.v24368, maskMove188), (EN.Certificate.SharedKeys.v27125,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 113), mark61, mark113, template301, [
       (EN.Certificate.SharedKeys.v24369, maskMove188), (EN.Certificate.SharedKeys.v27126,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 114), mark61, mark114, template301, [
       (EN.Certificate.SharedKeys.v24369, maskMove189), (EN.Certificate.SharedKeys.v27123,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), mark61, mark115, template301, [
       (EN.Certificate.SharedKeys.v24372, maskMove188), (EN.Certificate.SharedKeys.v27128,
       maskMove938)]⟩,
     ⟨(blockIndex 61), (blockIndex 116), mark61, mark116, template302, [
       (EN.Certificate.SharedKeys.v25793, maskMove240), (EN.Certificate.SharedKeys.v30519,
       maskMove985)]⟩,
     ⟨(blockIndex 61), (blockIndex 117), mark61, mark117, template302, [
       (EN.Certificate.SharedKeys.v25784, maskMove240), (EN.Certificate.SharedKeys.v30520,
       maskMove985)]⟩,
     ⟨(blockIndex 61), (blockIndex 118), mark61, mark118, template302, [
       (EN.Certificate.SharedKeys.v25794, maskMove240), (EN.Certificate.SharedKeys.v30521,
       maskMove985)]⟩,
     ⟨(blockIndex 61), (blockIndex 119), mark61, mark119, template302, [
       (EN.Certificate.SharedKeys.v25795, maskMove240), (EN.Certificate.SharedKeys.v30522,
       maskMove985)]⟩,
     ⟨(blockIndex 61), (blockIndex 120), mark61, mark120, template302, [
       (EN.Certificate.SharedKeys.v25796, maskMove240), (EN.Certificate.SharedKeys.v30523,
       maskMove985)]⟩,
     ⟨(blockIndex 61), (blockIndex 121), mark61, mark121, template302, [
       (EN.Certificate.SharedKeys.v25799, maskMove240), (EN.Certificate.SharedKeys.v30525,
       maskMove985)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), mark61, mark122, template302, [
       (EN.Certificate.SharedKeys.v25797, maskMove240), (EN.Certificate.SharedKeys.v30526,
       maskMove985)]⟩,
     ⟨(blockIndex 61), (blockIndex 123), mark61, mark123, template302, [
       (EN.Certificate.SharedKeys.v25801, maskMove240), (EN.Certificate.SharedKeys.v30528,
       maskMove985)]⟩,
     ⟨(blockIndex 61), (blockIndex 124), mark61, mark124, template303, [
       (EN.Certificate.SharedKeys.v25920, maskMove242), (EN.Certificate.SharedKeys.v30585,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), mark61, mark125, template303, [
       (EN.Certificate.SharedKeys.v25921, maskMove242), (EN.Certificate.SharedKeys.v30587,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), mark61, mark126, template303, [
       (EN.Certificate.SharedKeys.v25923, maskMove242), (EN.Certificate.SharedKeys.v30588,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), mark61, mark127, template303, [
       (EN.Certificate.SharedKeys.v25924, maskMove242), (EN.Certificate.SharedKeys.v30589,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), mark61, mark128, template303, [
       (EN.Certificate.SharedKeys.v25922, maskMove242), (EN.Certificate.SharedKeys.v30586,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 129), mark61, mark129, template303, [
       (EN.Certificate.SharedKeys.v25925, maskMove242), (EN.Certificate.SharedKeys.v30590,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 130), mark61, mark130, template303, [
       (EN.Certificate.SharedKeys.v25926, maskMove242), (EN.Certificate.SharedKeys.v30592,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), mark61, mark131, template303, [
       (EN.Certificate.SharedKeys.v25928, maskMove242), (EN.Certificate.SharedKeys.v30593,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 132), mark61, mark132, template303, [
       (EN.Certificate.SharedKeys.v25930, maskMove242), (EN.Certificate.SharedKeys.v30595,
       maskMove988)]⟩,
     ⟨(blockIndex 61), (blockIndex 133), mark61, mark133, template304, [
       (EN.Certificate.SharedKeys.v26652, maskMove253), (EN.Certificate.SharedKeys.v31017,
       maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 134), mark61, mark134, template304, [
       (EN.Certificate.SharedKeys.v26653, maskMove253), (EN.Certificate.SharedKeys.v31018,
       maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 135), mark61, mark135, template304, [
       (EN.Certificate.SharedKeys.v26654, maskMove253), (EN.Certificate.SharedKeys.v31019,
       maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 136), mark61, mark136, template304, [
       (EN.Certificate.SharedKeys.v26655, maskMove253), (EN.Certificate.SharedKeys.v31020,
       maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 137), mark61, mark137, template304, [
       (EN.Certificate.SharedKeys.v26656, maskMove253), (EN.Certificate.SharedKeys.v31022,
       maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 138), mark61, mark138, template304, [
       (EN.Certificate.SharedKeys.v26658, maskMove253), (EN.Certificate.SharedKeys.v31024,
       maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 139), mark61, mark139, template304, [
       (EN.Certificate.SharedKeys.v26657, maskMove253), (EN.Certificate.SharedKeys.v31021,
       maskMove1000)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11200
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11232


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 140), mark61, mark140, template304, [
      (EN.Certificate.SharedKeys.v26660, maskMove253), (EN.Certificate.SharedKeys.v31025,
      maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 141), mark61, mark141, template304, [
       (EN.Certificate.SharedKeys.v26662, maskMove253), (EN.Certificate.SharedKeys.v31027,
       maskMove1000)]⟩,
     ⟨(blockIndex 61), (blockIndex 142), mark61, mark142, template305, [
       (EN.Certificate.SharedKeys.v26905, maskMove255), (EN.Certificate.SharedKeys.v31095,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 143), mark61, mark143, template305, [
       (EN.Certificate.SharedKeys.v26906, maskMove255), (EN.Certificate.SharedKeys.v31097,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 144), mark61, mark144, template305, [
       (EN.Certificate.SharedKeys.v26908, maskMove255), (EN.Certificate.SharedKeys.v31098,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 145), mark61, mark145, template305, [
       (EN.Certificate.SharedKeys.v26909, maskMove255), (EN.Certificate.SharedKeys.v31099,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 146), mark61, mark146, template305, [
       (EN.Certificate.SharedKeys.v26907, maskMove255), (EN.Certificate.SharedKeys.v31096,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 147), mark61, mark147, template305, [
       (EN.Certificate.SharedKeys.v26910, maskMove255), (EN.Certificate.SharedKeys.v31101,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 148), mark61, mark148, template305, [
       (EN.Certificate.SharedKeys.v26912, maskMove255), (EN.Certificate.SharedKeys.v31103,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 149), mark61, mark149, template305, [
       (EN.Certificate.SharedKeys.v26911, maskMove255), (EN.Certificate.SharedKeys.v31100,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 150), mark61, mark150, template305, [
       (EN.Certificate.SharedKeys.v26914, maskMove255), (EN.Certificate.SharedKeys.v31104,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 151), mark61, mark151, template305, [
       (EN.Certificate.SharedKeys.v26916, maskMove255), (EN.Certificate.SharedKeys.v31106,
       maskMove1003)]⟩,
     ⟨(blockIndex 61), (blockIndex 152), mark61, mark152, template306, [
       (EN.Certificate.SharedKeys.v06404, maskMove19)]⟩,
     ⟨(blockIndex 61), (blockIndex 153), mark61, mark153, template307, [
       (EN.Certificate.SharedKeys.v24711, maskMove339), (EN.Certificate.SharedKeys.v28478,
       maskMove1085)]⟩,
     ⟨(blockIndex 61), (blockIndex 154), mark61, mark154, template306, [
       (EN.Certificate.SharedKeys.v06411, maskMove19)]⟩,
     ⟨(blockIndex 61), (blockIndex 155), mark61, mark155, template307, [
       (EN.Certificate.SharedKeys.v24716, maskMove339), (EN.Certificate.SharedKeys.v28479,
       maskMove1085)]⟩,
     ⟨(blockIndex 61), (blockIndex 156), mark61, mark156, template306, [
       (EN.Certificate.SharedKeys.v06418, maskMove19)]⟩,
     ⟨(blockIndex 61), (blockIndex 157), mark61, mark157, template307, [
       (EN.Certificate.SharedKeys.v24717, maskMove339), (EN.Certificate.SharedKeys.v28481,
       maskMove1085)]⟩,
     ⟨(blockIndex 61), (blockIndex 158), mark61, mark158, template306, [
       (EN.Certificate.SharedKeys.v06425, maskMove19)]⟩,
     ⟨(blockIndex 61), (blockIndex 159), mark61, mark159, template307, [
       (EN.Certificate.SharedKeys.v24715, maskMove339), (EN.Certificate.SharedKeys.v28480,
       maskMove1085)]⟩,
     ⟨(blockIndex 61), (blockIndex 160), mark61, mark160, template306, [
       (EN.Certificate.SharedKeys.v06432, maskMove19)]⟩,
     ⟨(blockIndex 61), (blockIndex 161), mark61, mark161, template307, [
       (EN.Certificate.SharedKeys.v24712, maskMove339), (EN.Certificate.SharedKeys.v28483,
       maskMove1085)]⟩,
     ⟨(blockIndex 61), (blockIndex 162), mark61, mark162, template306, [
       (EN.Certificate.SharedKeys.v06446, maskMove19)]⟩,
     ⟨(blockIndex 61), (blockIndex 163), mark61, mark163, template307, [
       (EN.Certificate.SharedKeys.v24714, maskMove339), (EN.Certificate.SharedKeys.v28484,
       maskMove1085)]⟩,
     ⟨(blockIndex 61), (blockIndex 164), mark61, mark164, template307, [
       (EN.Certificate.SharedKeys.v24718, maskMove339), (EN.Certificate.SharedKeys.v28486,
       maskMove1085)]⟩,
     ⟨(blockIndex 61), (blockIndex 165), mark61, mark165, template308, [
       (EN.Certificate.SharedKeys.v25192, maskMove342), (EN.Certificate.SharedKeys.v28588,
       maskMove1087)]⟩,
     ⟨(blockIndex 61), (blockIndex 166), mark61, mark166, template308, [
       (EN.Certificate.SharedKeys.v25194, maskMove342), (EN.Certificate.SharedKeys.v28590,
       maskMove1087)]⟩,
     ⟨(blockIndex 61), (blockIndex 167), mark61, mark167, template308, [
       (EN.Certificate.SharedKeys.v25195, maskMove342), (EN.Certificate.SharedKeys.v28592,
       maskMove1087)]⟩,
     ⟨(blockIndex 61), (blockIndex 168), mark61, mark168, template308, [
       (EN.Certificate.SharedKeys.v25193, maskMove342), (EN.Certificate.SharedKeys.v28591,
       maskMove1087)]⟩,
     ⟨(blockIndex 61), (blockIndex 169), mark61, mark169, template308, [
       (EN.Certificate.SharedKeys.v25193, maskMove343), (EN.Certificate.SharedKeys.v28589,
       maskMove1087)]⟩,
     ⟨(blockIndex 61), (blockIndex 170), mark61, mark170, template308, [
       (EN.Certificate.SharedKeys.v25196, maskMove342), (EN.Certificate.SharedKeys.v28594,
       maskMove1087)]⟩,
     ⟨(blockIndex 61), (blockIndex 171), mark61, mark171, template308, [
       (EN.Certificate.SharedKeys.v25198, maskMove342), (EN.Certificate.SharedKeys.v28595,
       maskMove1087)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11232
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11264


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 172), mark61, mark172, template308, [
      (EN.Certificate.SharedKeys.v25199, maskMove342), (EN.Certificate.SharedKeys.v28597,
      maskMove1087)]⟩,
     ⟨(blockIndex 61), (blockIndex 173), mark61, mark173, template309, [
       (EN.Certificate.SharedKeys.v24931, maskMove354), (EN.Certificate.SharedKeys.v29137,
       maskMove1094)]⟩,
     ⟨(blockIndex 61), (blockIndex 174), mark61, mark174, template309, [
       (EN.Certificate.SharedKeys.v24936, maskMove354), (EN.Certificate.SharedKeys.v29138,
       maskMove1094)]⟩,
     ⟨(blockIndex 61), (blockIndex 175), mark61, mark175, template309, [
       (EN.Certificate.SharedKeys.v24938, maskMove354), (EN.Certificate.SharedKeys.v29140,
       maskMove1094)]⟩,
     ⟨(blockIndex 61), (blockIndex 176), mark61, mark176, template309, [
       (EN.Certificate.SharedKeys.v24937, maskMove354), (EN.Certificate.SharedKeys.v29139,
       maskMove1094)]⟩,
     ⟨(blockIndex 61), (blockIndex 177), mark61, mark177, template309, [
       (EN.Certificate.SharedKeys.v24932, maskMove354), (EN.Certificate.SharedKeys.v29143,
       maskMove1094)]⟩,
     ⟨(blockIndex 61), (blockIndex 178), mark61, mark178, template309, [
       (EN.Certificate.SharedKeys.v24935, maskMove354), (EN.Certificate.SharedKeys.v29144,
       maskMove1094)]⟩,
     ⟨(blockIndex 61), (blockIndex 179), mark61, mark179, template309, [
       (EN.Certificate.SharedKeys.v24933, maskMove354), (EN.Certificate.SharedKeys.v29141,
       maskMove1094)]⟩,
     ⟨(blockIndex 61), (blockIndex 180), mark61, mark180, template309, [
       (EN.Certificate.SharedKeys.v24940, maskMove354), (EN.Certificate.SharedKeys.v29146,
       maskMove1094)]⟩,
     ⟨(blockIndex 61), (blockIndex 181), mark61, mark181, template310, [
       (EN.Certificate.SharedKeys.v25392, maskMove359), (EN.Certificate.SharedKeys.v29269,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 182), mark61, mark182, template310, [
       (EN.Certificate.SharedKeys.v25394, maskMove359), (EN.Certificate.SharedKeys.v29271,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 183), mark61, mark183, template310, [
       (EN.Certificate.SharedKeys.v25396, maskMove359), (EN.Certificate.SharedKeys.v29273,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 184), mark61, mark184, template310, [
       (EN.Certificate.SharedKeys.v25395, maskMove359), (EN.Certificate.SharedKeys.v29272,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 185), mark61, mark185, template310, [
       (EN.Certificate.SharedKeys.v25393, maskMove359), (EN.Certificate.SharedKeys.v29270,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 186), mark61, mark186, template310, [
       (EN.Certificate.SharedKeys.v25393, maskMove360), (EN.Certificate.SharedKeys.v29276,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 187), mark61, mark187, template310, [
       (EN.Certificate.SharedKeys.v25396, maskMove360), (EN.Certificate.SharedKeys.v29277,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 188), mark61, mark188, template310, [
       (EN.Certificate.SharedKeys.v25394, maskMove360), (EN.Certificate.SharedKeys.v29274,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 189), mark61, mark189, template310, [
       (EN.Certificate.SharedKeys.v25397, maskMove359), (EN.Certificate.SharedKeys.v29279,
       maskMove1096)]⟩,
     ⟨(blockIndex 61), (blockIndex 190), mark61, mark190, template311, [
       (EN.Certificate.SharedKeys.v27726, maskMove387), (EN.Certificate.SharedKeys.v31407,
       maskMove1134)]⟩,
     ⟨(blockIndex 61), (blockIndex 191), mark61, mark191, template311, [
       (EN.Certificate.SharedKeys.v27730, maskMove387), (EN.Certificate.SharedKeys.v31408,
       maskMove1134)]⟩,
     ⟨(blockIndex 61), (blockIndex 192), mark61, mark192, template311, [
       (EN.Certificate.SharedKeys.v27732, maskMove387), (EN.Certificate.SharedKeys.v31410,
       maskMove1134)]⟩,
     ⟨(blockIndex 61), (blockIndex 193), mark61, mark193, template311, [
       (EN.Certificate.SharedKeys.v27731, maskMove387), (EN.Certificate.SharedKeys.v31409,
       maskMove1134)]⟩,
     ⟨(blockIndex 61), (blockIndex 194), mark61, mark194, template311, [
       (EN.Certificate.SharedKeys.v27727, maskMove387), (EN.Certificate.SharedKeys.v31411,
       maskMove1134)]⟩,
     ⟨(blockIndex 61), (blockIndex 195), mark61, mark195, template311, [
       (EN.Certificate.SharedKeys.v27729, maskMove387), (EN.Certificate.SharedKeys.v31413,
       maskMove1134)]⟩,
     ⟨(blockIndex 61), (blockIndex 196), mark61, mark196, template311, [
       (EN.Certificate.SharedKeys.v27733, maskMove387), (EN.Certificate.SharedKeys.v31414,
       maskMove1134)]⟩,
     ⟨(blockIndex 61), (blockIndex 197), mark61, mark197, template311, [
       (EN.Certificate.SharedKeys.v27735, maskMove387), (EN.Certificate.SharedKeys.v31416,
       maskMove1134)]⟩,
     ⟨(blockIndex 61), (blockIndex 198), mark61, mark198, template312, [
       (EN.Certificate.SharedKeys.v28367, maskMove390), (EN.Certificate.SharedKeys.v31473,
       maskMove1137)]⟩,
     ⟨(blockIndex 61), (blockIndex 199), mark61, mark199, template312, [
       (EN.Certificate.SharedKeys.v28369, maskMove390), (EN.Certificate.SharedKeys.v31475,
       maskMove1137)]⟩,
     ⟨(blockIndex 61), (blockIndex 200), mark61, mark200, template312, [
       (EN.Certificate.SharedKeys.v28371, maskMove390), (EN.Certificate.SharedKeys.v31477,
       maskMove1137)]⟩,
     ⟨(blockIndex 61), (blockIndex 201), mark61, mark201, template312, [
       (EN.Certificate.SharedKeys.v28370, maskMove390), (EN.Certificate.SharedKeys.v31476,
       maskMove1137)]⟩,
     ⟨(blockIndex 61), (blockIndex 202), mark61, mark202, template312, [
       (EN.Certificate.SharedKeys.v28368, maskMove390), (EN.Certificate.SharedKeys.v31474,
       maskMove1137)]⟩,
     ⟨(blockIndex 61), (blockIndex 203), mark61, mark203, template312, [
       (EN.Certificate.SharedKeys.v28372, maskMove390), (EN.Certificate.SharedKeys.v31478,
       maskMove1137)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11264
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11296


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 204), mark61, mark204, template312, [
      (EN.Certificate.SharedKeys.v28374, maskMove390), (EN.Certificate.SharedKeys.v31480,
      maskMove1137)]⟩,
     ⟨(blockIndex 61), (blockIndex 205), mark61, mark205, template312, [
       (EN.Certificate.SharedKeys.v28375, maskMove390), (EN.Certificate.SharedKeys.v31481,
       maskMove1137)]⟩,
     ⟨(blockIndex 61), (blockIndex 206), mark61, mark206, template312, [
       (EN.Certificate.SharedKeys.v28376, maskMove390), (EN.Certificate.SharedKeys.v31483,
       maskMove1137)]⟩,
     ⟨(blockIndex 61), (blockIndex 207), mark61, mark207, template313, [
       (EN.Certificate.SharedKeys.v27868, maskMove403), (EN.Certificate.SharedKeys.v31769,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 208), mark61, mark208, template313, [
       (EN.Certificate.SharedKeys.v27873, maskMove403), (EN.Certificate.SharedKeys.v31770,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 209), mark61, mark209, template313, [
       (EN.Certificate.SharedKeys.v27875, maskMove403), (EN.Certificate.SharedKeys.v31772,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 210), mark61, mark210, template313, [
       (EN.Certificate.SharedKeys.v27874, maskMove403), (EN.Certificate.SharedKeys.v31771,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 211), mark61, mark211, template313, [
       (EN.Certificate.SharedKeys.v27869, maskMove403), (EN.Certificate.SharedKeys.v31774,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 212), mark61, mark212, template313, [
       (EN.Certificate.SharedKeys.v27872, maskMove403), (EN.Certificate.SharedKeys.v31776,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 213), mark61, mark213, template313, [
       (EN.Certificate.SharedKeys.v27870, maskMove403), (EN.Certificate.SharedKeys.v31773,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 214), mark61, mark214, template313, [
       (EN.Certificate.SharedKeys.v27876, maskMove403), (EN.Certificate.SharedKeys.v31777,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 215), mark61, mark215, template313, [
       (EN.Certificate.SharedKeys.v27878, maskMove403), (EN.Certificate.SharedKeys.v31779,
       maskMove1149)]⟩,
     ⟨(blockIndex 61), (blockIndex 216), mark61, mark216, template314, [
       (EN.Certificate.SharedKeys.v29039, maskMove405), (EN.Certificate.SharedKeys.v31847,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 217), mark61, mark217, template314, [
       (EN.Certificate.SharedKeys.v29041, maskMove405), (EN.Certificate.SharedKeys.v31849,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 218), mark61, mark218, template314, [
       (EN.Certificate.SharedKeys.v29043, maskMove405), (EN.Certificate.SharedKeys.v31851,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 219), mark61, mark219, template314, [
       (EN.Certificate.SharedKeys.v29042, maskMove405), (EN.Certificate.SharedKeys.v31850,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 220), mark61, mark220, template314, [
       (EN.Certificate.SharedKeys.v29040, maskMove405), (EN.Certificate.SharedKeys.v31848,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 221), mark61, mark221, template314, [
       (EN.Certificate.SharedKeys.v29040, maskMove406), (EN.Certificate.SharedKeys.v31853,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 222), mark61, mark222, template314, [
       (EN.Certificate.SharedKeys.v29043, maskMove406), (EN.Certificate.SharedKeys.v31855,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 223), mark61, mark223, template314, [
       (EN.Certificate.SharedKeys.v29041, maskMove406), (EN.Certificate.SharedKeys.v31852,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 224), mark61, mark224, template314, [
       (EN.Certificate.SharedKeys.v29044, maskMove405), (EN.Certificate.SharedKeys.v31856,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 225), mark61, mark225, template314, [
       (EN.Certificate.SharedKeys.v29045, maskMove405), (EN.Certificate.SharedKeys.v31858,
       maskMove1152)]⟩,
     ⟨(blockIndex 61), (blockIndex 226), mark61, mark226, template315, [
       (EN.Certificate.SharedKeys.v32210, maskMove507), (EN.Certificate.SharedKeys.v33374,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 227), mark61, mark227, template315, [
       (EN.Certificate.SharedKeys.v32211, maskMove507), (EN.Certificate.SharedKeys.v33375,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 228), mark61, mark228, template315, [
       (EN.Certificate.SharedKeys.v32212, maskMove507), (EN.Certificate.SharedKeys.v33376,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 229), mark61, mark229, template315, [
       (EN.Certificate.SharedKeys.v32213, maskMove507), (EN.Certificate.SharedKeys.v33377,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 230), mark61, mark230, template315, [
       (EN.Certificate.SharedKeys.v32216, maskMove507), (EN.Certificate.SharedKeys.v33382,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 231), mark61, mark231, template315, [
       (EN.Certificate.SharedKeys.v32218, maskMove507), (EN.Certificate.SharedKeys.v33383,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 232), mark61, mark232, template315, [
       (EN.Certificate.SharedKeys.v32214, maskMove507), (EN.Certificate.SharedKeys.v33379,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 233), mark61, mark233, template315, [
       (EN.Certificate.SharedKeys.v32215, maskMove507), (EN.Certificate.SharedKeys.v33380,
       maskMove1252)]⟩,
     ⟨(blockIndex 61), (blockIndex 234), mark61, mark234, template316, [
       (EN.Certificate.SharedKeys.v32276, maskMove510), (EN.Certificate.SharedKeys.v33452,
       maskMove1254)]⟩,
     ⟨(blockIndex 61), (blockIndex 235), mark61, mark235, template316, [
       (EN.Certificate.SharedKeys.v32277, maskMove510), (EN.Certificate.SharedKeys.v33453,
       maskMove1254)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11296
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11328


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 236), mark61, mark236, template316, [
      (EN.Certificate.SharedKeys.v32278, maskMove510), (EN.Certificate.SharedKeys.v33454,
      maskMove1254)]⟩,
     ⟨(blockIndex 61), (blockIndex 237), mark61, mark237, template316, [
       (EN.Certificate.SharedKeys.v32279, maskMove510), (EN.Certificate.SharedKeys.v33455,
       maskMove1254)]⟩,
     ⟨(blockIndex 61), (blockIndex 238), mark61, mark238, template316, [
       (EN.Certificate.SharedKeys.v32266, maskMove510), (EN.Certificate.SharedKeys.v33441,
       maskMove1254)]⟩,
     ⟨(blockIndex 61), (blockIndex 239), mark61, mark239, template316, [
       (EN.Certificate.SharedKeys.v32282, maskMove510), (EN.Certificate.SharedKeys.v33460,
       maskMove1254)]⟩,
     ⟨(blockIndex 61), (blockIndex 240), mark61, mark240, template316, [
       (EN.Certificate.SharedKeys.v32284, maskMove510), (EN.Certificate.SharedKeys.v33461,
       maskMove1254)]⟩,
     ⟨(blockIndex 61), (blockIndex 241), mark61, mark241, template316, [
       (EN.Certificate.SharedKeys.v32280, maskMove510), (EN.Certificate.SharedKeys.v33457,
       maskMove1254)]⟩,
     ⟨(blockIndex 61), (blockIndex 242), mark61, mark242, template316, [
       (EN.Certificate.SharedKeys.v32281, maskMove510), (EN.Certificate.SharedKeys.v33458,
       maskMove1254)]⟩,
     ⟨(blockIndex 61), (blockIndex 243), mark61, mark243, template317, [
       (EN.Certificate.SharedKeys.v32708, maskMove517), (EN.Certificate.SharedKeys.v33932,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 244), mark61, mark244, template317, [
       (EN.Certificate.SharedKeys.v32709, maskMove517), (EN.Certificate.SharedKeys.v33933,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 245), mark61, mark245, template317, [
       (EN.Certificate.SharedKeys.v32710, maskMove517), (EN.Certificate.SharedKeys.v33934,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 246), mark61, mark246, template317, [
       (EN.Certificate.SharedKeys.v32711, maskMove517), (EN.Certificate.SharedKeys.v33935,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 247), mark61, mark247, template317, [
       (EN.Certificate.SharedKeys.v32715, maskMove517), (EN.Certificate.SharedKeys.v33941,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 248), mark61, mark248, template317, [
       (EN.Certificate.SharedKeys.v32717, maskMove517), (EN.Certificate.SharedKeys.v33942,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 249), mark61, mark249, template317, [
       (EN.Certificate.SharedKeys.v32712, maskMove517), (EN.Certificate.SharedKeys.v33936,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 250), mark61, mark250, template317, [
       (EN.Certificate.SharedKeys.v32713, maskMove517), (EN.Certificate.SharedKeys.v33938,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 251), mark61, mark251, template317, [
       (EN.Certificate.SharedKeys.v32714, maskMove517), (EN.Certificate.SharedKeys.v33939,
       maskMove1260)]⟩,
     ⟨(blockIndex 61), (blockIndex 252), mark61, mark252, template318, [
       (EN.Certificate.SharedKeys.v32786, maskMove520), (EN.Certificate.SharedKeys.v33983,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 253), mark61, mark253, template318, [
       (EN.Certificate.SharedKeys.v32787, maskMove520), (EN.Certificate.SharedKeys.v33984,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 254), mark61, mark254, template318, [
       (EN.Certificate.SharedKeys.v32788, maskMove520), (EN.Certificate.SharedKeys.v33985,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 255), mark61, mark255, template318, [
       (EN.Certificate.SharedKeys.v32789, maskMove520), (EN.Certificate.SharedKeys.v33986,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 256), mark61, mark256, template318, [
       (EN.Certificate.SharedKeys.v32775, maskMove520), (EN.Certificate.SharedKeys.v33976,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 257), mark61, mark257, template318, [
       (EN.Certificate.SharedKeys.v32793, maskMove520), (EN.Certificate.SharedKeys.v33992,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 258), mark61, mark258, template318, [
       (EN.Certificate.SharedKeys.v32795, maskMove520), (EN.Certificate.SharedKeys.v33993,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 259), mark61, mark259, template318, [
       (EN.Certificate.SharedKeys.v32790, maskMove520), (EN.Certificate.SharedKeys.v33987,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 260), mark61, mark260, template318, [
       (EN.Certificate.SharedKeys.v32791, maskMove520), (EN.Certificate.SharedKeys.v33989,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 261), mark61, mark261, template318, [
       (EN.Certificate.SharedKeys.v32792, maskMove520), (EN.Certificate.SharedKeys.v33990,
       maskMove1263)]⟩,
     ⟨(blockIndex 61), (blockIndex 262), mark61, mark262, template319, [
       (EN.Certificate.SharedKeys.v33161, maskMove556), (EN.Certificate.SharedKeys.v34068,
       maskMove1324)]⟩,
     ⟨(blockIndex 61), (blockIndex 263), mark61, mark263, template319, [
       (EN.Certificate.SharedKeys.v33162, maskMove556), (EN.Certificate.SharedKeys.v34069,
       maskMove1324)]⟩,
     ⟨(blockIndex 61), (blockIndex 264), mark61, mark264, template319, [
       (EN.Certificate.SharedKeys.v33163, maskMove556), (EN.Certificate.SharedKeys.v34070,
       maskMove1324)]⟩,
     ⟨(blockIndex 61), (blockIndex 265), mark61, mark265, template319, [
       (EN.Certificate.SharedKeys.v33164, maskMove556), (EN.Certificate.SharedKeys.v34071,
       maskMove1324)]⟩,
     ⟨(blockIndex 61), (blockIndex 266), mark61, mark266, template319, [
       (EN.Certificate.SharedKeys.v33168, maskMove556), (EN.Certificate.SharedKeys.v34072,
       maskMove1324)]⟩,
     ⟨(blockIndex 61), (blockIndex 267), mark61, mark267, template319, [
       (EN.Certificate.SharedKeys.v33170, maskMove556), (EN.Certificate.SharedKeys.v34074,
       maskMove1324)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11328
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11360


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 268), mark61, mark268, template319, [
      (EN.Certificate.SharedKeys.v33165, maskMove556), (EN.Certificate.SharedKeys.v34030,
      maskMove1324)]⟩,
     ⟨(blockIndex 61), (blockIndex 269), mark61, mark269, template319, [
       (EN.Certificate.SharedKeys.v33166, maskMove556), (EN.Certificate.SharedKeys.v34051,
       maskMove1324)]⟩,
     ⟨(blockIndex 61), (blockIndex 270), mark61, mark270, template319, [
       (EN.Certificate.SharedKeys.v33167, maskMove556), (EN.Certificate.SharedKeys.v34060,
       maskMove1324)]⟩,
     ⟨(blockIndex 61), (blockIndex 271), mark61, mark271, template320, [
       (EN.Certificate.SharedKeys.v33239, maskMove558), (EN.Certificate.SharedKeys.v34159,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 272), mark61, mark272, template320, [
       (EN.Certificate.SharedKeys.v33240, maskMove558), (EN.Certificate.SharedKeys.v34160,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 273), mark61, mark273, template320, [
       (EN.Certificate.SharedKeys.v33241, maskMove558), (EN.Certificate.SharedKeys.v34161,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 274), mark61, mark274, template320, [
       (EN.Certificate.SharedKeys.v33242, maskMove558), (EN.Certificate.SharedKeys.v34162,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 275), mark61, mark275, template320, [
       (EN.Certificate.SharedKeys.v33228, maskMove558), (EN.Certificate.SharedKeys.v34109,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 276), mark61, mark276, template320, [
       (EN.Certificate.SharedKeys.v33246, maskMove558), (EN.Certificate.SharedKeys.v34163,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 277), mark61, mark277, template320, [
       (EN.Certificate.SharedKeys.v33248, maskMove558), (EN.Certificate.SharedKeys.v34165,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 278), mark61, mark278, template320, [
       (EN.Certificate.SharedKeys.v33243, maskMove558), (EN.Certificate.SharedKeys.v34121,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 279), mark61, mark279, template320, [
       (EN.Certificate.SharedKeys.v33244, maskMove558), (EN.Certificate.SharedKeys.v34142,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 280), mark61, mark280, template320, [
       (EN.Certificate.SharedKeys.v33245, maskMove558), (EN.Certificate.SharedKeys.v34151,
       maskMove1327)]⟩,
     ⟨(blockIndex 61), (blockIndex 281), mark61, mark281, template321, [
       (EN.Certificate.SharedKeys.v33831, maskMove566), (EN.Certificate.SharedKeys.v34250,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 282), mark61, mark282, template321, [
       (EN.Certificate.SharedKeys.v33832, maskMove566), (EN.Certificate.SharedKeys.v34251,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 283), mark61, mark283, template321, [
       (EN.Certificate.SharedKeys.v33833, maskMove566), (EN.Certificate.SharedKeys.v34252,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 284), mark61, mark284, template321, [
       (EN.Certificate.SharedKeys.v33834, maskMove566), (EN.Certificate.SharedKeys.v34253,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 285), mark61, mark285, template321, [
       (EN.Certificate.SharedKeys.v33839, maskMove566), (EN.Certificate.SharedKeys.v34254,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 286), mark61, mark286, template321, [
       (EN.Certificate.SharedKeys.v33841, maskMove566), (EN.Certificate.SharedKeys.v34256,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 287), mark61, mark287, template321, [
       (EN.Certificate.SharedKeys.v33835, maskMove566), (EN.Certificate.SharedKeys.v34200,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 288), mark61, mark288, template321, [
       (EN.Certificate.SharedKeys.v33836, maskMove566), (EN.Certificate.SharedKeys.v34212,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 289), mark61, mark289, template321, [
       (EN.Certificate.SharedKeys.v33837, maskMove566), (EN.Certificate.SharedKeys.v34233,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 290), mark61, mark290, template321, [
       (EN.Certificate.SharedKeys.v33838, maskMove566), (EN.Certificate.SharedKeys.v34242,
       maskMove1340)]⟩,
     ⟨(blockIndex 61), (blockIndex 291), mark61, mark291, template322, [
       (EN.Certificate.SharedKeys.v33886, maskMove569), (EN.Certificate.SharedKeys.v34355,
       maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 292), mark61, mark292, template322, [
       (EN.Certificate.SharedKeys.v33887, maskMove569), (EN.Certificate.SharedKeys.v34356,
       maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 293), mark61, mark293, template322, [
       (EN.Certificate.SharedKeys.v33888, maskMove569), (EN.Certificate.SharedKeys.v34357,
       maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 294), mark61, mark294, template322, [
       (EN.Certificate.SharedKeys.v33889, maskMove569), (EN.Certificate.SharedKeys.v34358,
       maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 295), mark61, mark295, template322, [
       (EN.Certificate.SharedKeys.v33878, maskMove569), (EN.Certificate.SharedKeys.v34292,
       maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 296), mark61, mark296, template322, [
       (EN.Certificate.SharedKeys.v33894, maskMove569), (EN.Certificate.SharedKeys.v34359,
       maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 297), mark61, mark297, template322, [
       (EN.Certificate.SharedKeys.v33896, maskMove569), (EN.Certificate.SharedKeys.v34361,
       maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 298), mark61, mark298, template322, [
       (EN.Certificate.SharedKeys.v33890, maskMove569), (EN.Certificate.SharedKeys.v34305,
       maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 299), mark61, mark299, template322, [
       (EN.Certificate.SharedKeys.v33891, maskMove569), (EN.Certificate.SharedKeys.v34317,
       maskMove1345)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11360
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11392


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 300), mark61, mark300, template322, [
      (EN.Certificate.SharedKeys.v33892, maskMove569), (EN.Certificate.SharedKeys.v34338,
      maskMove1345)]⟩,
     ⟨(blockIndex 61), (blockIndex 301), mark61, mark301, template322, [
       (EN.Certificate.SharedKeys.v33893, maskMove569), (EN.Certificate.SharedKeys.v34347,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 62), mark62, mark62, template298, [
       (EN.Certificate.SharedKeys.v19474, maskMove151), (EN.Certificate.SharedKeys.v23289,
       maskMove894)]⟩,
     ⟨(blockIndex 62), (blockIndex 63), mark62, mark63, template298, [
       (EN.Certificate.SharedKeys.v19475, maskMove151), (EN.Certificate.SharedKeys.v23290,
       maskMove894)]⟩,
     ⟨(blockIndex 62), (blockIndex 64), mark62, mark64, template298, [
       (EN.Certificate.SharedKeys.v19476, maskMove151), (EN.Certificate.SharedKeys.v23291,
       maskMove894)]⟩,
     ⟨(blockIndex 62), (blockIndex 65), mark62, mark65, template298, [
       (EN.Certificate.SharedKeys.v19477, maskMove151), (EN.Certificate.SharedKeys.v23292,
       maskMove894)]⟩,
     ⟨(blockIndex 62), (blockIndex 66), mark62, mark66, template298, [
       (EN.Certificate.SharedKeys.v19479, maskMove151), (EN.Certificate.SharedKeys.v23294,
       maskMove894)]⟩,
     ⟨(blockIndex 62), (blockIndex 67), mark62, mark67, template298, [
       (EN.Certificate.SharedKeys.v19478, maskMove152), (EN.Certificate.SharedKeys.v23293,
       maskMove895)]⟩,
     ⟨(blockIndex 62), (blockIndex 68), mark62, mark68, template298, [
       (EN.Certificate.SharedKeys.v19480, maskMove152), (EN.Certificate.SharedKeys.v23295,
       maskMove895)]⟩,
     ⟨(blockIndex 62), (blockIndex 69), mark62, mark69, template299, [
       (EN.Certificate.SharedKeys.v19661, maskMove153), (EN.Certificate.SharedKeys.v23371,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 70), mark62, mark70, template299, [
       (EN.Certificate.SharedKeys.v19671, maskMove153), (EN.Certificate.SharedKeys.v23379,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 71), mark62, mark71, template299, [
       (EN.Certificate.SharedKeys.v19673, maskMove153), (EN.Certificate.SharedKeys.v23381,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 72), mark62, mark72, template299, [
       (EN.Certificate.SharedKeys.v19674, maskMove153), (EN.Certificate.SharedKeys.v23382,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 73), mark62, mark73, template299, [
       (EN.Certificate.SharedKeys.v19672, maskMove153), (EN.Certificate.SharedKeys.v23380,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 74), mark62, mark74, template299, [
       (EN.Certificate.SharedKeys.v19675, maskMove153), (EN.Certificate.SharedKeys.v23383,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 75), mark62, mark75, template299, [
       (EN.Certificate.SharedKeys.v19678, maskMove153), (EN.Certificate.SharedKeys.v23386,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 76), mark62, mark76, template299, [
       (EN.Certificate.SharedKeys.v19676, maskMove153), (EN.Certificate.SharedKeys.v23384,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 77), mark62, mark77, template299, [
       (EN.Certificate.SharedKeys.v19679, maskMove153), (EN.Certificate.SharedKeys.v23387,
       maskMove896)]⟩,
     ⟨(blockIndex 62), (blockIndex 100), mark62, mark100, template300, [
       (EN.Certificate.SharedKeys.v24243, maskMove186), (EN.Certificate.SharedKeys.v27021,
       maskMove936)]⟩,
     ⟨(blockIndex 62), (blockIndex 101), mark62, mark101, template300, [
       (EN.Certificate.SharedKeys.v24244, maskMove186), (EN.Certificate.SharedKeys.v27022,
       maskMove937)]⟩,
     ⟨(blockIndex 62), (blockIndex 102), mark62, mark102, template300, [
       (EN.Certificate.SharedKeys.v24245, maskMove186), (EN.Certificate.SharedKeys.v27023,
       maskMove936)]⟩,
     ⟨(blockIndex 62), (blockIndex 103), mark62, mark103, template300, [
       (EN.Certificate.SharedKeys.v24246, maskMove186), (EN.Certificate.SharedKeys.v27026,
       maskMove936)]⟩,
     ⟨(blockIndex 62), (blockIndex 104), mark62, mark104, template300, [
       (EN.Certificate.SharedKeys.v24247, maskMove186), (EN.Certificate.SharedKeys.v27027,
       maskMove936)]⟩,
     ⟨(blockIndex 62), (blockIndex 105), mark62, mark105, template300, [
       (EN.Certificate.SharedKeys.v24248, maskMove186), (EN.Certificate.SharedKeys.v27024,
       maskMove936)]⟩,
     ⟨(blockIndex 62), (blockIndex 106), mark62, mark106, template300, [
       (EN.Certificate.SharedKeys.v24251, maskMove186), (EN.Certificate.SharedKeys.v27029,
       maskMove936)]⟩,
     ⟨(blockIndex 62), (blockIndex 107), mark62, mark107, template301, [
       (EN.Certificate.SharedKeys.v24365, maskMove188), (EN.Certificate.SharedKeys.v27120,
       maskMove938)]⟩,
     ⟨(blockIndex 62), (blockIndex 108), mark62, mark108, template301, [
       (EN.Certificate.SharedKeys.v24373, maskMove188), (EN.Certificate.SharedKeys.v27141,
       maskMove938)]⟩,
     ⟨(blockIndex 62), (blockIndex 109), mark62, mark109, template301, [
       (EN.Certificate.SharedKeys.v24374, maskMove188), (EN.Certificate.SharedKeys.v27142,
       maskMove938)]⟩,
     ⟨(blockIndex 62), (blockIndex 110), mark62, mark110, template301, [
       (EN.Certificate.SharedKeys.v24375, maskMove188), (EN.Certificate.SharedKeys.v27143,
       maskMove938)]⟩,
     ⟨(blockIndex 62), (blockIndex 111), mark62, mark111, template301, [
       (EN.Certificate.SharedKeys.v24374, maskMove189), (EN.Certificate.SharedKeys.v27131,
       maskMove938)]⟩,
     ⟨(blockIndex 62), (blockIndex 112), mark62, mark112, template301, [
       (EN.Certificate.SharedKeys.v24376, maskMove188), (EN.Certificate.SharedKeys.v27146,
       maskMove938)]⟩,
     ⟨(blockIndex 62), (blockIndex 113), mark62, mark113, template301, [
       (EN.Certificate.SharedKeys.v24377, maskMove188), (EN.Certificate.SharedKeys.v27147,
       maskMove938)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11392
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11424


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 114), mark62, mark114, template301, [
      (EN.Certificate.SharedKeys.v24377, maskMove189), (EN.Certificate.SharedKeys.v27144,
      maskMove938)]⟩,
     ⟨(blockIndex 62), (blockIndex 115), mark62, mark115, template301, [
       (EN.Certificate.SharedKeys.v24380, maskMove188), (EN.Certificate.SharedKeys.v27149,
       maskMove938)]⟩,
     ⟨(blockIndex 62), (blockIndex 116), mark62, mark116, template302, [
       (EN.Certificate.SharedKeys.v25784, maskMove240), (EN.Certificate.SharedKeys.v30520,
       maskMove985)]⟩,
     ⟨(blockIndex 62), (blockIndex 117), mark62, mark117, template302, [
       (EN.Certificate.SharedKeys.v25783, maskMove240), (EN.Certificate.SharedKeys.v30530,
       maskMove985)]⟩,
     ⟨(blockIndex 62), (blockIndex 118), mark62, mark118, template302, [
       (EN.Certificate.SharedKeys.v25785, maskMove240), (EN.Certificate.SharedKeys.v30531,
       maskMove985)]⟩,
     ⟨(blockIndex 62), (blockIndex 119), mark62, mark119, template302, [
       (EN.Certificate.SharedKeys.v25786, maskMove240), (EN.Certificate.SharedKeys.v30532,
       maskMove985)]⟩,
     ⟨(blockIndex 62), (blockIndex 120), mark62, mark120, template302, [
       (EN.Certificate.SharedKeys.v25787, maskMove240), (EN.Certificate.SharedKeys.v30533,
       maskMove985)]⟩,
     ⟨(blockIndex 62), (blockIndex 121), mark62, mark121, template302, [
       (EN.Certificate.SharedKeys.v25790, maskMove240), (EN.Certificate.SharedKeys.v30535,
       maskMove985)]⟩,
     ⟨(blockIndex 62), (blockIndex 122), mark62, mark122, template302, [
       (EN.Certificate.SharedKeys.v25788, maskMove240), (EN.Certificate.SharedKeys.v30536,
       maskMove985)]⟩,
     ⟨(blockIndex 62), (blockIndex 123), mark62, mark123, template302, [
       (EN.Certificate.SharedKeys.v25792, maskMove240), (EN.Certificate.SharedKeys.v30538,
       maskMove985)]⟩,
     ⟨(blockIndex 62), (blockIndex 124), mark62, mark124, template303, [
       (EN.Certificate.SharedKeys.v25921, maskMove242), (EN.Certificate.SharedKeys.v30587,
       maskMove988)]⟩,
     ⟨(blockIndex 62), (blockIndex 125), mark62, mark125, template303, [
       (EN.Certificate.SharedKeys.v25920, maskMove243), (EN.Certificate.SharedKeys.v30597,
       maskMove988)]⟩,
     ⟨(blockIndex 62), (blockIndex 126), mark62, mark126, template303, [
       (EN.Certificate.SharedKeys.v25922, maskMove243), (EN.Certificate.SharedKeys.v30598,
       maskMove988)]⟩,
     ⟨(blockIndex 62), (blockIndex 127), mark62, mark127, template303, [
       (EN.Certificate.SharedKeys.v25924, maskMove243), (EN.Certificate.SharedKeys.v30599,
       maskMove988)]⟩,
     ⟨(blockIndex 62), (blockIndex 128), mark62, mark128, template303, [
       (EN.Certificate.SharedKeys.v25923, maskMove243), (EN.Certificate.SharedKeys.v30587,
       maskMove989)]⟩,
     ⟨(blockIndex 62), (blockIndex 129), mark62, mark129, template303, [
       (EN.Certificate.SharedKeys.v25925, maskMove243), (EN.Certificate.SharedKeys.v30600,
       maskMove988)]⟩,
     ⟨(blockIndex 62), (blockIndex 130), mark62, mark130, template303, [
       (EN.Certificate.SharedKeys.v25928, maskMove243), (EN.Certificate.SharedKeys.v30602,
       maskMove988)]⟩,
     ⟨(blockIndex 62), (blockIndex 131), mark62, mark131, template303, [
       (EN.Certificate.SharedKeys.v25926, maskMove243), (EN.Certificate.SharedKeys.v30600,
       maskMove989)]⟩,
     ⟨(blockIndex 62), (blockIndex 132), mark62, mark132, template303, [
       (EN.Certificate.SharedKeys.v25930, maskMove243), (EN.Certificate.SharedKeys.v30602,
       maskMove989)]⟩,
     ⟨(blockIndex 62), (blockIndex 133), mark62, mark133, template304, [
       (EN.Certificate.SharedKeys.v26653, maskMove253), (EN.Certificate.SharedKeys.v31018,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 134), mark62, mark134, template304, [
       (EN.Certificate.SharedKeys.v26663, maskMove253), (EN.Certificate.SharedKeys.v31029,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 135), mark62, mark135, template304, [
       (EN.Certificate.SharedKeys.v26664, maskMove253), (EN.Certificate.SharedKeys.v31030,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 136), mark62, mark136, template304, [
       (EN.Certificate.SharedKeys.v26665, maskMove253), (EN.Certificate.SharedKeys.v31031,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 137), mark62, mark137, template304, [
       (EN.Certificate.SharedKeys.v26666, maskMove253), (EN.Certificate.SharedKeys.v31033,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 138), mark62, mark138, template304, [
       (EN.Certificate.SharedKeys.v26668, maskMove253), (EN.Certificate.SharedKeys.v31035,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 139), mark62, mark139, template304, [
       (EN.Certificate.SharedKeys.v26667, maskMove253), (EN.Certificate.SharedKeys.v31032,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 140), mark62, mark140, template304, [
       (EN.Certificate.SharedKeys.v26670, maskMove253), (EN.Certificate.SharedKeys.v31036,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 141), mark62, mark141, template304, [
       (EN.Certificate.SharedKeys.v26672, maskMove253), (EN.Certificate.SharedKeys.v31038,
       maskMove1000)]⟩,
     ⟨(blockIndex 62), (blockIndex 142), mark62, mark142, template305, [
       (EN.Certificate.SharedKeys.v26906, maskMove255), (EN.Certificate.SharedKeys.v31097,
       maskMove1003)]⟩,
     ⟨(blockIndex 62), (blockIndex 143), mark62, mark143, template305, [
       (EN.Certificate.SharedKeys.v26917, maskMove255), (EN.Certificate.SharedKeys.v31108,
       maskMove1003)]⟩,
     ⟨(blockIndex 62), (blockIndex 144), mark62, mark144, template305, [
       (EN.Certificate.SharedKeys.v26919, maskMove255), (EN.Certificate.SharedKeys.v31109,
       maskMove1003)]⟩,
     ⟨(blockIndex 62), (blockIndex 145), mark62, mark145, template305, [
       (EN.Certificate.SharedKeys.v26920, maskMove255), (EN.Certificate.SharedKeys.v31110,
       maskMove1003)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11424
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11456


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 146), mark62, mark146, template305, [
      (EN.Certificate.SharedKeys.v26918, maskMove255), (EN.Certificate.SharedKeys.v31097,
      maskMove1004)]⟩,
     ⟨(blockIndex 62), (blockIndex 147), mark62, mark147, template305, [
       (EN.Certificate.SharedKeys.v26921, maskMove255), (EN.Certificate.SharedKeys.v31112,
       maskMove1003)]⟩,
     ⟨(blockIndex 62), (blockIndex 148), mark62, mark148, template305, [
       (EN.Certificate.SharedKeys.v26923, maskMove255), (EN.Certificate.SharedKeys.v31114,
       maskMove1003)]⟩,
     ⟨(blockIndex 62), (blockIndex 149), mark62, mark149, template305, [
       (EN.Certificate.SharedKeys.v26922, maskMove255), (EN.Certificate.SharedKeys.v31111,
       maskMove1003)]⟩,
     ⟨(blockIndex 62), (blockIndex 150), mark62, mark150, template305, [
       (EN.Certificate.SharedKeys.v26925, maskMove255), (EN.Certificate.SharedKeys.v31112,
       maskMove1004)]⟩,
     ⟨(blockIndex 62), (blockIndex 151), mark62, mark151, template305, [
       (EN.Certificate.SharedKeys.v26927, maskMove255), (EN.Certificate.SharedKeys.v31114,
       maskMove1004)]⟩,
     ⟨(blockIndex 62), (blockIndex 152), mark62, mark152, template306, [
       (EN.Certificate.SharedKeys.v06411, maskMove19)]⟩,
     ⟨(blockIndex 62), (blockIndex 153), mark62, mark153, template307, [
       (EN.Certificate.SharedKeys.v24716, maskMove339), (EN.Certificate.SharedKeys.v28479,
       maskMove1085)]⟩,
     ⟨(blockIndex 62), (blockIndex 154), mark62, mark154, template306, [
       (EN.Certificate.SharedKeys.v06460, maskMove19)]⟩,
     ⟨(blockIndex 62), (blockIndex 155), mark62, mark155, template307, [
       (EN.Certificate.SharedKeys.v24746, maskMove339), (EN.Certificate.SharedKeys.v28488,
       maskMove1085)]⟩,
     ⟨(blockIndex 62), (blockIndex 156), mark62, mark156, template306, [
       (EN.Certificate.SharedKeys.v06467, maskMove19)]⟩,
     ⟨(blockIndex 62), (blockIndex 157), mark62, mark157, template307, [
       (EN.Certificate.SharedKeys.v24747, maskMove339), (EN.Certificate.SharedKeys.v28490,
       maskMove1085)]⟩,
     ⟨(blockIndex 62), (blockIndex 158), mark62, mark158, template306, [
       (EN.Certificate.SharedKeys.v06474, maskMove19)]⟩,
     ⟨(blockIndex 62), (blockIndex 159), mark62, mark159, template307, [
       (EN.Certificate.SharedKeys.v24742, maskMove339), (EN.Certificate.SharedKeys.v28489,
       maskMove1085)]⟩,
     ⟨(blockIndex 62), (blockIndex 160), mark62, mark160, template306, [
       (EN.Certificate.SharedKeys.v06481, maskMove19)]⟩,
     ⟨(blockIndex 62), (blockIndex 161), mark62, mark161, template307, [
       (EN.Certificate.SharedKeys.v24724, maskMove339), (EN.Certificate.SharedKeys.v28492,
       maskMove1085)]⟩,
     ⟨(blockIndex 62), (blockIndex 162), mark62, mark162, template306, [
       (EN.Certificate.SharedKeys.v06495, maskMove19)]⟩,
     ⟨(blockIndex 62), (blockIndex 163), mark62, mark163, template307, [
       (EN.Certificate.SharedKeys.v24737, maskMove339), (EN.Certificate.SharedKeys.v28493,
       maskMove1085)]⟩,
     ⟨(blockIndex 62), (blockIndex 164), mark62, mark164, template307, [
       (EN.Certificate.SharedKeys.v24748, maskMove339), (EN.Certificate.SharedKeys.v28495,
       maskMove1085)]⟩,
     ⟨(blockIndex 62), (blockIndex 165), mark62, mark165, template308, [
       (EN.Certificate.SharedKeys.v25194, maskMove342), (EN.Certificate.SharedKeys.v28590,
       maskMove1087)]⟩,
     ⟨(blockIndex 62), (blockIndex 166), mark62, mark166, template308, [
       (EN.Certificate.SharedKeys.v25210, maskMove342), (EN.Certificate.SharedKeys.v28609,
       maskMove1087)]⟩,
     ⟨(blockIndex 62), (blockIndex 167), mark62, mark167, template308, [
       (EN.Certificate.SharedKeys.v25211, maskMove342), (EN.Certificate.SharedKeys.v28611,
       maskMove1087)]⟩,
     ⟨(blockIndex 62), (blockIndex 168), mark62, mark168, template308, [
       (EN.Certificate.SharedKeys.v25202, maskMove342), (EN.Certificate.SharedKeys.v28610,
       maskMove1087)]⟩,
     ⟨(blockIndex 62), (blockIndex 169), mark62, mark169, template308, [
       (EN.Certificate.SharedKeys.v25202, maskMove343), (EN.Certificate.SharedKeys.v28600,
       maskMove1087)]⟩,
     ⟨(blockIndex 62), (blockIndex 170), mark62, mark170, template308, [
       (EN.Certificate.SharedKeys.v25212, maskMove342), (EN.Certificate.SharedKeys.v28613,
       maskMove1087)]⟩,
     ⟨(blockIndex 62), (blockIndex 171), mark62, mark171, template308, [
       (EN.Certificate.SharedKeys.v25214, maskMove342), (EN.Certificate.SharedKeys.v28614,
       maskMove1087)]⟩,
     ⟨(blockIndex 62), (blockIndex 172), mark62, mark172, template308, [
       (EN.Certificate.SharedKeys.v25215, maskMove342), (EN.Certificate.SharedKeys.v28616,
       maskMove1087)]⟩,
     ⟨(blockIndex 62), (blockIndex 173), mark62, mark173, template309, [
       (EN.Certificate.SharedKeys.v24936, maskMove354), (EN.Certificate.SharedKeys.v29138,
       maskMove1094)]⟩,
     ⟨(blockIndex 62), (blockIndex 174), mark62, mark174, template309, [
       (EN.Certificate.SharedKeys.v24971, maskMove354), (EN.Certificate.SharedKeys.v29148,
       maskMove1094)]⟩,
     ⟨(blockIndex 62), (blockIndex 175), mark62, mark175, template309, [
       (EN.Certificate.SharedKeys.v24973, maskMove354), (EN.Certificate.SharedKeys.v29150,
       maskMove1094)]⟩,
     ⟨(blockIndex 62), (blockIndex 176), mark62, mark176, template309, [
       (EN.Certificate.SharedKeys.v24972, maskMove354), (EN.Certificate.SharedKeys.v29149,
       maskMove1094)]⟩,
     ⟨(blockIndex 62), (blockIndex 177), mark62, mark177, template309, [
       (EN.Certificate.SharedKeys.v24945, maskMove354), (EN.Certificate.SharedKeys.v29153,
       maskMove1094)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11456
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11488


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 178), mark62, mark178, template309, [
      (EN.Certificate.SharedKeys.v24966, maskMove354), (EN.Certificate.SharedKeys.v29154,
      maskMove1094)]⟩,
     ⟨(blockIndex 62), (blockIndex 179), mark62, mark179, template309, [
       (EN.Certificate.SharedKeys.v24953, maskMove354), (EN.Certificate.SharedKeys.v29151,
       maskMove1094)]⟩,
     ⟨(blockIndex 62), (blockIndex 180), mark62, mark180, template309, [
       (EN.Certificate.SharedKeys.v24975, maskMove354), (EN.Certificate.SharedKeys.v29156,
       maskMove1094)]⟩,
     ⟨(blockIndex 62), (blockIndex 181), mark62, mark181, template310, [
       (EN.Certificate.SharedKeys.v25394, maskMove359), (EN.Certificate.SharedKeys.v29271,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 182), mark62, mark182, template310, [
       (EN.Certificate.SharedKeys.v25408, maskMove359), (EN.Certificate.SharedKeys.v29292,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 183), mark62, mark183, template310, [
       (EN.Certificate.SharedKeys.v25410, maskMove359), (EN.Certificate.SharedKeys.v29294,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 184), mark62, mark184, template310, [
       (EN.Certificate.SharedKeys.v25409, maskMove359), (EN.Certificate.SharedKeys.v29293,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 185), mark62, mark185, template310, [
       (EN.Certificate.SharedKeys.v25399, maskMove359), (EN.Certificate.SharedKeys.v29282,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 186), mark62, mark186, template310, [
       (EN.Certificate.SharedKeys.v25402, maskMove360), (EN.Certificate.SharedKeys.v29297,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 187), mark62, mark187, template310, [
       (EN.Certificate.SharedKeys.v25413, maskMove359), (EN.Certificate.SharedKeys.v29298,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 188), mark62, mark188, template310, [
       (EN.Certificate.SharedKeys.v25411, maskMove359), (EN.Certificate.SharedKeys.v29295,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 189), mark62, mark189, template310, [
       (EN.Certificate.SharedKeys.v25414, maskMove359), (EN.Certificate.SharedKeys.v29300,
       maskMove1096)]⟩,
     ⟨(blockIndex 62), (blockIndex 190), mark62, mark190, template311, [
       (EN.Certificate.SharedKeys.v27730, maskMove387), (EN.Certificate.SharedKeys.v31408,
       maskMove1134)]⟩,
     ⟨(blockIndex 62), (blockIndex 191), mark62, mark191, template311, [
       (EN.Certificate.SharedKeys.v27744, maskMove387), (EN.Certificate.SharedKeys.v31418,
       maskMove1134)]⟩,
     ⟨(blockIndex 62), (blockIndex 192), mark62, mark192, template311, [
       (EN.Certificate.SharedKeys.v27746, maskMove387), (EN.Certificate.SharedKeys.v31420,
       maskMove1134)]⟩,
     ⟨(blockIndex 62), (blockIndex 193), mark62, mark193, template311, [
       (EN.Certificate.SharedKeys.v27745, maskMove387), (EN.Certificate.SharedKeys.v31419,
       maskMove1134)]⟩,
     ⟨(blockIndex 62), (blockIndex 194), mark62, mark194, template311, [
       (EN.Certificate.SharedKeys.v27730, maskMove388), (EN.Certificate.SharedKeys.v31421,
       maskMove1134)]⟩,
     ⟨(blockIndex 62), (blockIndex 195), mark62, mark195, template311, [
       (EN.Certificate.SharedKeys.v27738, maskMove388), (EN.Certificate.SharedKeys.v31423,
       maskMove1134)]⟩,
     ⟨(blockIndex 62), (blockIndex 196), mark62, mark196, template311, [
       (EN.Certificate.SharedKeys.v27745, maskMove388), (EN.Certificate.SharedKeys.v31424,
       maskMove1134)]⟩,
     ⟨(blockIndex 62), (blockIndex 197), mark62, mark197, template311, [
       (EN.Certificate.SharedKeys.v27747, maskMove387), (EN.Certificate.SharedKeys.v31426,
       maskMove1134)]⟩,
     ⟨(blockIndex 62), (blockIndex 198), mark62, mark198, template312, [
       (EN.Certificate.SharedKeys.v28369, maskMove390), (EN.Certificate.SharedKeys.v31475,
       maskMove1137)]⟩,
     ⟨(blockIndex 62), (blockIndex 199), mark62, mark199, template312, [
       (EN.Certificate.SharedKeys.v28388, maskMove390), (EN.Certificate.SharedKeys.v31485,
       maskMove1137)]⟩,
     ⟨(blockIndex 62), (blockIndex 200), mark62, mark200, template312, [
       (EN.Certificate.SharedKeys.v28390, maskMove390), (EN.Certificate.SharedKeys.v31486,
       maskMove1138)]⟩,
     ⟨(blockIndex 62), (blockIndex 201), mark62, mark201, template312, [
       (EN.Certificate.SharedKeys.v28389, maskMove390), (EN.Certificate.SharedKeys.v31486,
       maskMove1137)]⟩,
     ⟨(blockIndex 62), (blockIndex 202), mark62, mark202, template312, [
       (EN.Certificate.SharedKeys.v28379, maskMove390), (EN.Certificate.SharedKeys.v31475,
       maskMove1138)]⟩,
     ⟨(blockIndex 62), (blockIndex 203), mark62, mark203, template312, [
       (EN.Certificate.SharedKeys.v28391, maskMove390), (EN.Certificate.SharedKeys.v31487,
       maskMove1137)]⟩,
     ⟨(blockIndex 62), (blockIndex 204), mark62, mark204, template312, [
       (EN.Certificate.SharedKeys.v28393, maskMove390), (EN.Certificate.SharedKeys.v31489,
       maskMove1137)]⟩,
     ⟨(blockIndex 62), (blockIndex 205), mark62, mark205, template312, [
       (EN.Certificate.SharedKeys.v28394, maskMove390), (EN.Certificate.SharedKeys.v31487,
       maskMove1138)]⟩,
     ⟨(blockIndex 62), (blockIndex 206), mark62, mark206, template312, [
       (EN.Certificate.SharedKeys.v28395, maskMove390), (EN.Certificate.SharedKeys.v31489,
       maskMove1138)]⟩,
     ⟨(blockIndex 62), (blockIndex 207), mark62, mark207, template313, [
       (EN.Certificate.SharedKeys.v27873, maskMove403), (EN.Certificate.SharedKeys.v31770,
       maskMove1149)]⟩,
     ⟨(blockIndex 62), (blockIndex 208), mark62, mark208, template313, [
       (EN.Certificate.SharedKeys.v27913, maskMove403), (EN.Certificate.SharedKeys.v31781,
       maskMove1149)]⟩,
     ⟨(blockIndex 62), (blockIndex 209), mark62, mark209, template313, [
       (EN.Certificate.SharedKeys.v27915, maskMove403), (EN.Certificate.SharedKeys.v31783,
       maskMove1149)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11488
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1152


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 26), mark7, mark26, template67, [
      (EN.Certificate.SharedKeys.v16048, maskMove85), (EN.Certificate.SharedKeys.v17138,
      maskMove855)]⟩,
     ⟨(blockIndex 7), (blockIndex 27), mark7, mark27, template66, [
       (EN.Certificate.SharedKeys.v04148, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 28), mark7, mark28, template67, [
       (EN.Certificate.SharedKeys.v16049, maskMove85), (EN.Certificate.SharedKeys.v17140,
       maskMove855)]⟩,
     ⟨(blockIndex 7), (blockIndex 31), mark7, mark31, template67, [
       (EN.Certificate.SharedKeys.v16050, maskMove85), (EN.Certificate.SharedKeys.v17139,
       maskMove855)]⟩,
     ⟨(blockIndex 7), (blockIndex 32), mark7, mark32, template68, [
       (EN.Certificate.SharedKeys.v16075, maskMove88), (EN.Certificate.SharedKeys.v17197,
       maskMove857)]⟩,
     ⟨(blockIndex 7), (blockIndex 33), mark7, mark33, template68, [
       (EN.Certificate.SharedKeys.v16076, maskMove88), (EN.Certificate.SharedKeys.v17200,
       maskMove857)]⟩,
     ⟨(blockIndex 7), (blockIndex 35), mark7, mark35, template68, [
       (EN.Certificate.SharedKeys.v16077, maskMove88), (EN.Certificate.SharedKeys.v17201,
       maskMove857)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), mark7, mark36, template68, [
       (EN.Certificate.SharedKeys.v16076, maskMove92), (EN.Certificate.SharedKeys.v17198,
       maskMove857)]⟩,
     ⟨(blockIndex 7), (blockIndex 37), mark7, mark37, template68, [
       (EN.Certificate.SharedKeys.v16078, maskMove88), (EN.Certificate.SharedKeys.v17203,
       maskMove857)]⟩,
     ⟨(blockIndex 7), (blockIndex 39), mark7, mark39, template68, [
       (EN.Certificate.SharedKeys.v16078, maskMove92), (EN.Certificate.SharedKeys.v17202,
       maskMove857)]⟩,
     ⟨(blockIndex 7), (blockIndex 40), mark7, mark40, template69, [
       (EN.Certificate.SharedKeys.v04129, maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 41), mark7, mark41, template70, [
       (EN.Certificate.SharedKeys.v16311, maskMove109), (EN.Certificate.SharedKeys.v18298,
       maskMove865)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), mark7, mark42, template69, [
       (EN.Certificate.SharedKeys.v04135, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 43), mark7, mark43, template70, [
       (EN.Certificate.SharedKeys.v16305, maskMove109), (EN.Certificate.SharedKeys.v18299,
       maskMove865)]⟩,
     ⟨(blockIndex 7), (blockIndex 44), mark7, mark44, template69, [
       (EN.Certificate.SharedKeys.v04134, maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 45), mark7, mark45, template70, [
       (EN.Certificate.SharedKeys.v16312, maskMove109), (EN.Certificate.SharedKeys.v18301,
       maskMove865)]⟩,
     ⟨(blockIndex 7), (blockIndex 46), mark7, mark46, template69, [
       (EN.Certificate.SharedKeys.v04141, maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 47), mark7, mark47, template70, [
       (EN.Certificate.SharedKeys.v16313, maskMove109), (EN.Certificate.SharedKeys.v18302,
       maskMove865)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), mark7, mark48, template69, [
       (EN.Certificate.SharedKeys.v04147, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), mark7, mark49, template70, [
       (EN.Certificate.SharedKeys.v16314, maskMove109), (EN.Certificate.SharedKeys.v18303,
       maskMove865)]⟩,
     ⟨(blockIndex 7), (blockIndex 50), mark7, mark50, template69, [
       (EN.Certificate.SharedKeys.v04146, maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 51), mark7, mark51, template70, [
       (EN.Certificate.SharedKeys.v16316, maskMove109), (EN.Certificate.SharedKeys.v18304,
       maskMove865)]⟩,
     ⟨(blockIndex 7), (blockIndex 52), mark7, mark52, template70, [
       (EN.Certificate.SharedKeys.v16315, maskMove109), (EN.Certificate.SharedKeys.v18305,
       maskMove865)]⟩,
     ⟨(blockIndex 7), (blockIndex 53), mark7, mark53, template71, [
       (EN.Certificate.SharedKeys.v16376, maskMove111), (EN.Certificate.SharedKeys.v18343,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), mark7, mark54, template71, [
       (EN.Certificate.SharedKeys.v16377, maskMove111), (EN.Certificate.SharedKeys.v18345,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 55), mark7, mark55, template71, [
       (EN.Certificate.SharedKeys.v16379, maskMove111), (EN.Certificate.SharedKeys.v18347,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), mark7, mark56, template71, [
       (EN.Certificate.SharedKeys.v16380, maskMove111), (EN.Certificate.SharedKeys.v18348,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), mark7, mark57, template71, [
       (EN.Certificate.SharedKeys.v16378, maskMove111), (EN.Certificate.SharedKeys.v18344,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 58), mark7, mark58, template71, [
       (EN.Certificate.SharedKeys.v16381, maskMove111), (EN.Certificate.SharedKeys.v18349,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 59), mark7, mark59, template71, [
       (EN.Certificate.SharedKeys.v16382, maskMove111), (EN.Certificate.SharedKeys.v18350,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), mark7, mark60, template71, [
       (EN.Certificate.SharedKeys.v16383, maskMove111), (EN.Certificate.SharedKeys.v18351,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), mark7, mark61, template72, [
       (EN.Certificate.SharedKeys.v16579, maskMove122), (EN.Certificate.SharedKeys.v18736,
       maskMove874)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1152
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11520


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 210), mark62, mark210, template313, [
      (EN.Certificate.SharedKeys.v27914, maskMove403), (EN.Certificate.SharedKeys.v31782,
      maskMove1149)]⟩,
     ⟨(blockIndex 62), (blockIndex 211), mark62, mark211, template313, [
       (EN.Certificate.SharedKeys.v27883, maskMove403), (EN.Certificate.SharedKeys.v31785,
       maskMove1149)]⟩,
     ⟨(blockIndex 62), (blockIndex 212), mark62, mark212, template313, [
       (EN.Certificate.SharedKeys.v27907, maskMove403), (EN.Certificate.SharedKeys.v31787,
       maskMove1149)]⟩,
     ⟨(blockIndex 62), (blockIndex 213), mark62, mark213, template313, [
       (EN.Certificate.SharedKeys.v27892, maskMove403), (EN.Certificate.SharedKeys.v31784,
       maskMove1149)]⟩,
     ⟨(blockIndex 62), (blockIndex 214), mark62, mark214, template313, [
       (EN.Certificate.SharedKeys.v27916, maskMove403), (EN.Certificate.SharedKeys.v31788,
       maskMove1149)]⟩,
     ⟨(blockIndex 62), (blockIndex 215), mark62, mark215, template313, [
       (EN.Certificate.SharedKeys.v27918, maskMove403), (EN.Certificate.SharedKeys.v31790,
       maskMove1149)]⟩,
     ⟨(blockIndex 62), (blockIndex 216), mark62, mark216, template314, [
       (EN.Certificate.SharedKeys.v29041, maskMove405), (EN.Certificate.SharedKeys.v31849,
       maskMove1152)]⟩,
     ⟨(blockIndex 62), (blockIndex 217), mark62, mark217, template314, [
       (EN.Certificate.SharedKeys.v29057, maskMove405), (EN.Certificate.SharedKeys.v31860,
       maskMove1152)]⟩,
     ⟨(blockIndex 62), (blockIndex 218), mark62, mark218, template314, [
       (EN.Certificate.SharedKeys.v29059, maskMove405), (EN.Certificate.SharedKeys.v31861,
       maskMove1153)]⟩,
     ⟨(blockIndex 62), (blockIndex 219), mark62, mark219, template314, [
       (EN.Certificate.SharedKeys.v29058, maskMove405), (EN.Certificate.SharedKeys.v31861,
       maskMove1152)]⟩,
     ⟨(blockIndex 62), (blockIndex 220), mark62, mark220, template314, [
       (EN.Certificate.SharedKeys.v29047, maskMove405), (EN.Certificate.SharedKeys.v31849,
       maskMove1153)]⟩,
     ⟨(blockIndex 62), (blockIndex 221), mark62, mark221, template314, [
       (EN.Certificate.SharedKeys.v29050, maskMove406), (EN.Certificate.SharedKeys.v31863,
       maskMove1152)]⟩,
     ⟨(blockIndex 62), (blockIndex 222), mark62, mark222, template314, [
       (EN.Certificate.SharedKeys.v29062, maskMove405), (EN.Certificate.SharedKeys.v31865,
       maskMove1152)]⟩,
     ⟨(blockIndex 62), (blockIndex 223), mark62, mark223, template314, [
       (EN.Certificate.SharedKeys.v29060, maskMove405), (EN.Certificate.SharedKeys.v31862,
       maskMove1152)]⟩,
     ⟨(blockIndex 62), (blockIndex 224), mark62, mark224, template314, [
       (EN.Certificate.SharedKeys.v29063, maskMove405), (EN.Certificate.SharedKeys.v31863,
       maskMove1153)]⟩,
     ⟨(blockIndex 62), (blockIndex 225), mark62, mark225, template314, [
       (EN.Certificate.SharedKeys.v29064, maskMove405), (EN.Certificate.SharedKeys.v31865,
       maskMove1153)]⟩,
     ⟨(blockIndex 62), (blockIndex 226), mark62, mark226, template315, [
       (EN.Certificate.SharedKeys.v32211, maskMove507), (EN.Certificate.SharedKeys.v33375,
       maskMove1252)]⟩,
     ⟨(blockIndex 62), (blockIndex 227), mark62, mark227, template315, [
       (EN.Certificate.SharedKeys.v32220, maskMove507), (EN.Certificate.SharedKeys.v33385,
       maskMove1252)]⟩,
     ⟨(blockIndex 62), (blockIndex 228), mark62, mark228, template315, [
       (EN.Certificate.SharedKeys.v32221, maskMove507), (EN.Certificate.SharedKeys.v33386,
       maskMove1252)]⟩,
     ⟨(blockIndex 62), (blockIndex 229), mark62, mark229, template315, [
       (EN.Certificate.SharedKeys.v32222, maskMove507), (EN.Certificate.SharedKeys.v33387,
       maskMove1252)]⟩,
     ⟨(blockIndex 62), (blockIndex 230), mark62, mark230, template315, [
       (EN.Certificate.SharedKeys.v32225, maskMove507), (EN.Certificate.SharedKeys.v33392,
       maskMove1252)]⟩,
     ⟨(blockIndex 62), (blockIndex 231), mark62, mark231, template315, [
       (EN.Certificate.SharedKeys.v32227, maskMove507), (EN.Certificate.SharedKeys.v33393,
       maskMove1252)]⟩,
     ⟨(blockIndex 62), (blockIndex 232), mark62, mark232, template315, [
       (EN.Certificate.SharedKeys.v32223, maskMove507), (EN.Certificate.SharedKeys.v33389,
       maskMove1252)]⟩,
     ⟨(blockIndex 62), (blockIndex 233), mark62, mark233, template315, [
       (EN.Certificate.SharedKeys.v32224, maskMove507), (EN.Certificate.SharedKeys.v33390,
       maskMove1252)]⟩,
     ⟨(blockIndex 62), (blockIndex 234), mark62, mark234, template316, [
       (EN.Certificate.SharedKeys.v32277, maskMove510), (EN.Certificate.SharedKeys.v33453,
       maskMove1254)]⟩,
     ⟨(blockIndex 62), (blockIndex 235), mark62, mark235, template316, [
       (EN.Certificate.SharedKeys.v32286, maskMove510), (EN.Certificate.SharedKeys.v33463,
       maskMove1254)]⟩,
     ⟨(blockIndex 62), (blockIndex 236), mark62, mark236, template316, [
       (EN.Certificate.SharedKeys.v32287, maskMove510), (EN.Certificate.SharedKeys.v33464,
       maskMove1254)]⟩,
     ⟨(blockIndex 62), (blockIndex 237), mark62, mark237, template316, [
       (EN.Certificate.SharedKeys.v32288, maskMove510), (EN.Certificate.SharedKeys.v33465,
       maskMove1254)]⟩,
     ⟨(blockIndex 62), (blockIndex 238), mark62, mark238, template316, [
       (EN.Certificate.SharedKeys.v32267, maskMove510), (EN.Certificate.SharedKeys.v33442,
       maskMove1254)]⟩,
     ⟨(blockIndex 62), (blockIndex 239), mark62, mark239, template316, [
       (EN.Certificate.SharedKeys.v32291, maskMove510), (EN.Certificate.SharedKeys.v33470,
       maskMove1254)]⟩,
     ⟨(blockIndex 62), (blockIndex 240), mark62, mark240, template316, [
       (EN.Certificate.SharedKeys.v32293, maskMove510), (EN.Certificate.SharedKeys.v33471,
       maskMove1254)]⟩,
     ⟨(blockIndex 62), (blockIndex 241), mark62, mark241, template316, [
       (EN.Certificate.SharedKeys.v32289, maskMove510), (EN.Certificate.SharedKeys.v33467,
       maskMove1254)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11520
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11552


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 242), mark62, mark242, template316, [
      (EN.Certificate.SharedKeys.v32290, maskMove510), (EN.Certificate.SharedKeys.v33468,
      maskMove1254)]⟩,
     ⟨(blockIndex 62), (blockIndex 243), mark62, mark243, template317, [
       (EN.Certificate.SharedKeys.v32709, maskMove517), (EN.Certificate.SharedKeys.v33933,
       maskMove1260)]⟩,
     ⟨(blockIndex 62), (blockIndex 244), mark62, mark244, template317, [
       (EN.Certificate.SharedKeys.v32719, maskMove517), (EN.Certificate.SharedKeys.v33944,
       maskMove1260)]⟩,
     ⟨(blockIndex 62), (blockIndex 245), mark62, mark245, template317, [
       (EN.Certificate.SharedKeys.v32720, maskMove517), (EN.Certificate.SharedKeys.v33945,
       maskMove1260)]⟩,
     ⟨(blockIndex 62), (blockIndex 246), mark62, mark246, template317, [
       (EN.Certificate.SharedKeys.v32721, maskMove517), (EN.Certificate.SharedKeys.v33946,
       maskMove1260)]⟩,
     ⟨(blockIndex 62), (blockIndex 247), mark62, mark247, template317, [
       (EN.Certificate.SharedKeys.v32725, maskMove517), (EN.Certificate.SharedKeys.v33951,
       maskMove1260)]⟩,
     ⟨(blockIndex 62), (blockIndex 248), mark62, mark248, template317, [
       (EN.Certificate.SharedKeys.v32727, maskMove517), (EN.Certificate.SharedKeys.v33952,
       maskMove1260)]⟩,
     ⟨(blockIndex 62), (blockIndex 249), mark62, mark249, template317, [
       (EN.Certificate.SharedKeys.v32722, maskMove517), (EN.Certificate.SharedKeys.v33937,
       maskMove1261)]⟩,
     ⟨(blockIndex 62), (blockIndex 250), mark62, mark250, template317, [
       (EN.Certificate.SharedKeys.v32723, maskMove517), (EN.Certificate.SharedKeys.v33948,
       maskMove1260)]⟩,
     ⟨(blockIndex 62), (blockIndex 251), mark62, mark251, template317, [
       (EN.Certificate.SharedKeys.v32724, maskMove517), (EN.Certificate.SharedKeys.v33949,
       maskMove1260)]⟩,
     ⟨(blockIndex 62), (blockIndex 252), mark62, mark252, template318, [
       (EN.Certificate.SharedKeys.v32787, maskMove520), (EN.Certificate.SharedKeys.v33984,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 253), mark62, mark253, template318, [
       (EN.Certificate.SharedKeys.v32797, maskMove520), (EN.Certificate.SharedKeys.v33995,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 254), mark62, mark254, template318, [
       (EN.Certificate.SharedKeys.v32798, maskMove520), (EN.Certificate.SharedKeys.v33996,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 255), mark62, mark255, template318, [
       (EN.Certificate.SharedKeys.v32799, maskMove520), (EN.Certificate.SharedKeys.v33997,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 256), mark62, mark256, template318, [
       (EN.Certificate.SharedKeys.v32776, maskMove520), (EN.Certificate.SharedKeys.v33977,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 257), mark62, mark257, template318, [
       (EN.Certificate.SharedKeys.v32803, maskMove520), (EN.Certificate.SharedKeys.v34002,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 258), mark62, mark258, template318, [
       (EN.Certificate.SharedKeys.v32805, maskMove520), (EN.Certificate.SharedKeys.v34003,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 259), mark62, mark259, template318, [
       (EN.Certificate.SharedKeys.v32800, maskMove520), (EN.Certificate.SharedKeys.v33988,
       maskMove1264)]⟩,
     ⟨(blockIndex 62), (blockIndex 260), mark62, mark260, template318, [
       (EN.Certificate.SharedKeys.v32801, maskMove520), (EN.Certificate.SharedKeys.v33999,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 261), mark62, mark261, template318, [
       (EN.Certificate.SharedKeys.v32802, maskMove520), (EN.Certificate.SharedKeys.v34000,
       maskMove1263)]⟩,
     ⟨(blockIndex 62), (blockIndex 262), mark62, mark262, template319, [
       (EN.Certificate.SharedKeys.v33162, maskMove556), (EN.Certificate.SharedKeys.v34069,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 263), mark62, mark263, template319, [
       (EN.Certificate.SharedKeys.v33172, maskMove556), (EN.Certificate.SharedKeys.v34076,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 264), mark62, mark264, template319, [
       (EN.Certificate.SharedKeys.v33173, maskMove556), (EN.Certificate.SharedKeys.v34077,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 265), mark62, mark265, template319, [
       (EN.Certificate.SharedKeys.v33174, maskMove556), (EN.Certificate.SharedKeys.v34078,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 266), mark62, mark266, template319, [
       (EN.Certificate.SharedKeys.v33178, maskMove556), (EN.Certificate.SharedKeys.v34079,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 267), mark62, mark267, template319, [
       (EN.Certificate.SharedKeys.v33180, maskMove556), (EN.Certificate.SharedKeys.v34081,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 268), mark62, mark268, template319, [
       (EN.Certificate.SharedKeys.v33175, maskMove556), (EN.Certificate.SharedKeys.v34031,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 269), mark62, mark269, template319, [
       (EN.Certificate.SharedKeys.v33176, maskMove556), (EN.Certificate.SharedKeys.v34052,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 270), mark62, mark270, template319, [
       (EN.Certificate.SharedKeys.v33177, maskMove556), (EN.Certificate.SharedKeys.v34061,
       maskMove1324)]⟩,
     ⟨(blockIndex 62), (blockIndex 271), mark62, mark271, template320, [
       (EN.Certificate.SharedKeys.v33240, maskMove558), (EN.Certificate.SharedKeys.v34160,
       maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 272), mark62, mark272, template320, [
       (EN.Certificate.SharedKeys.v33250, maskMove558), (EN.Certificate.SharedKeys.v34167,
       maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 273), mark62, mark273, template320, [
       (EN.Certificate.SharedKeys.v33251, maskMove558), (EN.Certificate.SharedKeys.v34168,
       maskMove1327)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11552
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11584


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 274), mark62, mark274, template320, [
      (EN.Certificate.SharedKeys.v33252, maskMove558), (EN.Certificate.SharedKeys.v34169,
      maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 275), mark62, mark275, template320, [
       (EN.Certificate.SharedKeys.v33229, maskMove558), (EN.Certificate.SharedKeys.v34110,
       maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 276), mark62, mark276, template320, [
       (EN.Certificate.SharedKeys.v33256, maskMove558), (EN.Certificate.SharedKeys.v34170,
       maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 277), mark62, mark277, template320, [
       (EN.Certificate.SharedKeys.v33258, maskMove558), (EN.Certificate.SharedKeys.v34172,
       maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 278), mark62, mark278, template320, [
       (EN.Certificate.SharedKeys.v33253, maskMove558), (EN.Certificate.SharedKeys.v34122,
       maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 279), mark62, mark279, template320, [
       (EN.Certificate.SharedKeys.v33254, maskMove558), (EN.Certificate.SharedKeys.v34143,
       maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 280), mark62, mark280, template320, [
       (EN.Certificate.SharedKeys.v33255, maskMove558), (EN.Certificate.SharedKeys.v34152,
       maskMove1327)]⟩,
     ⟨(blockIndex 62), (blockIndex 281), mark62, mark281, template321, [
       (EN.Certificate.SharedKeys.v33832, maskMove566), (EN.Certificate.SharedKeys.v34251,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 282), mark62, mark282, template321, [
       (EN.Certificate.SharedKeys.v33843, maskMove566), (EN.Certificate.SharedKeys.v34258,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 283), mark62, mark283, template321, [
       (EN.Certificate.SharedKeys.v33844, maskMove566), (EN.Certificate.SharedKeys.v34259,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 284), mark62, mark284, template321, [
       (EN.Certificate.SharedKeys.v33845, maskMove566), (EN.Certificate.SharedKeys.v34260,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 285), mark62, mark285, template321, [
       (EN.Certificate.SharedKeys.v33849, maskMove566), (EN.Certificate.SharedKeys.v34261,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 286), mark62, mark286, template321, [
       (EN.Certificate.SharedKeys.v33851, maskMove566), (EN.Certificate.SharedKeys.v34263,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 287), mark62, mark287, template321, [
       (EN.Certificate.SharedKeys.v33836, maskMove567), (EN.Certificate.SharedKeys.v34201,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 288), mark62, mark288, template321, [
       (EN.Certificate.SharedKeys.v33846, maskMove566), (EN.Certificate.SharedKeys.v34213,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 289), mark62, mark289, template321, [
       (EN.Certificate.SharedKeys.v33847, maskMove566), (EN.Certificate.SharedKeys.v34234,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 290), mark62, mark290, template321, [
       (EN.Certificate.SharedKeys.v33848, maskMove566), (EN.Certificate.SharedKeys.v34243,
       maskMove1340)]⟩,
     ⟨(blockIndex 62), (blockIndex 291), mark62, mark291, template322, [
       (EN.Certificate.SharedKeys.v33887, maskMove569), (EN.Certificate.SharedKeys.v34356,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 292), mark62, mark292, template322, [
       (EN.Certificate.SharedKeys.v33898, maskMove569), (EN.Certificate.SharedKeys.v34363,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 293), mark62, mark293, template322, [
       (EN.Certificate.SharedKeys.v33899, maskMove569), (EN.Certificate.SharedKeys.v34364,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 294), mark62, mark294, template322, [
       (EN.Certificate.SharedKeys.v33900, maskMove569), (EN.Certificate.SharedKeys.v34365,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 295), mark62, mark295, template322, [
       (EN.Certificate.SharedKeys.v33879, maskMove569), (EN.Certificate.SharedKeys.v34293,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 296), mark62, mark296, template322, [
       (EN.Certificate.SharedKeys.v33904, maskMove569), (EN.Certificate.SharedKeys.v34366,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 297), mark62, mark297, template322, [
       (EN.Certificate.SharedKeys.v33906, maskMove569), (EN.Certificate.SharedKeys.v34368,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 298), mark62, mark298, template322, [
       (EN.Certificate.SharedKeys.v33891, maskMove570), (EN.Certificate.SharedKeys.v34306,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 299), mark62, mark299, template322, [
       (EN.Certificate.SharedKeys.v33901, maskMove569), (EN.Certificate.SharedKeys.v34318,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 300), mark62, mark300, template322, [
       (EN.Certificate.SharedKeys.v33902, maskMove569), (EN.Certificate.SharedKeys.v34339,
       maskMove1345)]⟩,
     ⟨(blockIndex 62), (blockIndex 301), mark62, mark301, template322, [
       (EN.Certificate.SharedKeys.v33903, maskMove569), (EN.Certificate.SharedKeys.v34348,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), mark63, mark63, template298, [
       (EN.Certificate.SharedKeys.v19481, maskMove151), (EN.Certificate.SharedKeys.v23297,
       maskMove894)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), mark63, mark64, template298, [
       (EN.Certificate.SharedKeys.v19482, maskMove151), (EN.Certificate.SharedKeys.v23298,
       maskMove894)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), mark63, mark65, template298, [
       (EN.Certificate.SharedKeys.v19483, maskMove151), (EN.Certificate.SharedKeys.v23299,
       maskMove894)]⟩,
     ⟨(blockIndex 63), (blockIndex 66), mark63, mark66, template298, [
       (EN.Certificate.SharedKeys.v19485, maskMove151), (EN.Certificate.SharedKeys.v23301,
       maskMove894)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11584
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11616


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 67), mark63, mark67, template298, [
      (EN.Certificate.SharedKeys.v19484, maskMove152), (EN.Certificate.SharedKeys.v23300,
      maskMove895)]⟩,
     ⟨(blockIndex 63), (blockIndex 68), mark63, mark68, template298, [
       (EN.Certificate.SharedKeys.v19486, maskMove152), (EN.Certificate.SharedKeys.v23302,
       maskMove895)]⟩,
     ⟨(blockIndex 63), (blockIndex 69), mark63, mark69, template299, [
       (EN.Certificate.SharedKeys.v19663, maskMove153), (EN.Certificate.SharedKeys.v23372,
       maskMove896)]⟩,
     ⟨(blockIndex 63), (blockIndex 70), mark63, mark70, template299, [
       (EN.Certificate.SharedKeys.v19673, maskMove153), (EN.Certificate.SharedKeys.v23381,
       maskMove896)]⟩,
     ⟨(blockIndex 63), (blockIndex 71), mark63, mark71, template299, [
       (EN.Certificate.SharedKeys.v19690, maskMove153), (EN.Certificate.SharedKeys.v23390,
       maskMove896)]⟩,
     ⟨(blockIndex 63), (blockIndex 72), mark63, mark72, template299, [
       (EN.Certificate.SharedKeys.v19691, maskMove153), (EN.Certificate.SharedKeys.v23391,
       maskMove896)]⟩,
     ⟨(blockIndex 63), (blockIndex 73), mark63, mark73, template299, [
       (EN.Certificate.SharedKeys.v19682, maskMove153), (EN.Certificate.SharedKeys.v23381,
       maskMove897)]⟩,
     ⟨(blockIndex 63), (blockIndex 74), mark63, mark74, template299, [
       (EN.Certificate.SharedKeys.v19692, maskMove153), (EN.Certificate.SharedKeys.v23392,
       maskMove896)]⟩,
     ⟨(blockIndex 63), (blockIndex 75), mark63, mark75, template299, [
       (EN.Certificate.SharedKeys.v19695, maskMove153), (EN.Certificate.SharedKeys.v23394,
       maskMove896)]⟩,
     ⟨(blockIndex 63), (blockIndex 76), mark63, mark76, template299, [
       (EN.Certificate.SharedKeys.v19693, maskMove153), (EN.Certificate.SharedKeys.v23392,
       maskMove897)]⟩,
     ⟨(blockIndex 63), (blockIndex 77), mark63, mark77, template299, [
       (EN.Certificate.SharedKeys.v19696, maskMove153), (EN.Certificate.SharedKeys.v23395,
       maskMove896)]⟩,
     ⟨(blockIndex 63), (blockIndex 100), mark63, mark100, template300, [
       (EN.Certificate.SharedKeys.v24244, maskMove186), (EN.Certificate.SharedKeys.v27022,
       maskMove937)]⟩,
     ⟨(blockIndex 63), (blockIndex 102), mark63, mark102, template300, [
       (EN.Certificate.SharedKeys.v24245, maskMove187), (EN.Certificate.SharedKeys.v27023,
       maskMove937)]⟩,
     ⟨(blockIndex 63), (blockIndex 103), mark63, mark103, template300, [
       (EN.Certificate.SharedKeys.v24247, maskMove187), (EN.Certificate.SharedKeys.v27027,
       maskMove937)]⟩,
     ⟨(blockIndex 63), (blockIndex 104), mark63, mark104, template300, [
       (EN.Certificate.SharedKeys.v24246, maskMove187), (EN.Certificate.SharedKeys.v27026,
       maskMove937)]⟩,
     ⟨(blockIndex 63), (blockIndex 105), mark63, mark105, template300, [
       (EN.Certificate.SharedKeys.v24249, maskMove187), (EN.Certificate.SharedKeys.v27025,
       maskMove937)]⟩,
     ⟨(blockIndex 63), (blockIndex 106), mark63, mark106, template300, [
       (EN.Certificate.SharedKeys.v24250, maskMove187), (EN.Certificate.SharedKeys.v27030,
       maskMove937)]⟩,
     ⟨(blockIndex 63), (blockIndex 107), mark63, mark107, template301, [
       (EN.Certificate.SharedKeys.v24366, maskMove188), (EN.Certificate.SharedKeys.v27121,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 108), mark63, mark108, template301, [
       (EN.Certificate.SharedKeys.v24374, maskMove188), (EN.Certificate.SharedKeys.v27142,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 109), mark63, mark109, template301, [
       (EN.Certificate.SharedKeys.v24381, maskMove188), (EN.Certificate.SharedKeys.v27151,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 110), mark63, mark110, template301, [
       (EN.Certificate.SharedKeys.v24383, maskMove188), (EN.Certificate.SharedKeys.v27152,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 111), mark63, mark111, template301, [
       (EN.Certificate.SharedKeys.v24382, maskMove188), (EN.Certificate.SharedKeys.v27132,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 112), mark63, mark112, template301, [
       (EN.Certificate.SharedKeys.v24384, maskMove188), (EN.Certificate.SharedKeys.v27155,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 113), mark63, mark113, template301, [
       (EN.Certificate.SharedKeys.v24385, maskMove188), (EN.Certificate.SharedKeys.v27156,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 114), mark63, mark114, template301, [
       (EN.Certificate.SharedKeys.v24386, maskMove188), (EN.Certificate.SharedKeys.v27153,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 115), mark63, mark115, template301, [
       (EN.Certificate.SharedKeys.v24389, maskMove188), (EN.Certificate.SharedKeys.v27158,
       maskMove938)]⟩,
     ⟨(blockIndex 63), (blockIndex 116), mark63, mark116, template302, [
       (EN.Certificate.SharedKeys.v25794, maskMove240), (EN.Certificate.SharedKeys.v30521,
       maskMove985)]⟩,
     ⟨(blockIndex 63), (blockIndex 117), mark63, mark117, template302, [
       (EN.Certificate.SharedKeys.v25785, maskMove240), (EN.Certificate.SharedKeys.v30531,
       maskMove985)]⟩,
     ⟨(blockIndex 63), (blockIndex 118), mark63, mark118, template302, [
       (EN.Certificate.SharedKeys.v25802, maskMove240), (EN.Certificate.SharedKeys.v30540,
       maskMove985)]⟩,
     ⟨(blockIndex 63), (blockIndex 119), mark63, mark119, template302, [
       (EN.Certificate.SharedKeys.v25803, maskMove240), (EN.Certificate.SharedKeys.v30541,
       maskMove985)]⟩,
     ⟨(blockIndex 63), (blockIndex 120), mark63, mark120, template302, [
       (EN.Certificate.SharedKeys.v25804, maskMove240), (EN.Certificate.SharedKeys.v30542,
       maskMove985)]⟩,
     ⟨(blockIndex 63), (blockIndex 121), mark63, mark121, template302, [
       (EN.Certificate.SharedKeys.v25807, maskMove240), (EN.Certificate.SharedKeys.v30544,
       maskMove985)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11616
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11648


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 122), mark63, mark122, template302, [
      (EN.Certificate.SharedKeys.v25805, maskMove240), (EN.Certificate.SharedKeys.v30545,
      maskMove985)]⟩,
     ⟨(blockIndex 63), (blockIndex 123), mark63, mark123, template302, [
       (EN.Certificate.SharedKeys.v25809, maskMove240), (EN.Certificate.SharedKeys.v30547,
       maskMove985)]⟩,
     ⟨(blockIndex 63), (blockIndex 124), mark63, mark124, template303, [
       (EN.Certificate.SharedKeys.v25923, maskMove242), (EN.Certificate.SharedKeys.v30588,
       maskMove988)]⟩,
     ⟨(blockIndex 63), (blockIndex 125), mark63, mark125, template303, [
       (EN.Certificate.SharedKeys.v25922, maskMove243), (EN.Certificate.SharedKeys.v30598,
       maskMove988)]⟩,
     ⟨(blockIndex 63), (blockIndex 126), mark63, mark126, template303, [
       (EN.Certificate.SharedKeys.v25931, maskMove243), (EN.Certificate.SharedKeys.v30604,
       maskMove988)]⟩,
     ⟨(blockIndex 63), (blockIndex 127), mark63, mark127, template303, [
       (EN.Certificate.SharedKeys.v25933, maskMove243), (EN.Certificate.SharedKeys.v30605,
       maskMove988)]⟩,
     ⟨(blockIndex 63), (blockIndex 128), mark63, mark128, template303, [
       (EN.Certificate.SharedKeys.v25932, maskMove242), (EN.Certificate.SharedKeys.v30588,
       maskMove989)]⟩,
     ⟨(blockIndex 63), (blockIndex 129), mark63, mark129, template303, [
       (EN.Certificate.SharedKeys.v25934, maskMove243), (EN.Certificate.SharedKeys.v30606,
       maskMove988)]⟩,
     ⟨(blockIndex 63), (blockIndex 130), mark63, mark130, template303, [
       (EN.Certificate.SharedKeys.v25937, maskMove243), (EN.Certificate.SharedKeys.v30608,
       maskMove988)]⟩,
     ⟨(blockIndex 63), (blockIndex 131), mark63, mark131, template303, [
       (EN.Certificate.SharedKeys.v25935, maskMove243), (EN.Certificate.SharedKeys.v30606,
       maskMove989)]⟩,
     ⟨(blockIndex 63), (blockIndex 132), mark63, mark132, template303, [
       (EN.Certificate.SharedKeys.v25939, maskMove243), (EN.Certificate.SharedKeys.v30608,
       maskMove989)]⟩,
     ⟨(blockIndex 63), (blockIndex 133), mark63, mark133, template304, [
       (EN.Certificate.SharedKeys.v26654, maskMove253), (EN.Certificate.SharedKeys.v31019,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 134), mark63, mark134, template304, [
       (EN.Certificate.SharedKeys.v26664, maskMove253), (EN.Certificate.SharedKeys.v31030,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 135), mark63, mark135, template304, [
       (EN.Certificate.SharedKeys.v26673, maskMove253), (EN.Certificate.SharedKeys.v31040,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 136), mark63, mark136, template304, [
       (EN.Certificate.SharedKeys.v26674, maskMove253), (EN.Certificate.SharedKeys.v31041,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 137), mark63, mark137, template304, [
       (EN.Certificate.SharedKeys.v26675, maskMove253), (EN.Certificate.SharedKeys.v31043,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 138), mark63, mark138, template304, [
       (EN.Certificate.SharedKeys.v26677, maskMove253), (EN.Certificate.SharedKeys.v31045,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 139), mark63, mark139, template304, [
       (EN.Certificate.SharedKeys.v26676, maskMove253), (EN.Certificate.SharedKeys.v31042,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 140), mark63, mark140, template304, [
       (EN.Certificate.SharedKeys.v26679, maskMove253), (EN.Certificate.SharedKeys.v31046,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 141), mark63, mark141, template304, [
       (EN.Certificate.SharedKeys.v26681, maskMove253), (EN.Certificate.SharedKeys.v31048,
       maskMove1000)]⟩,
     ⟨(blockIndex 63), (blockIndex 142), mark63, mark142, template305, [
       (EN.Certificate.SharedKeys.v26908, maskMove255), (EN.Certificate.SharedKeys.v31098,
       maskMove1003)]⟩,
     ⟨(blockIndex 63), (blockIndex 143), mark63, mark143, template305, [
       (EN.Certificate.SharedKeys.v26919, maskMove255), (EN.Certificate.SharedKeys.v31109,
       maskMove1003)]⟩,
     ⟨(blockIndex 63), (blockIndex 144), mark63, mark144, template305, [
       (EN.Certificate.SharedKeys.v26938, maskMove255), (EN.Certificate.SharedKeys.v31116,
       maskMove1003)]⟩,
     ⟨(blockIndex 63), (blockIndex 145), mark63, mark145, template305, [
       (EN.Certificate.SharedKeys.v26939, maskMove255), (EN.Certificate.SharedKeys.v31117,
       maskMove1003)]⟩,
     ⟨(blockIndex 63), (blockIndex 146), mark63, mark146, template305, [
       (EN.Certificate.SharedKeys.v26929, maskMove255), (EN.Certificate.SharedKeys.v31098,
       maskMove1004)]⟩,
     ⟨(blockIndex 63), (blockIndex 147), mark63, mark147, template305, [
       (EN.Certificate.SharedKeys.v26940, maskMove255), (EN.Certificate.SharedKeys.v31119,
       maskMove1003)]⟩,
     ⟨(blockIndex 63), (blockIndex 148), mark63, mark148, template305, [
       (EN.Certificate.SharedKeys.v26942, maskMove255), (EN.Certificate.SharedKeys.v31121,
       maskMove1003)]⟩,
     ⟨(blockIndex 63), (blockIndex 149), mark63, mark149, template305, [
       (EN.Certificate.SharedKeys.v26941, maskMove255), (EN.Certificate.SharedKeys.v31118,
       maskMove1003)]⟩,
     ⟨(blockIndex 63), (blockIndex 150), mark63, mark150, template305, [
       (EN.Certificate.SharedKeys.v26944, maskMove255), (EN.Certificate.SharedKeys.v31119,
       maskMove1004)]⟩,
     ⟨(blockIndex 63), (blockIndex 151), mark63, mark151, template305, [
       (EN.Certificate.SharedKeys.v26946, maskMove255), (EN.Certificate.SharedKeys.v31121,
       maskMove1004)]⟩,
     ⟨(blockIndex 63), (blockIndex 152), mark63, mark152, template306, [
       (EN.Certificate.SharedKeys.v06418, maskMove19)]⟩,
     ⟨(blockIndex 63), (blockIndex 153), mark63, mark153, template307, [
       (EN.Certificate.SharedKeys.v24717, maskMove339), (EN.Certificate.SharedKeys.v28481,
       maskMove1085)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11648
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11680


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 154), mark63, mark154, template306, [
      (EN.Certificate.SharedKeys.v06467, maskMove19)]⟩,
     ⟨(blockIndex 63), (blockIndex 155), mark63, mark155, template307, [
       (EN.Certificate.SharedKeys.v24747, maskMove339), (EN.Certificate.SharedKeys.v28490,
       maskMove1085)]⟩,
     ⟨(blockIndex 63), (blockIndex 156), mark63, mark156, template306, [
       (EN.Certificate.SharedKeys.v06509, maskMove19)]⟩,
     ⟨(blockIndex 63), (blockIndex 157), mark63, mark157, template307, [
       (EN.Certificate.SharedKeys.v24750, maskMove339), (EN.Certificate.SharedKeys.v28505,
       maskMove1085)]⟩,
     ⟨(blockIndex 63), (blockIndex 158), mark63, mark158, template306, [
       (EN.Certificate.SharedKeys.v06516, maskMove19)]⟩,
     ⟨(blockIndex 63), (blockIndex 159), mark63, mark159, template307, [
       (EN.Certificate.SharedKeys.v24743, maskMove339), (EN.Certificate.SharedKeys.v28498,
       maskMove1085)]⟩,
     ⟨(blockIndex 63), (blockIndex 160), mark63, mark160, template306, [
       (EN.Certificate.SharedKeys.v06523, maskMove19)]⟩,
     ⟨(blockIndex 63), (blockIndex 161), mark63, mark161, template307, [
       (EN.Certificate.SharedKeys.v24725, maskMove339), (EN.Certificate.SharedKeys.v28507,
       maskMove1085)]⟩,
     ⟨(blockIndex 63), (blockIndex 162), mark63, mark162, template306, [
       (EN.Certificate.SharedKeys.v06537, maskMove19)]⟩,
     ⟨(blockIndex 63), (blockIndex 163), mark63, mark163, template307, [
       (EN.Certificate.SharedKeys.v24738, maskMove339), (EN.Certificate.SharedKeys.v28508,
       maskMove1085)]⟩,
     ⟨(blockIndex 63), (blockIndex 164), mark63, mark164, template307, [
       (EN.Certificate.SharedKeys.v24751, maskMove339), (EN.Certificate.SharedKeys.v28510,
       maskMove1085)]⟩,
     ⟨(blockIndex 63), (blockIndex 165), mark63, mark165, template308, [
       (EN.Certificate.SharedKeys.v25195, maskMove342), (EN.Certificate.SharedKeys.v28592,
       maskMove1087)]⟩,
     ⟨(blockIndex 63), (blockIndex 166), mark63, mark166, template308, [
       (EN.Certificate.SharedKeys.v25211, maskMove342), (EN.Certificate.SharedKeys.v28611,
       maskMove1087)]⟩,
     ⟨(blockIndex 63), (blockIndex 167), mark63, mark167, template308, [
       (EN.Certificate.SharedKeys.v25217, maskMove342), (EN.Certificate.SharedKeys.v28626,
       maskMove1087)]⟩,
     ⟨(blockIndex 63), (blockIndex 168), mark63, mark168, template308, [
       (EN.Certificate.SharedKeys.v25204, maskMove342), (EN.Certificate.SharedKeys.v28619,
       maskMove1087)]⟩,
     ⟨(blockIndex 63), (blockIndex 169), mark63, mark169, template308, [
       (EN.Certificate.SharedKeys.v25204, maskMove343), (EN.Certificate.SharedKeys.v28602,
       maskMove1087)]⟩,
     ⟨(blockIndex 63), (blockIndex 170), mark63, mark170, template308, [
       (EN.Certificate.SharedKeys.v25218, maskMove342), (EN.Certificate.SharedKeys.v28628,
       maskMove1087)]⟩,
     ⟨(blockIndex 63), (blockIndex 171), mark63, mark171, template308, [
       (EN.Certificate.SharedKeys.v25220, maskMove342), (EN.Certificate.SharedKeys.v28629,
       maskMove1087)]⟩,
     ⟨(blockIndex 63), (blockIndex 172), mark63, mark172, template308, [
       (EN.Certificate.SharedKeys.v25221, maskMove342), (EN.Certificate.SharedKeys.v28631,
       maskMove1087)]⟩,
     ⟨(blockIndex 63), (blockIndex 173), mark63, mark173, template309, [
       (EN.Certificate.SharedKeys.v24938, maskMove354), (EN.Certificate.SharedKeys.v29140,
       maskMove1094)]⟩,
     ⟨(blockIndex 63), (blockIndex 174), mark63, mark174, template309, [
       (EN.Certificate.SharedKeys.v24973, maskMove354), (EN.Certificate.SharedKeys.v29150,
       maskMove1094)]⟩,
     ⟨(blockIndex 63), (blockIndex 175), mark63, mark175, template309, [
       (EN.Certificate.SharedKeys.v24980, maskMove354), (EN.Certificate.SharedKeys.v29167,
       maskMove1094)]⟩,
     ⟨(blockIndex 63), (blockIndex 176), mark63, mark176, template309, [
       (EN.Certificate.SharedKeys.v24977, maskMove354), (EN.Certificate.SharedKeys.v29159,
       maskMove1094)]⟩,
     ⟨(blockIndex 63), (blockIndex 177), mark63, mark177, template309, [
       (EN.Certificate.SharedKeys.v24947, maskMove354), (EN.Certificate.SharedKeys.v29170,
       maskMove1094)]⟩,
     ⟨(blockIndex 63), (blockIndex 178), mark63, mark178, template309, [
       (EN.Certificate.SharedKeys.v24968, maskMove354), (EN.Certificate.SharedKeys.v29171,
       maskMove1094)]⟩,
     ⟨(blockIndex 63), (blockIndex 179), mark63, mark179, template309, [
       (EN.Certificate.SharedKeys.v24955, maskMove354), (EN.Certificate.SharedKeys.v29168,
       maskMove1094)]⟩,
     ⟨(blockIndex 63), (blockIndex 180), mark63, mark180, template309, [
       (EN.Certificate.SharedKeys.v24982, maskMove354), (EN.Certificate.SharedKeys.v29173,
       maskMove1094)]⟩,
     ⟨(blockIndex 63), (blockIndex 181), mark63, mark181, template310, [
       (EN.Certificate.SharedKeys.v25396, maskMove359), (EN.Certificate.SharedKeys.v29273,
       maskMove1096)]⟩,
     ⟨(blockIndex 63), (blockIndex 182), mark63, mark182, template310, [
       (EN.Certificate.SharedKeys.v25410, maskMove359), (EN.Certificate.SharedKeys.v29294,
       maskMove1096)]⟩,
     ⟨(blockIndex 63), (blockIndex 183), mark63, mark183, template310, [
       (EN.Certificate.SharedKeys.v25422, maskMove359), (EN.Certificate.SharedKeys.v29311,
       maskMove1096)]⟩,
     ⟨(blockIndex 63), (blockIndex 184), mark63, mark184, template310, [
       (EN.Certificate.SharedKeys.v25417, maskMove359), (EN.Certificate.SharedKeys.v29303,
       maskMove1096)]⟩,
     ⟨(blockIndex 63), (blockIndex 185), mark63, mark185, template310, [
       (EN.Certificate.SharedKeys.v25401, maskMove359), (EN.Certificate.SharedKeys.v29284,
       maskMove1096)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11680
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11712


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 186), mark63, mark186, template310, [
      (EN.Certificate.SharedKeys.v25405, maskMove360), (EN.Certificate.SharedKeys.v29314,
      maskMove1096)]⟩,
     ⟨(blockIndex 63), (blockIndex 187), mark63, mark187, template310, [
       (EN.Certificate.SharedKeys.v25423, maskMove359), (EN.Certificate.SharedKeys.v29315,
       maskMove1096)]⟩,
     ⟨(blockIndex 63), (blockIndex 188), mark63, mark188, template310, [
       (EN.Certificate.SharedKeys.v25413, maskMove360), (EN.Certificate.SharedKeys.v29312,
       maskMove1096)]⟩,
     ⟨(blockIndex 63), (blockIndex 189), mark63, mark189, template310, [
       (EN.Certificate.SharedKeys.v25424, maskMove359), (EN.Certificate.SharedKeys.v29317,
       maskMove1096)]⟩,
     ⟨(blockIndex 63), (blockIndex 190), mark63, mark190, template311, [
       (EN.Certificate.SharedKeys.v27732, maskMove387), (EN.Certificate.SharedKeys.v31410,
       maskMove1134)]⟩,
     ⟨(blockIndex 63), (blockIndex 191), mark63, mark191, template311, [
       (EN.Certificate.SharedKeys.v27746, maskMove387), (EN.Certificate.SharedKeys.v31420,
       maskMove1134)]⟩,
     ⟨(blockIndex 63), (blockIndex 192), mark63, mark192, template311, [
       (EN.Certificate.SharedKeys.v27753, maskMove387), (EN.Certificate.SharedKeys.v31437,
       maskMove1134)]⟩,
     ⟨(blockIndex 63), (blockIndex 193), mark63, mark193, template311, [
       (EN.Certificate.SharedKeys.v27749, maskMove387), (EN.Certificate.SharedKeys.v31429,
       maskMove1134)]⟩,
     ⟨(blockIndex 63), (blockIndex 194), mark63, mark194, template311, [
       (EN.Certificate.SharedKeys.v27734, maskMove388), (EN.Certificate.SharedKeys.v31438,
       maskMove1134)]⟩,
     ⟨(blockIndex 63), (blockIndex 195), mark63, mark195, template311, [
       (EN.Certificate.SharedKeys.v27742, maskMove388), (EN.Certificate.SharedKeys.v31440,
       maskMove1134)]⟩,
     ⟨(blockIndex 63), (blockIndex 196), mark63, mark196, template311, [
       (EN.Certificate.SharedKeys.v27751, maskMove388), (EN.Certificate.SharedKeys.v31441,
       maskMove1134)]⟩,
     ⟨(blockIndex 63), (blockIndex 197), mark63, mark197, template311, [
       (EN.Certificate.SharedKeys.v27755, maskMove387), (EN.Certificate.SharedKeys.v31443,
       maskMove1134)]⟩,
     ⟨(blockIndex 63), (blockIndex 198), mark63, mark198, template312, [
       (EN.Certificate.SharedKeys.v28371, maskMove390), (EN.Certificate.SharedKeys.v31477,
       maskMove1137)]⟩,
     ⟨(blockIndex 63), (blockIndex 199), mark63, mark199, template312, [
       (EN.Certificate.SharedKeys.v28390, maskMove390), (EN.Certificate.SharedKeys.v31486,
       maskMove1138)]⟩,
     ⟨(blockIndex 63), (blockIndex 200), mark63, mark200, template312, [
       (EN.Certificate.SharedKeys.v28405, maskMove390), (EN.Certificate.SharedKeys.v31491,
       maskMove1138)]⟩,
     ⟨(blockIndex 63), (blockIndex 201), mark63, mark201, template312, [
       (EN.Certificate.SharedKeys.v28398, maskMove390), (EN.Certificate.SharedKeys.v31492,
       maskMove1137)]⟩,
     ⟨(blockIndex 63), (blockIndex 202), mark63, mark202, template312, [
       (EN.Certificate.SharedKeys.v28381, maskMove390), (EN.Certificate.SharedKeys.v31476,
       maskMove1138)]⟩,
     ⟨(blockIndex 63), (blockIndex 203), mark63, mark203, template312, [
       (EN.Certificate.SharedKeys.v28406, maskMove390), (EN.Certificate.SharedKeys.v31496,
       maskMove1138)]⟩,
     ⟨(blockIndex 63), (blockIndex 204), mark63, mark204, template312, [
       (EN.Certificate.SharedKeys.v28408, maskMove390), (EN.Certificate.SharedKeys.v31498,
       maskMove1138)]⟩,
     ⟨(blockIndex 63), (blockIndex 205), mark63, mark205, template312, [
       (EN.Certificate.SharedKeys.v28409, maskMove390), (EN.Certificate.SharedKeys.v31493,
       maskMove1138)]⟩,
     ⟨(blockIndex 63), (blockIndex 206), mark63, mark206, template312, [
       (EN.Certificate.SharedKeys.v28410, maskMove390), (EN.Certificate.SharedKeys.v31495,
       maskMove1138)]⟩,
     ⟨(blockIndex 63), (blockIndex 207), mark63, mark207, template313, [
       (EN.Certificate.SharedKeys.v27875, maskMove403), (EN.Certificate.SharedKeys.v31772,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 208), mark63, mark208, template313, [
       (EN.Certificate.SharedKeys.v27915, maskMove403), (EN.Certificate.SharedKeys.v31783,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 209), mark63, mark209, template313, [
       (EN.Certificate.SharedKeys.v27924, maskMove403), (EN.Certificate.SharedKeys.v31802,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 210), mark63, mark210, template313, [
       (EN.Certificate.SharedKeys.v27920, maskMove403), (EN.Certificate.SharedKeys.v31793,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 211), mark63, mark211, template313, [
       (EN.Certificate.SharedKeys.v27885, maskMove403), (EN.Certificate.SharedKeys.v31804,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 212), mark63, mark212, template313, [
       (EN.Certificate.SharedKeys.v27909, maskMove403), (EN.Certificate.SharedKeys.v31806,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 213), mark63, mark213, template313, [
       (EN.Certificate.SharedKeys.v27894, maskMove403), (EN.Certificate.SharedKeys.v31803,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 214), mark63, mark214, template313, [
       (EN.Certificate.SharedKeys.v27925, maskMove403), (EN.Certificate.SharedKeys.v31807,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 215), mark63, mark215, template313, [
       (EN.Certificate.SharedKeys.v27927, maskMove403), (EN.Certificate.SharedKeys.v31809,
       maskMove1149)]⟩,
     ⟨(blockIndex 63), (blockIndex 216), mark63, mark216, template314, [
       (EN.Certificate.SharedKeys.v29043, maskMove405), (EN.Certificate.SharedKeys.v31851,
       maskMove1152)]⟩,
     ⟨(blockIndex 63), (blockIndex 217), mark63, mark217, template314, [
       (EN.Certificate.SharedKeys.v29059, maskMove405), (EN.Certificate.SharedKeys.v31861,
       maskMove1153)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11712
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11744


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 218), mark63, mark218, template314, [
      (EN.Certificate.SharedKeys.v29073, maskMove405), (EN.Certificate.SharedKeys.v31867,
      maskMove1153)]⟩,
     ⟨(blockIndex 63), (blockIndex 219), mark63, mark219, template314, [
       (EN.Certificate.SharedKeys.v29067, maskMove405), (EN.Certificate.SharedKeys.v31868,
       maskMove1152)]⟩,
     ⟨(blockIndex 63), (blockIndex 220), mark63, mark220, template314, [
       (EN.Certificate.SharedKeys.v29049, maskMove405), (EN.Certificate.SharedKeys.v31850,
       maskMove1153)]⟩,
     ⟨(blockIndex 63), (blockIndex 221), mark63, mark221, template314, [
       (EN.Certificate.SharedKeys.v29053, maskMove406), (EN.Certificate.SharedKeys.v31873,
       maskMove1153)]⟩,
     ⟨(blockIndex 63), (blockIndex 222), mark63, mark222, template314, [
       (EN.Certificate.SharedKeys.v29074, maskMove405), (EN.Certificate.SharedKeys.v31875,
       maskMove1153)]⟩,
     ⟨(blockIndex 63), (blockIndex 223), mark63, mark223, template314, [
       (EN.Certificate.SharedKeys.v29062, maskMove406), (EN.Certificate.SharedKeys.v31869,
       maskMove1153)]⟩,
     ⟨(blockIndex 63), (blockIndex 224), mark63, mark224, template314, [
       (EN.Certificate.SharedKeys.v29075, maskMove405), (EN.Certificate.SharedKeys.v31870,
       maskMove1153)]⟩,
     ⟨(blockIndex 63), (blockIndex 225), mark63, mark225, template314, [
       (EN.Certificate.SharedKeys.v29076, maskMove405), (EN.Certificate.SharedKeys.v31872,
       maskMove1153)]⟩,
     ⟨(blockIndex 63), (blockIndex 226), mark63, mark226, template315, [
       (EN.Certificate.SharedKeys.v32212, maskMove507), (EN.Certificate.SharedKeys.v33376,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 227), mark63, mark227, template315, [
       (EN.Certificate.SharedKeys.v32221, maskMove507), (EN.Certificate.SharedKeys.v33386,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 228), mark63, mark228, template315, [
       (EN.Certificate.SharedKeys.v32229, maskMove507), (EN.Certificate.SharedKeys.v33395,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 229), mark63, mark229, template315, [
       (EN.Certificate.SharedKeys.v32230, maskMove507), (EN.Certificate.SharedKeys.v33396,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 230), mark63, mark230, template315, [
       (EN.Certificate.SharedKeys.v32233, maskMove507), (EN.Certificate.SharedKeys.v33401,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 231), mark63, mark231, template315, [
       (EN.Certificate.SharedKeys.v32235, maskMove507), (EN.Certificate.SharedKeys.v33402,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 232), mark63, mark232, template315, [
       (EN.Certificate.SharedKeys.v32231, maskMove507), (EN.Certificate.SharedKeys.v33398,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 233), mark63, mark233, template315, [
       (EN.Certificate.SharedKeys.v32232, maskMove507), (EN.Certificate.SharedKeys.v33399,
       maskMove1252)]⟩,
     ⟨(blockIndex 63), (blockIndex 234), mark63, mark234, template316, [
       (EN.Certificate.SharedKeys.v32278, maskMove510), (EN.Certificate.SharedKeys.v33454,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 235), mark63, mark235, template316, [
       (EN.Certificate.SharedKeys.v32287, maskMove510), (EN.Certificate.SharedKeys.v33464,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 236), mark63, mark236, template316, [
       (EN.Certificate.SharedKeys.v32295, maskMove510), (EN.Certificate.SharedKeys.v33473,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 237), mark63, mark237, template316, [
       (EN.Certificate.SharedKeys.v32296, maskMove510), (EN.Certificate.SharedKeys.v33474,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 238), mark63, mark238, template316, [
       (EN.Certificate.SharedKeys.v32268, maskMove510), (EN.Certificate.SharedKeys.v33443,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 239), mark63, mark239, template316, [
       (EN.Certificate.SharedKeys.v32299, maskMove510), (EN.Certificate.SharedKeys.v33479,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 240), mark63, mark240, template316, [
       (EN.Certificate.SharedKeys.v32301, maskMove510), (EN.Certificate.SharedKeys.v33480,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 241), mark63, mark241, template316, [
       (EN.Certificate.SharedKeys.v32297, maskMove510), (EN.Certificate.SharedKeys.v33476,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 242), mark63, mark242, template316, [
       (EN.Certificate.SharedKeys.v32298, maskMove510), (EN.Certificate.SharedKeys.v33477,
       maskMove1254)]⟩,
     ⟨(blockIndex 63), (blockIndex 243), mark63, mark243, template317, [
       (EN.Certificate.SharedKeys.v32710, maskMove517), (EN.Certificate.SharedKeys.v33934,
       maskMove1260)]⟩,
     ⟨(blockIndex 63), (blockIndex 244), mark63, mark244, template317, [
       (EN.Certificate.SharedKeys.v32720, maskMove517), (EN.Certificate.SharedKeys.v33945,
       maskMove1260)]⟩,
     ⟨(blockIndex 63), (blockIndex 245), mark63, mark245, template317, [
       (EN.Certificate.SharedKeys.v32729, maskMove517), (EN.Certificate.SharedKeys.v33954,
       maskMove1260)]⟩,
     ⟨(blockIndex 63), (blockIndex 246), mark63, mark246, template317, [
       (EN.Certificate.SharedKeys.v32730, maskMove517), (EN.Certificate.SharedKeys.v33955,
       maskMove1260)]⟩,
     ⟨(blockIndex 63), (blockIndex 247), mark63, mark247, template317, [
       (EN.Certificate.SharedKeys.v32734, maskMove517), (EN.Certificate.SharedKeys.v33959,
       maskMove1260)]⟩,
     ⟨(blockIndex 63), (blockIndex 248), mark63, mark248, template317, [
       (EN.Certificate.SharedKeys.v32736, maskMove517), (EN.Certificate.SharedKeys.v33960,
       maskMove1260)]⟩,
     ⟨(blockIndex 63), (blockIndex 249), mark63, mark249, template317, [
       (EN.Certificate.SharedKeys.v32731, maskMove517), (EN.Certificate.SharedKeys.v33938,
       maskMove1261)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11744
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11776


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 250), mark63, mark250, template317, [
      (EN.Certificate.SharedKeys.v32732, maskMove517), (EN.Certificate.SharedKeys.v33956,
      maskMove1260)]⟩,
     ⟨(blockIndex 63), (blockIndex 251), mark63, mark251, template317, [
       (EN.Certificate.SharedKeys.v32733, maskMove517), (EN.Certificate.SharedKeys.v33957,
       maskMove1260)]⟩,
     ⟨(blockIndex 63), (blockIndex 252), mark63, mark252, template318, [
       (EN.Certificate.SharedKeys.v32788, maskMove520), (EN.Certificate.SharedKeys.v33985,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 253), mark63, mark253, template318, [
       (EN.Certificate.SharedKeys.v32798, maskMove520), (EN.Certificate.SharedKeys.v33996,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 254), mark63, mark254, template318, [
       (EN.Certificate.SharedKeys.v32807, maskMove520), (EN.Certificate.SharedKeys.v34005,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 255), mark63, mark255, template318, [
       (EN.Certificate.SharedKeys.v32808, maskMove520), (EN.Certificate.SharedKeys.v34006,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 256), mark63, mark256, template318, [
       (EN.Certificate.SharedKeys.v32777, maskMove520), (EN.Certificate.SharedKeys.v33978,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 257), mark63, mark257, template318, [
       (EN.Certificate.SharedKeys.v32812, maskMove520), (EN.Certificate.SharedKeys.v34010,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 258), mark63, mark258, template318, [
       (EN.Certificate.SharedKeys.v32814, maskMove520), (EN.Certificate.SharedKeys.v34011,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 259), mark63, mark259, template318, [
       (EN.Certificate.SharedKeys.v32809, maskMove520), (EN.Certificate.SharedKeys.v33989,
       maskMove1264)]⟩,
     ⟨(blockIndex 63), (blockIndex 260), mark63, mark260, template318, [
       (EN.Certificate.SharedKeys.v32810, maskMove520), (EN.Certificate.SharedKeys.v34007,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 261), mark63, mark261, template318, [
       (EN.Certificate.SharedKeys.v32811, maskMove520), (EN.Certificate.SharedKeys.v34008,
       maskMove1263)]⟩,
     ⟨(blockIndex 63), (blockIndex 262), mark63, mark262, template319, [
       (EN.Certificate.SharedKeys.v33163, maskMove556), (EN.Certificate.SharedKeys.v34070,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 263), mark63, mark263, template319, [
       (EN.Certificate.SharedKeys.v33173, maskMove556), (EN.Certificate.SharedKeys.v34077,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 264), mark63, mark264, template319, [
       (EN.Certificate.SharedKeys.v33182, maskMove556), (EN.Certificate.SharedKeys.v34083,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 265), mark63, mark265, template319, [
       (EN.Certificate.SharedKeys.v33183, maskMove556), (EN.Certificate.SharedKeys.v34084,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 266), mark63, mark266, template319, [
       (EN.Certificate.SharedKeys.v33187, maskMove556), (EN.Certificate.SharedKeys.v34085,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 267), mark63, mark267, template319, [
       (EN.Certificate.SharedKeys.v33189, maskMove556), (EN.Certificate.SharedKeys.v34087,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 268), mark63, mark268, template319, [
       (EN.Certificate.SharedKeys.v33184, maskMove556), (EN.Certificate.SharedKeys.v34032,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 269), mark63, mark269, template319, [
       (EN.Certificate.SharedKeys.v33185, maskMove556), (EN.Certificate.SharedKeys.v34053,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 270), mark63, mark270, template319, [
       (EN.Certificate.SharedKeys.v33186, maskMove556), (EN.Certificate.SharedKeys.v34062,
       maskMove1324)]⟩,
     ⟨(blockIndex 63), (blockIndex 271), mark63, mark271, template320, [
       (EN.Certificate.SharedKeys.v33241, maskMove558), (EN.Certificate.SharedKeys.v34161,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 272), mark63, mark272, template320, [
       (EN.Certificate.SharedKeys.v33251, maskMove558), (EN.Certificate.SharedKeys.v34168,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 273), mark63, mark273, template320, [
       (EN.Certificate.SharedKeys.v33260, maskMove558), (EN.Certificate.SharedKeys.v34174,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 274), mark63, mark274, template320, [
       (EN.Certificate.SharedKeys.v33261, maskMove558), (EN.Certificate.SharedKeys.v34175,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 275), mark63, mark275, template320, [
       (EN.Certificate.SharedKeys.v33230, maskMove558), (EN.Certificate.SharedKeys.v34111,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 276), mark63, mark276, template320, [
       (EN.Certificate.SharedKeys.v33265, maskMove558), (EN.Certificate.SharedKeys.v34176,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 277), mark63, mark277, template320, [
       (EN.Certificate.SharedKeys.v33267, maskMove558), (EN.Certificate.SharedKeys.v34178,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 278), mark63, mark278, template320, [
       (EN.Certificate.SharedKeys.v33262, maskMove558), (EN.Certificate.SharedKeys.v34123,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 279), mark63, mark279, template320, [
       (EN.Certificate.SharedKeys.v33263, maskMove558), (EN.Certificate.SharedKeys.v34144,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 280), mark63, mark280, template320, [
       (EN.Certificate.SharedKeys.v33264, maskMove558), (EN.Certificate.SharedKeys.v34153,
       maskMove1327)]⟩,
     ⟨(blockIndex 63), (blockIndex 281), mark63, mark281, template321, [
       (EN.Certificate.SharedKeys.v33833, maskMove566), (EN.Certificate.SharedKeys.v34252,
       maskMove1340)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11776
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11808


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 282), mark63, mark282, template321, [
      (EN.Certificate.SharedKeys.v33844, maskMove566), (EN.Certificate.SharedKeys.v34259,
      maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 283), mark63, mark283, template321, [
       (EN.Certificate.SharedKeys.v33853, maskMove566), (EN.Certificate.SharedKeys.v34265,
       maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 284), mark63, mark284, template321, [
       (EN.Certificate.SharedKeys.v33854, maskMove566), (EN.Certificate.SharedKeys.v34266,
       maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 285), mark63, mark285, template321, [
       (EN.Certificate.SharedKeys.v33857, maskMove566), (EN.Certificate.SharedKeys.v34267,
       maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 286), mark63, mark286, template321, [
       (EN.Certificate.SharedKeys.v33859, maskMove566), (EN.Certificate.SharedKeys.v34269,
       maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 287), mark63, mark287, template321, [
       (EN.Certificate.SharedKeys.v33837, maskMove567), (EN.Certificate.SharedKeys.v34202,
       maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 288), mark63, mark288, template321, [
       (EN.Certificate.SharedKeys.v33847, maskMove567), (EN.Certificate.SharedKeys.v34214,
       maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 289), mark63, mark289, template321, [
       (EN.Certificate.SharedKeys.v33855, maskMove566), (EN.Certificate.SharedKeys.v34235,
       maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 290), mark63, mark290, template321, [
       (EN.Certificate.SharedKeys.v33856, maskMove566), (EN.Certificate.SharedKeys.v34244,
       maskMove1340)]⟩,
     ⟨(blockIndex 63), (blockIndex 291), mark63, mark291, template322, [
       (EN.Certificate.SharedKeys.v33888, maskMove569), (EN.Certificate.SharedKeys.v34357,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 292), mark63, mark292, template322, [
       (EN.Certificate.SharedKeys.v33899, maskMove569), (EN.Certificate.SharedKeys.v34364,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 293), mark63, mark293, template322, [
       (EN.Certificate.SharedKeys.v33908, maskMove569), (EN.Certificate.SharedKeys.v34370,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 294), mark63, mark294, template322, [
       (EN.Certificate.SharedKeys.v33909, maskMove569), (EN.Certificate.SharedKeys.v34371,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 295), mark63, mark295, template322, [
       (EN.Certificate.SharedKeys.v33880, maskMove569), (EN.Certificate.SharedKeys.v34294,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 296), mark63, mark296, template322, [
       (EN.Certificate.SharedKeys.v33912, maskMove569), (EN.Certificate.SharedKeys.v34372,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 297), mark63, mark297, template322, [
       (EN.Certificate.SharedKeys.v33914, maskMove569), (EN.Certificate.SharedKeys.v34374,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 298), mark63, mark298, template322, [
       (EN.Certificate.SharedKeys.v33892, maskMove570), (EN.Certificate.SharedKeys.v34307,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 299), mark63, mark299, template322, [
       (EN.Certificate.SharedKeys.v33902, maskMove570), (EN.Certificate.SharedKeys.v34319,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 300), mark63, mark300, template322, [
       (EN.Certificate.SharedKeys.v33910, maskMove569), (EN.Certificate.SharedKeys.v34340,
       maskMove1345)]⟩,
     ⟨(blockIndex 63), (blockIndex 301), mark63, mark301, template322, [
       (EN.Certificate.SharedKeys.v33911, maskMove569), (EN.Certificate.SharedKeys.v34349,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 64), mark64, mark64, template298, [
       (EN.Certificate.SharedKeys.v19487, maskMove151), (EN.Certificate.SharedKeys.v23304,
       maskMove894)]⟩,
     ⟨(blockIndex 64), (blockIndex 65), mark64, mark65, template298, [
       (EN.Certificate.SharedKeys.v19488, maskMove151), (EN.Certificate.SharedKeys.v23305,
       maskMove894)]⟩,
     ⟨(blockIndex 64), (blockIndex 66), mark64, mark66, template298, [
       (EN.Certificate.SharedKeys.v19490, maskMove151), (EN.Certificate.SharedKeys.v23307,
       maskMove894)]⟩,
     ⟨(blockIndex 64), (blockIndex 67), mark64, mark67, template298, [
       (EN.Certificate.SharedKeys.v19489, maskMove152), (EN.Certificate.SharedKeys.v23306,
       maskMove895)]⟩,
     ⟨(blockIndex 64), (blockIndex 68), mark64, mark68, template298, [
       (EN.Certificate.SharedKeys.v19491, maskMove152), (EN.Certificate.SharedKeys.v23308,
       maskMove895)]⟩,
     ⟨(blockIndex 64), (blockIndex 69), mark64, mark69, template299, [
       (EN.Certificate.SharedKeys.v19664, maskMove153), (EN.Certificate.SharedKeys.v23373,
       maskMove896)]⟩,
     ⟨(blockIndex 64), (blockIndex 70), mark64, mark70, template299, [
       (EN.Certificate.SharedKeys.v19674, maskMove153), (EN.Certificate.SharedKeys.v23382,
       maskMove896)]⟩,
     ⟨(blockIndex 64), (blockIndex 71), mark64, mark71, template299, [
       (EN.Certificate.SharedKeys.v19691, maskMove153), (EN.Certificate.SharedKeys.v23391,
       maskMove896)]⟩,
     ⟨(blockIndex 64), (blockIndex 72), mark64, mark72, template299, [
       (EN.Certificate.SharedKeys.v19698, maskMove153), (EN.Certificate.SharedKeys.v23397,
       maskMove896)]⟩,
     ⟨(blockIndex 64), (blockIndex 73), mark64, mark73, template299, [
       (EN.Certificate.SharedKeys.v19683, maskMove153), (EN.Certificate.SharedKeys.v23382,
       maskMove897)]⟩,
     ⟨(blockIndex 64), (blockIndex 74), mark64, mark74, template299, [
       (EN.Certificate.SharedKeys.v19699, maskMove153), (EN.Certificate.SharedKeys.v23398,
       maskMove896)]⟩,
     ⟨(blockIndex 64), (blockIndex 75), mark64, mark75, template299, [
       (EN.Certificate.SharedKeys.v19702, maskMove153), (EN.Certificate.SharedKeys.v23400,
       maskMove896)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11808
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1184


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 62), mark7, mark62, template72, [
      (EN.Certificate.SharedKeys.v16580, maskMove122), (EN.Certificate.SharedKeys.v18737,
      maskMove874)]⟩,
     ⟨(blockIndex 7), (blockIndex 63), mark7, mark63, template72, [
       (EN.Certificate.SharedKeys.v16581, maskMove122), (EN.Certificate.SharedKeys.v18739,
       maskMove874)]⟩,
     ⟨(blockIndex 7), (blockIndex 64), mark7, mark64, template72, [
       (EN.Certificate.SharedKeys.v16582, maskMove122), (EN.Certificate.SharedKeys.v18740,
       maskMove874)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), mark7, mark65, template72, [
       (EN.Certificate.SharedKeys.v16583, maskMove122), (EN.Certificate.SharedKeys.v18742,
       maskMove874)]⟩,
     ⟨(blockIndex 7), (blockIndex 66), mark7, mark66, template72, [
       (EN.Certificate.SharedKeys.v16585, maskMove122), (EN.Certificate.SharedKeys.v18743,
       maskMove874)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), mark7, mark67, template72, [
       (EN.Certificate.SharedKeys.v16584, maskMove122), (EN.Certificate.SharedKeys.v18741,
       maskMove874)]⟩,
     ⟨(blockIndex 7), (blockIndex 68), mark7, mark68, template72, [
       (EN.Certificate.SharedKeys.v16586, maskMove122), (EN.Certificate.SharedKeys.v18744,
       maskMove874)]⟩,
     ⟨(blockIndex 7), (blockIndex 69), mark7, mark69, template73, [
       (EN.Certificate.SharedKeys.v16641, maskMove124), (EN.Certificate.SharedKeys.v18791,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), mark7, mark70, template73, [
       (EN.Certificate.SharedKeys.v16642, maskMove124), (EN.Certificate.SharedKeys.v18793,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 71), mark7, mark71, template73, [
       (EN.Certificate.SharedKeys.v16643, maskMove124), (EN.Certificate.SharedKeys.v18795,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), mark7, mark72, template73, [
       (EN.Certificate.SharedKeys.v16644, maskMove124), (EN.Certificate.SharedKeys.v18796,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 73), mark7, mark73, template73, [
       (EN.Certificate.SharedKeys.v16642, maskMove126), (EN.Certificate.SharedKeys.v18792,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 74), mark7, mark74, template73, [
       (EN.Certificate.SharedKeys.v16645, maskMove124), (EN.Certificate.SharedKeys.v18798,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 75), mark7, mark75, template73, [
       (EN.Certificate.SharedKeys.v16646, maskMove124), (EN.Certificate.SharedKeys.v18799,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 76), mark7, mark76, template73, [
       (EN.Certificate.SharedKeys.v16645, maskMove126), (EN.Certificate.SharedKeys.v18797,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), mark7, mark77, template73, [
       (EN.Certificate.SharedKeys.v16647, maskMove124), (EN.Certificate.SharedKeys.v18800,
       maskMove875)]⟩,
     ⟨(blockIndex 7), (blockIndex 116), mark7, mark116, template74, [
       (EN.Certificate.SharedKeys.v17706, maskMove196), (EN.Certificate.SharedKeys.v19259,
       maskMove941)]⟩,
     ⟨(blockIndex 7), (blockIndex 117), mark7, mark117, template74, [
       (EN.Certificate.SharedKeys.v17700, maskMove196), (EN.Certificate.SharedKeys.v19260,
       maskMove941)]⟩,
     ⟨(blockIndex 7), (blockIndex 119), mark7, mark119, template74, [
       (EN.Certificate.SharedKeys.v17707, maskMove196), (EN.Certificate.SharedKeys.v19262,
       maskMove941)]⟩,
     ⟨(blockIndex 7), (blockIndex 120), mark7, mark120, template74, [
       (EN.Certificate.SharedKeys.v17708, maskMove196), (EN.Certificate.SharedKeys.v19265,
       maskMove941)]⟩,
     ⟨(blockIndex 7), (blockIndex 122), mark7, mark122, template74, [
       (EN.Certificate.SharedKeys.v17709, maskMove196), (EN.Certificate.SharedKeys.v19263,
       maskMove941)]⟩,
     ⟨(blockIndex 7), (blockIndex 124), mark7, mark124, template75, [
       (EN.Certificate.SharedKeys.v17720, maskMove199), (EN.Certificate.SharedKeys.v19301,
       maskMove943)]⟩,
     ⟨(blockIndex 7), (blockIndex 125), mark7, mark125, template75, [
       (EN.Certificate.SharedKeys.v17722, maskMove203), (EN.Certificate.SharedKeys.v19302,
       maskMove943)]⟩,
     ⟨(blockIndex 7), (blockIndex 127), mark7, mark127, template75, [
       (EN.Certificate.SharedKeys.v17723, maskMove199), (EN.Certificate.SharedKeys.v19304,
       maskMove943)]⟩,
     ⟨(blockIndex 7), (blockIndex 128), mark7, mark128, template75, [
       (EN.Certificate.SharedKeys.v17721, maskMove199), (EN.Certificate.SharedKeys.v19294,
       maskMove943)]⟩,
     ⟨(blockIndex 7), (blockIndex 129), mark7, mark129, template75, [
       (EN.Certificate.SharedKeys.v17724, maskMove199), (EN.Certificate.SharedKeys.v19307,
       maskMove943)]⟩,
     ⟨(blockIndex 7), (blockIndex 131), mark7, mark131, template75, [
       (EN.Certificate.SharedKeys.v17725, maskMove199), (EN.Certificate.SharedKeys.v19305,
       maskMove943)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), mark7, mark133, template76, [
       (EN.Certificate.SharedKeys.v17867, maskMove217), (EN.Certificate.SharedKeys.v19802,
       maskMove960)]⟩,
     ⟨(blockIndex 7), (blockIndex 134), mark7, mark134, template76, [
       (EN.Certificate.SharedKeys.v17868, maskMove217), (EN.Certificate.SharedKeys.v19803,
       maskMove960)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), mark7, mark136, template76, [
       (EN.Certificate.SharedKeys.v17869, maskMove217), (EN.Certificate.SharedKeys.v19805,
       maskMove960)]⟩,
     ⟨(blockIndex 7), (blockIndex 137), mark7, mark137, template76, [
       (EN.Certificate.SharedKeys.v17871, maskMove217), (EN.Certificate.SharedKeys.v19809,
       maskMove960)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), mark7, mark139, template76, [
       (EN.Certificate.SharedKeys.v17870, maskMove217), (EN.Certificate.SharedKeys.v19806,
       maskMove960)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1184
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11840


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 76), mark64, mark76, template299, [
      (EN.Certificate.SharedKeys.v19700, maskMove153), (EN.Certificate.SharedKeys.v23398,
      maskMove897)]⟩,
     ⟨(blockIndex 64), (blockIndex 77), mark64, mark77, template299, [
       (EN.Certificate.SharedKeys.v19703, maskMove153), (EN.Certificate.SharedKeys.v23401,
       maskMove896)]⟩,
     ⟨(blockIndex 64), (blockIndex 102), mark64, mark102, template300, [
       (EN.Certificate.SharedKeys.v24252, maskMove186), (EN.Certificate.SharedKeys.v27031,
       maskMove937)]⟩,
     ⟨(blockIndex 64), (blockIndex 103), mark64, mark103, template300, [
       (EN.Certificate.SharedKeys.v24253, maskMove186), (EN.Certificate.SharedKeys.v27033,
       maskMove936)]⟩,
     ⟨(blockIndex 64), (blockIndex 104), mark64, mark104, template300, [
       (EN.Certificate.SharedKeys.v24253, maskMove187), (EN.Certificate.SharedKeys.v27033,
       maskMove937)]⟩,
     ⟨(blockIndex 64), (blockIndex 105), mark64, mark105, template300, [
       (EN.Certificate.SharedKeys.v24254, maskMove186), (EN.Certificate.SharedKeys.v27032,
       maskMove936)]⟩,
     ⟨(blockIndex 64), (blockIndex 106), mark64, mark106, template300, [
       (EN.Certificate.SharedKeys.v24255, maskMove187), (EN.Certificate.SharedKeys.v27035,
       maskMove936)]⟩,
     ⟨(blockIndex 64), (blockIndex 107), mark64, mark107, template301, [
       (EN.Certificate.SharedKeys.v24367, maskMove188), (EN.Certificate.SharedKeys.v27122,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 108), mark64, mark108, template301, [
       (EN.Certificate.SharedKeys.v24375, maskMove188), (EN.Certificate.SharedKeys.v27143,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 109), mark64, mark109, template301, [
       (EN.Certificate.SharedKeys.v24383, maskMove188), (EN.Certificate.SharedKeys.v27152,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 110), mark64, mark110, template301, [
       (EN.Certificate.SharedKeys.v24390, maskMove188), (EN.Certificate.SharedKeys.v27160,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 111), mark64, mark111, template301, [
       (EN.Certificate.SharedKeys.v24383, maskMove189), (EN.Certificate.SharedKeys.v27133,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 112), mark64, mark112, template301, [
       (EN.Certificate.SharedKeys.v24391, maskMove188), (EN.Certificate.SharedKeys.v27163,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 113), mark64, mark113, template301, [
       (EN.Certificate.SharedKeys.v24392, maskMove188), (EN.Certificate.SharedKeys.v27164,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 114), mark64, mark114, template301, [
       (EN.Certificate.SharedKeys.v24392, maskMove189), (EN.Certificate.SharedKeys.v27161,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 115), mark64, mark115, template301, [
       (EN.Certificate.SharedKeys.v24395, maskMove188), (EN.Certificate.SharedKeys.v27166,
       maskMove938)]⟩,
     ⟨(blockIndex 64), (blockIndex 116), mark64, mark116, template302, [
       (EN.Certificate.SharedKeys.v25795, maskMove240), (EN.Certificate.SharedKeys.v30522,
       maskMove985)]⟩,
     ⟨(blockIndex 64), (blockIndex 117), mark64, mark117, template302, [
       (EN.Certificate.SharedKeys.v25786, maskMove240), (EN.Certificate.SharedKeys.v30532,
       maskMove985)]⟩,
     ⟨(blockIndex 64), (blockIndex 118), mark64, mark118, template302, [
       (EN.Certificate.SharedKeys.v25803, maskMove240), (EN.Certificate.SharedKeys.v30541,
       maskMove985)]⟩,
     ⟨(blockIndex 64), (blockIndex 119), mark64, mark119, template302, [
       (EN.Certificate.SharedKeys.v25810, maskMove240), (EN.Certificate.SharedKeys.v30549,
       maskMove985)]⟩,
     ⟨(blockIndex 64), (blockIndex 120), mark64, mark120, template302, [
       (EN.Certificate.SharedKeys.v25811, maskMove240), (EN.Certificate.SharedKeys.v30550,
       maskMove985)]⟩,
     ⟨(blockIndex 64), (blockIndex 121), mark64, mark121, template302, [
       (EN.Certificate.SharedKeys.v25814, maskMove240), (EN.Certificate.SharedKeys.v30552,
       maskMove985)]⟩,
     ⟨(blockIndex 64), (blockIndex 122), mark64, mark122, template302, [
       (EN.Certificate.SharedKeys.v25812, maskMove240), (EN.Certificate.SharedKeys.v30553,
       maskMove985)]⟩,
     ⟨(blockIndex 64), (blockIndex 123), mark64, mark123, template302, [
       (EN.Certificate.SharedKeys.v25816, maskMove240), (EN.Certificate.SharedKeys.v30555,
       maskMove985)]⟩,
     ⟨(blockIndex 64), (blockIndex 124), mark64, mark124, template303, [
       (EN.Certificate.SharedKeys.v25924, maskMove242), (EN.Certificate.SharedKeys.v30589,
       maskMove988)]⟩,
     ⟨(blockIndex 64), (blockIndex 125), mark64, mark125, template303, [
       (EN.Certificate.SharedKeys.v25924, maskMove243), (EN.Certificate.SharedKeys.v30599,
       maskMove988)]⟩,
     ⟨(blockIndex 64), (blockIndex 126), mark64, mark126, template303, [
       (EN.Certificate.SharedKeys.v25933, maskMove243), (EN.Certificate.SharedKeys.v30605,
       maskMove988)]⟩,
     ⟨(blockIndex 64), (blockIndex 127), mark64, mark127, template303, [
       (EN.Certificate.SharedKeys.v25940, maskMove242), (EN.Certificate.SharedKeys.v30610,
       maskMove988)]⟩,
     ⟨(blockIndex 64), (blockIndex 128), mark64, mark128, template303, [
       (EN.Certificate.SharedKeys.v25933, maskMove242), (EN.Certificate.SharedKeys.v30589,
       maskMove989)]⟩,
     ⟨(blockIndex 64), (blockIndex 129), mark64, mark129, template303, [
       (EN.Certificate.SharedKeys.v25941, maskMove242), (EN.Certificate.SharedKeys.v30611,
       maskMove988)]⟩,
     ⟨(blockIndex 64), (blockIndex 130), mark64, mark130, template303, [
       (EN.Certificate.SharedKeys.v25942, maskMove242), (EN.Certificate.SharedKeys.v30613,
       maskMove988)]⟩,
     ⟨(blockIndex 64), (blockIndex 131), mark64, mark131, template303, [
       (EN.Certificate.SharedKeys.v25942, maskMove243), (EN.Certificate.SharedKeys.v30611,
       maskMove989)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11840
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0012 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11872


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 132), mark64, mark132, template303, [
      (EN.Certificate.SharedKeys.v25944, maskMove242), (EN.Certificate.SharedKeys.v30613,
      maskMove989)]⟩,
     ⟨(blockIndex 64), (blockIndex 133), mark64, mark133, template304, [
       (EN.Certificate.SharedKeys.v26655, maskMove253), (EN.Certificate.SharedKeys.v31020,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 134), mark64, mark134, template304, [
       (EN.Certificate.SharedKeys.v26665, maskMove253), (EN.Certificate.SharedKeys.v31031,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 135), mark64, mark135, template304, [
       (EN.Certificate.SharedKeys.v26674, maskMove253), (EN.Certificate.SharedKeys.v31041,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 136), mark64, mark136, template304, [
       (EN.Certificate.SharedKeys.v26682, maskMove253), (EN.Certificate.SharedKeys.v31050,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 137), mark64, mark137, template304, [
       (EN.Certificate.SharedKeys.v26683, maskMove253), (EN.Certificate.SharedKeys.v31052,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 138), mark64, mark138, template304, [
       (EN.Certificate.SharedKeys.v26685, maskMove253), (EN.Certificate.SharedKeys.v31054,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 139), mark64, mark139, template304, [
       (EN.Certificate.SharedKeys.v26684, maskMove253), (EN.Certificate.SharedKeys.v31051,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 140), mark64, mark140, template304, [
       (EN.Certificate.SharedKeys.v26687, maskMove253), (EN.Certificate.SharedKeys.v31055,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 141), mark64, mark141, template304, [
       (EN.Certificate.SharedKeys.v26689, maskMove253), (EN.Certificate.SharedKeys.v31057,
       maskMove1000)]⟩,
     ⟨(blockIndex 64), (blockIndex 142), mark64, mark142, template305, [
       (EN.Certificate.SharedKeys.v26909, maskMove255), (EN.Certificate.SharedKeys.v31099,
       maskMove1003)]⟩,
     ⟨(blockIndex 64), (blockIndex 143), mark64, mark143, template305, [
       (EN.Certificate.SharedKeys.v26920, maskMove255), (EN.Certificate.SharedKeys.v31110,
       maskMove1003)]⟩,
     ⟨(blockIndex 64), (blockIndex 144), mark64, mark144, template305, [
       (EN.Certificate.SharedKeys.v26939, maskMove255), (EN.Certificate.SharedKeys.v31117,
       maskMove1003)]⟩,
     ⟨(blockIndex 64), (blockIndex 145), mark64, mark145, template305, [
       (EN.Certificate.SharedKeys.v26947, maskMove255), (EN.Certificate.SharedKeys.v31123,
       maskMove1003)]⟩,
     ⟨(blockIndex 64), (blockIndex 146), mark64, mark146, template305, [
       (EN.Certificate.SharedKeys.v26930, maskMove255), (EN.Certificate.SharedKeys.v31099,
       maskMove1004)]⟩,
     ⟨(blockIndex 64), (blockIndex 147), mark64, mark147, template305, [
       (EN.Certificate.SharedKeys.v26948, maskMove255), (EN.Certificate.SharedKeys.v31125,
       maskMove1003)]⟩,
     ⟨(blockIndex 64), (blockIndex 148), mark64, mark148, template305, [
       (EN.Certificate.SharedKeys.v26950, maskMove255), (EN.Certificate.SharedKeys.v31127,
       maskMove1003)]⟩,
     ⟨(blockIndex 64), (blockIndex 149), mark64, mark149, template305, [
       (EN.Certificate.SharedKeys.v26949, maskMove255), (EN.Certificate.SharedKeys.v31124,
       maskMove1003)]⟩,
     ⟨(blockIndex 64), (blockIndex 150), mark64, mark150, template305, [
       (EN.Certificate.SharedKeys.v26952, maskMove255), (EN.Certificate.SharedKeys.v31125,
       maskMove1004)]⟩,
     ⟨(blockIndex 64), (blockIndex 151), mark64, mark151, template305, [
       (EN.Certificate.SharedKeys.v26954, maskMove255), (EN.Certificate.SharedKeys.v31127,
       maskMove1004)]⟩,
     ⟨(blockIndex 64), (blockIndex 152), mark64, mark152, template306, [
       (EN.Certificate.SharedKeys.v06425, maskMove19)]⟩,
     ⟨(blockIndex 64), (blockIndex 153), mark64, mark153, template307, [
       (EN.Certificate.SharedKeys.v24715, maskMove339), (EN.Certificate.SharedKeys.v28480,
       maskMove1085)]⟩,
     ⟨(blockIndex 64), (blockIndex 154), mark64, mark154, template306, [
       (EN.Certificate.SharedKeys.v06474, maskMove19)]⟩,
     ⟨(blockIndex 64), (blockIndex 155), mark64, mark155, template307, [
       (EN.Certificate.SharedKeys.v24742, maskMove339), (EN.Certificate.SharedKeys.v28489,
       maskMove1085)]⟩,
     ⟨(blockIndex 64), (blockIndex 156), mark64, mark156, template306, [
       (EN.Certificate.SharedKeys.v06516, maskMove19)]⟩,
     ⟨(blockIndex 64), (blockIndex 157), mark64, mark157, template307, [
       (EN.Certificate.SharedKeys.v24743, maskMove339), (EN.Certificate.SharedKeys.v28498,
       maskMove1085)]⟩,
     ⟨(blockIndex 64), (blockIndex 158), mark64, mark158, template306, [
       (EN.Certificate.SharedKeys.v06551, maskMove19)]⟩,
     ⟨(blockIndex 64), (blockIndex 159), mark64, mark159, template307, [
       (EN.Certificate.SharedKeys.v24741, maskMove339), (EN.Certificate.SharedKeys.v28497,
       maskMove1085)]⟩,
     ⟨(blockIndex 64), (blockIndex 160), mark64, mark160, template306, [
       (EN.Certificate.SharedKeys.v06558, maskMove19)]⟩,
     ⟨(blockIndex 64), (blockIndex 161), mark64, mark161, template307, [
       (EN.Certificate.SharedKeys.v24723, maskMove339), (EN.Certificate.SharedKeys.v28500,
       maskMove1085)]⟩,
     ⟨(blockIndex 64), (blockIndex 162), mark64, mark162, template306, [
       (EN.Certificate.SharedKeys.v06572, maskMove19)]⟩,
     ⟨(blockIndex 64), (blockIndex 163), mark64, mark163, template307, [
       (EN.Certificate.SharedKeys.v24736, maskMove339), (EN.Certificate.SharedKeys.v28501,
       maskMove1085)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11872
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11904


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 164), mark64, mark164, template307, [
      (EN.Certificate.SharedKeys.v24744, maskMove339), (EN.Certificate.SharedKeys.v28503,
      maskMove1085)]⟩,
     ⟨(blockIndex 64), (blockIndex 165), mark64, mark165, template308, [
       (EN.Certificate.SharedKeys.v25193, maskMove342), (EN.Certificate.SharedKeys.v28591,
       maskMove1087)]⟩,
     ⟨(blockIndex 64), (blockIndex 166), mark64, mark166, template308, [
       (EN.Certificate.SharedKeys.v25202, maskMove342), (EN.Certificate.SharedKeys.v28610,
       maskMove1087)]⟩,
     ⟨(blockIndex 64), (blockIndex 167), mark64, mark167, template308, [
       (EN.Certificate.SharedKeys.v25204, maskMove342), (EN.Certificate.SharedKeys.v28619,
       maskMove1087)]⟩,
     ⟨(blockIndex 64), (blockIndex 168), mark64, mark168, template308, [
       (EN.Certificate.SharedKeys.v25201, maskMove342), (EN.Certificate.SharedKeys.v28618,
       maskMove1087)]⟩,
     ⟨(blockIndex 64), (blockIndex 169), mark64, mark169, template308, [
       (EN.Certificate.SharedKeys.v25203, maskMove342), (EN.Certificate.SharedKeys.v28601,
       maskMove1087)]⟩,
     ⟨(blockIndex 64), (blockIndex 170), mark64, mark170, template308, [
       (EN.Certificate.SharedKeys.v25205, maskMove342), (EN.Certificate.SharedKeys.v28621,
       maskMove1087)]⟩,
     ⟨(blockIndex 64), (blockIndex 171), mark64, mark171, template308, [
       (EN.Certificate.SharedKeys.v25207, maskMove342), (EN.Certificate.SharedKeys.v28622,
       maskMove1087)]⟩,
     ⟨(blockIndex 64), (blockIndex 172), mark64, mark172, template308, [
       (EN.Certificate.SharedKeys.v25208, maskMove342), (EN.Certificate.SharedKeys.v28624,
       maskMove1087)]⟩,
     ⟨(blockIndex 64), (blockIndex 173), mark64, mark173, template309, [
       (EN.Certificate.SharedKeys.v24937, maskMove354), (EN.Certificate.SharedKeys.v29139,
       maskMove1094)]⟩,
     ⟨(blockIndex 64), (blockIndex 174), mark64, mark174, template309, [
       (EN.Certificate.SharedKeys.v24972, maskMove354), (EN.Certificate.SharedKeys.v29149,
       maskMove1094)]⟩,
     ⟨(blockIndex 64), (blockIndex 175), mark64, mark175, template309, [
       (EN.Certificate.SharedKeys.v24977, maskMove354), (EN.Certificate.SharedKeys.v29159,
       maskMove1094)]⟩,
     ⟨(blockIndex 64), (blockIndex 176), mark64, mark176, template309, [
       (EN.Certificate.SharedKeys.v24976, maskMove354), (EN.Certificate.SharedKeys.v29158,
       maskMove1094)]⟩,
     ⟨(blockIndex 64), (blockIndex 177), mark64, mark177, template309, [
       (EN.Certificate.SharedKeys.v24946, maskMove354), (EN.Certificate.SharedKeys.v29162,
       maskMove1094)]⟩,
     ⟨(blockIndex 64), (blockIndex 178), mark64, mark178, template309, [
       (EN.Certificate.SharedKeys.v24967, maskMove354), (EN.Certificate.SharedKeys.v29163,
       maskMove1094)]⟩,
     ⟨(blockIndex 64), (blockIndex 179), mark64, mark179, template309, [
       (EN.Certificate.SharedKeys.v24954, maskMove354), (EN.Certificate.SharedKeys.v29160,
       maskMove1094)]⟩,
     ⟨(blockIndex 64), (blockIndex 180), mark64, mark180, template309, [
       (EN.Certificate.SharedKeys.v24979, maskMove354), (EN.Certificate.SharedKeys.v29165,
       maskMove1094)]⟩,
     ⟨(blockIndex 64), (blockIndex 181), mark64, mark181, template310, [
       (EN.Certificate.SharedKeys.v25395, maskMove359), (EN.Certificate.SharedKeys.v29272,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 182), mark64, mark182, template310, [
       (EN.Certificate.SharedKeys.v25409, maskMove359), (EN.Certificate.SharedKeys.v29293,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 183), mark64, mark183, template310, [
       (EN.Certificate.SharedKeys.v25417, maskMove359), (EN.Certificate.SharedKeys.v29303,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 184), mark64, mark184, template310, [
       (EN.Certificate.SharedKeys.v25416, maskMove359), (EN.Certificate.SharedKeys.v29302,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 185), mark64, mark185, template310, [
       (EN.Certificate.SharedKeys.v25400, maskMove359), (EN.Certificate.SharedKeys.v29283,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 186), mark64, mark186, template310, [
       (EN.Certificate.SharedKeys.v25404, maskMove360), (EN.Certificate.SharedKeys.v29306,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 187), mark64, mark187, template310, [
       (EN.Certificate.SharedKeys.v25419, maskMove359), (EN.Certificate.SharedKeys.v29307,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 188), mark64, mark188, template310, [
       (EN.Certificate.SharedKeys.v25412, maskMove360), (EN.Certificate.SharedKeys.v29304,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 189), mark64, mark189, template310, [
       (EN.Certificate.SharedKeys.v25420, maskMove359), (EN.Certificate.SharedKeys.v29309,
       maskMove1096)]⟩,
     ⟨(blockIndex 64), (blockIndex 190), mark64, mark190, template311, [
       (EN.Certificate.SharedKeys.v27731, maskMove387), (EN.Certificate.SharedKeys.v31409,
       maskMove1134)]⟩,
     ⟨(blockIndex 64), (blockIndex 191), mark64, mark191, template311, [
       (EN.Certificate.SharedKeys.v27745, maskMove387), (EN.Certificate.SharedKeys.v31419,
       maskMove1134)]⟩,
     ⟨(blockIndex 64), (blockIndex 192), mark64, mark192, template311, [
       (EN.Certificate.SharedKeys.v27749, maskMove387), (EN.Certificate.SharedKeys.v31429,
       maskMove1134)]⟩,
     ⟨(blockIndex 64), (blockIndex 193), mark64, mark193, template311, [
       (EN.Certificate.SharedKeys.v27748, maskMove387), (EN.Certificate.SharedKeys.v31428,
       maskMove1134)]⟩,
     ⟨(blockIndex 64), (blockIndex 194), mark64, mark194, template311, [
       (EN.Certificate.SharedKeys.v27733, maskMove388), (EN.Certificate.SharedKeys.v31430,
       maskMove1134)]⟩,
     ⟨(blockIndex 64), (blockIndex 195), mark64, mark195, template311, [
       (EN.Certificate.SharedKeys.v27741, maskMove388), (EN.Certificate.SharedKeys.v31432,
       maskMove1134)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11904
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11936


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 196), mark64, mark196, template311, [
      (EN.Certificate.SharedKeys.v27750, maskMove387), (EN.Certificate.SharedKeys.v31433,
      maskMove1134)]⟩,
     ⟨(blockIndex 64), (blockIndex 197), mark64, mark197, template311, [
       (EN.Certificate.SharedKeys.v27752, maskMove387), (EN.Certificate.SharedKeys.v31435,
       maskMove1134)]⟩,
     ⟨(blockIndex 64), (blockIndex 198), mark64, mark198, template312, [
       (EN.Certificate.SharedKeys.v28370, maskMove390), (EN.Certificate.SharedKeys.v31476,
       maskMove1137)]⟩,
     ⟨(blockIndex 64), (blockIndex 199), mark64, mark199, template312, [
       (EN.Certificate.SharedKeys.v28389, maskMove390), (EN.Certificate.SharedKeys.v31486,
       maskMove1137)]⟩,
     ⟨(blockIndex 64), (blockIndex 200), mark64, mark200, template312, [
       (EN.Certificate.SharedKeys.v28398, maskMove390), (EN.Certificate.SharedKeys.v31492,
       maskMove1137)]⟩,
     ⟨(blockIndex 64), (blockIndex 201), mark64, mark201, template312, [
       (EN.Certificate.SharedKeys.v28397, maskMove390), (EN.Certificate.SharedKeys.v31491,
       maskMove1137)]⟩,
     ⟨(blockIndex 64), (blockIndex 202), mark64, mark202, template312, [
       (EN.Certificate.SharedKeys.v28380, maskMove390), (EN.Certificate.SharedKeys.v31477,
       maskMove1138)]⟩,
     ⟨(blockIndex 64), (blockIndex 203), mark64, mark203, template312, [
       (EN.Certificate.SharedKeys.v28399, maskMove390), (EN.Certificate.SharedKeys.v31493,
       maskMove1137)]⟩,
     ⟨(blockIndex 64), (blockIndex 204), mark64, mark204, template312, [
       (EN.Certificate.SharedKeys.v28401, maskMove390), (EN.Certificate.SharedKeys.v31495,
       maskMove1137)]⟩,
     ⟨(blockIndex 64), (blockIndex 205), mark64, mark205, template312, [
       (EN.Certificate.SharedKeys.v28402, maskMove390), (EN.Certificate.SharedKeys.v31496,
       maskMove1137)]⟩,
     ⟨(blockIndex 64), (blockIndex 206), mark64, mark206, template312, [
       (EN.Certificate.SharedKeys.v28403, maskMove390), (EN.Certificate.SharedKeys.v31498,
       maskMove1137)]⟩,
     ⟨(blockIndex 64), (blockIndex 207), mark64, mark207, template313, [
       (EN.Certificate.SharedKeys.v27874, maskMove403), (EN.Certificate.SharedKeys.v31771,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 208), mark64, mark208, template313, [
       (EN.Certificate.SharedKeys.v27914, maskMove403), (EN.Certificate.SharedKeys.v31782,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 209), mark64, mark209, template313, [
       (EN.Certificate.SharedKeys.v27920, maskMove403), (EN.Certificate.SharedKeys.v31793,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 210), mark64, mark210, template313, [
       (EN.Certificate.SharedKeys.v27919, maskMove403), (EN.Certificate.SharedKeys.v31792,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 211), mark64, mark211, template313, [
       (EN.Certificate.SharedKeys.v27884, maskMove403), (EN.Certificate.SharedKeys.v31795,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 212), mark64, mark212, template313, [
       (EN.Certificate.SharedKeys.v27908, maskMove403), (EN.Certificate.SharedKeys.v31797,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 213), mark64, mark213, template313, [
       (EN.Certificate.SharedKeys.v27893, maskMove403), (EN.Certificate.SharedKeys.v31794,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 214), mark64, mark214, template313, [
       (EN.Certificate.SharedKeys.v27921, maskMove403), (EN.Certificate.SharedKeys.v31798,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 215), mark64, mark215, template313, [
       (EN.Certificate.SharedKeys.v27923, maskMove403), (EN.Certificate.SharedKeys.v31800,
       maskMove1149)]⟩,
     ⟨(blockIndex 64), (blockIndex 216), mark64, mark216, template314, [
       (EN.Certificate.SharedKeys.v29042, maskMove405), (EN.Certificate.SharedKeys.v31850,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 217), mark64, mark217, template314, [
       (EN.Certificate.SharedKeys.v29058, maskMove405), (EN.Certificate.SharedKeys.v31861,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 218), mark64, mark218, template314, [
       (EN.Certificate.SharedKeys.v29067, maskMove405), (EN.Certificate.SharedKeys.v31868,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 219), mark64, mark219, template314, [
       (EN.Certificate.SharedKeys.v29066, maskMove405), (EN.Certificate.SharedKeys.v31867,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 220), mark64, mark220, template314, [
       (EN.Certificate.SharedKeys.v29048, maskMove405), (EN.Certificate.SharedKeys.v31851,
       maskMove1153)]⟩,
     ⟨(blockIndex 64), (blockIndex 221), mark64, mark221, template314, [
       (EN.Certificate.SharedKeys.v29052, maskMove406), (EN.Certificate.SharedKeys.v31870,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 222), mark64, mark222, template314, [
       (EN.Certificate.SharedKeys.v29069, maskMove405), (EN.Certificate.SharedKeys.v31872,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 223), mark64, mark223, template314, [
       (EN.Certificate.SharedKeys.v29061, maskMove406), (EN.Certificate.SharedKeys.v31869,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 224), mark64, mark224, template314, [
       (EN.Certificate.SharedKeys.v29070, maskMove405), (EN.Certificate.SharedKeys.v31873,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 225), mark64, mark225, template314, [
       (EN.Certificate.SharedKeys.v29071, maskMove405), (EN.Certificate.SharedKeys.v31875,
       maskMove1152)]⟩,
     ⟨(blockIndex 64), (blockIndex 226), mark64, mark226, template315, [
       (EN.Certificate.SharedKeys.v32213, maskMove507), (EN.Certificate.SharedKeys.v33377,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 227), mark64, mark227, template315, [
       (EN.Certificate.SharedKeys.v32222, maskMove507), (EN.Certificate.SharedKeys.v33387,
       maskMove1252)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11936
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11968


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 228), mark64, mark228, template315, [
      (EN.Certificate.SharedKeys.v32230, maskMove507), (EN.Certificate.SharedKeys.v33396,
      maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 229), mark64, mark229, template315, [
       (EN.Certificate.SharedKeys.v32237, maskMove507), (EN.Certificate.SharedKeys.v33404,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 230), mark64, mark230, template315, [
       (EN.Certificate.SharedKeys.v32240, maskMove507), (EN.Certificate.SharedKeys.v33409,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 231), mark64, mark231, template315, [
       (EN.Certificate.SharedKeys.v32242, maskMove507), (EN.Certificate.SharedKeys.v33410,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 232), mark64, mark232, template315, [
       (EN.Certificate.SharedKeys.v32238, maskMove507), (EN.Certificate.SharedKeys.v33406,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 233), mark64, mark233, template315, [
       (EN.Certificate.SharedKeys.v32239, maskMove507), (EN.Certificate.SharedKeys.v33407,
       maskMove1252)]⟩,
     ⟨(blockIndex 64), (blockIndex 234), mark64, mark234, template316, [
       (EN.Certificate.SharedKeys.v32279, maskMove510), (EN.Certificate.SharedKeys.v33455,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 235), mark64, mark235, template316, [
       (EN.Certificate.SharedKeys.v32288, maskMove510), (EN.Certificate.SharedKeys.v33465,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 236), mark64, mark236, template316, [
       (EN.Certificate.SharedKeys.v32296, maskMove510), (EN.Certificate.SharedKeys.v33474,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 237), mark64, mark237, template316, [
       (EN.Certificate.SharedKeys.v32303, maskMove510), (EN.Certificate.SharedKeys.v33482,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 238), mark64, mark238, template316, [
       (EN.Certificate.SharedKeys.v32269, maskMove510), (EN.Certificate.SharedKeys.v33444,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 239), mark64, mark239, template316, [
       (EN.Certificate.SharedKeys.v32306, maskMove510), (EN.Certificate.SharedKeys.v33487,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 240), mark64, mark240, template316, [
       (EN.Certificate.SharedKeys.v32308, maskMove510), (EN.Certificate.SharedKeys.v33488,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 241), mark64, mark241, template316, [
       (EN.Certificate.SharedKeys.v32304, maskMove510), (EN.Certificate.SharedKeys.v33484,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 242), mark64, mark242, template316, [
       (EN.Certificate.SharedKeys.v32305, maskMove510), (EN.Certificate.SharedKeys.v33485,
       maskMove1254)]⟩,
     ⟨(blockIndex 64), (blockIndex 243), mark64, mark243, template317, [
       (EN.Certificate.SharedKeys.v32711, maskMove517), (EN.Certificate.SharedKeys.v33935,
       maskMove1260)]⟩,
     ⟨(blockIndex 64), (blockIndex 244), mark64, mark244, template317, [
       (EN.Certificate.SharedKeys.v32721, maskMove517), (EN.Certificate.SharedKeys.v33946,
       maskMove1260)]⟩,
     ⟨(blockIndex 64), (blockIndex 245), mark64, mark245, template317, [
       (EN.Certificate.SharedKeys.v32730, maskMove517), (EN.Certificate.SharedKeys.v33955,
       maskMove1260)]⟩,
     ⟨(blockIndex 64), (blockIndex 246), mark64, mark246, template317, [
       (EN.Certificate.SharedKeys.v32738, maskMove517), (EN.Certificate.SharedKeys.v33962,
       maskMove1260)]⟩,
     ⟨(blockIndex 64), (blockIndex 247), mark64, mark247, template317, [
       (EN.Certificate.SharedKeys.v32742, maskMove517), (EN.Certificate.SharedKeys.v33965,
       maskMove1260)]⟩,
     ⟨(blockIndex 64), (blockIndex 248), mark64, mark248, template317, [
       (EN.Certificate.SharedKeys.v32744, maskMove517), (EN.Certificate.SharedKeys.v33966,
       maskMove1260)]⟩,
     ⟨(blockIndex 64), (blockIndex 249), mark64, mark249, template317, [
       (EN.Certificate.SharedKeys.v32739, maskMove517), (EN.Certificate.SharedKeys.v33939,
       maskMove1261)]⟩,
     ⟨(blockIndex 64), (blockIndex 250), mark64, mark250, template317, [
       (EN.Certificate.SharedKeys.v32740, maskMove517), (EN.Certificate.SharedKeys.v33957,
       maskMove1261)]⟩,
     ⟨(blockIndex 64), (blockIndex 251), mark64, mark251, template317, [
       (EN.Certificate.SharedKeys.v32741, maskMove517), (EN.Certificate.SharedKeys.v33963,
       maskMove1260)]⟩,
     ⟨(blockIndex 64), (blockIndex 252), mark64, mark252, template318, [
       (EN.Certificate.SharedKeys.v32789, maskMove520), (EN.Certificate.SharedKeys.v33986,
       maskMove1263)]⟩,
     ⟨(blockIndex 64), (blockIndex 253), mark64, mark253, template318, [
       (EN.Certificate.SharedKeys.v32799, maskMove520), (EN.Certificate.SharedKeys.v33997,
       maskMove1263)]⟩,
     ⟨(blockIndex 64), (blockIndex 254), mark64, mark254, template318, [
       (EN.Certificate.SharedKeys.v32808, maskMove520), (EN.Certificate.SharedKeys.v34006,
       maskMove1263)]⟩,
     ⟨(blockIndex 64), (blockIndex 255), mark64, mark255, template318, [
       (EN.Certificate.SharedKeys.v32816, maskMove520), (EN.Certificate.SharedKeys.v34013,
       maskMove1263)]⟩,
     ⟨(blockIndex 64), (blockIndex 256), mark64, mark256, template318, [
       (EN.Certificate.SharedKeys.v32778, maskMove520), (EN.Certificate.SharedKeys.v33979,
       maskMove1263)]⟩,
     ⟨(blockIndex 64), (blockIndex 257), mark64, mark257, template318, [
       (EN.Certificate.SharedKeys.v32820, maskMove520), (EN.Certificate.SharedKeys.v34016,
       maskMove1263)]⟩,
     ⟨(blockIndex 64), (blockIndex 258), mark64, mark258, template318, [
       (EN.Certificate.SharedKeys.v32822, maskMove520), (EN.Certificate.SharedKeys.v34017,
       maskMove1263)]⟩,
     ⟨(blockIndex 64), (blockIndex 259), mark64, mark259, template318, [
       (EN.Certificate.SharedKeys.v32817, maskMove520), (EN.Certificate.SharedKeys.v33990,
       maskMove1264)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11968
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12000


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 260), mark64, mark260, template318, [
      (EN.Certificate.SharedKeys.v32818, maskMove520), (EN.Certificate.SharedKeys.v34008,
      maskMove1264)]⟩,
     ⟨(blockIndex 64), (blockIndex 261), mark64, mark261, template318, [
       (EN.Certificate.SharedKeys.v32819, maskMove520), (EN.Certificate.SharedKeys.v34014,
       maskMove1263)]⟩,
     ⟨(blockIndex 64), (blockIndex 262), mark64, mark262, template319, [
       (EN.Certificate.SharedKeys.v33164, maskMove556), (EN.Certificate.SharedKeys.v34071,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 263), mark64, mark263, template319, [
       (EN.Certificate.SharedKeys.v33174, maskMove556), (EN.Certificate.SharedKeys.v34078,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 264), mark64, mark264, template319, [
       (EN.Certificate.SharedKeys.v33183, maskMove556), (EN.Certificate.SharedKeys.v34084,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 265), mark64, mark265, template319, [
       (EN.Certificate.SharedKeys.v33191, maskMove556), (EN.Certificate.SharedKeys.v34089,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 266), mark64, mark266, template319, [
       (EN.Certificate.SharedKeys.v33195, maskMove556), (EN.Certificate.SharedKeys.v34090,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 267), mark64, mark267, template319, [
       (EN.Certificate.SharedKeys.v33197, maskMove556), (EN.Certificate.SharedKeys.v34092,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 268), mark64, mark268, template319, [
       (EN.Certificate.SharedKeys.v33192, maskMove556), (EN.Certificate.SharedKeys.v34033,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 269), mark64, mark269, template319, [
       (EN.Certificate.SharedKeys.v33193, maskMove556), (EN.Certificate.SharedKeys.v34054,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 270), mark64, mark270, template319, [
       (EN.Certificate.SharedKeys.v33194, maskMove556), (EN.Certificate.SharedKeys.v34063,
       maskMove1324)]⟩,
     ⟨(blockIndex 64), (blockIndex 271), mark64, mark271, template320, [
       (EN.Certificate.SharedKeys.v33242, maskMove558), (EN.Certificate.SharedKeys.v34162,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 272), mark64, mark272, template320, [
       (EN.Certificate.SharedKeys.v33252, maskMove558), (EN.Certificate.SharedKeys.v34169,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 273), mark64, mark273, template320, [
       (EN.Certificate.SharedKeys.v33261, maskMove558), (EN.Certificate.SharedKeys.v34175,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 274), mark64, mark274, template320, [
       (EN.Certificate.SharedKeys.v33269, maskMove558), (EN.Certificate.SharedKeys.v34180,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 275), mark64, mark275, template320, [
       (EN.Certificate.SharedKeys.v33231, maskMove558), (EN.Certificate.SharedKeys.v34112,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 276), mark64, mark276, template320, [
       (EN.Certificate.SharedKeys.v33273, maskMove558), (EN.Certificate.SharedKeys.v34181,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 277), mark64, mark277, template320, [
       (EN.Certificate.SharedKeys.v33275, maskMove558), (EN.Certificate.SharedKeys.v34183,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 278), mark64, mark278, template320, [
       (EN.Certificate.SharedKeys.v33270, maskMove558), (EN.Certificate.SharedKeys.v34124,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 279), mark64, mark279, template320, [
       (EN.Certificate.SharedKeys.v33271, maskMove558), (EN.Certificate.SharedKeys.v34145,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 280), mark64, mark280, template320, [
       (EN.Certificate.SharedKeys.v33272, maskMove558), (EN.Certificate.SharedKeys.v34154,
       maskMove1327)]⟩,
     ⟨(blockIndex 64), (blockIndex 281), mark64, mark281, template321, [
       (EN.Certificate.SharedKeys.v33834, maskMove566), (EN.Certificate.SharedKeys.v34253,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 282), mark64, mark282, template321, [
       (EN.Certificate.SharedKeys.v33845, maskMove566), (EN.Certificate.SharedKeys.v34260,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 283), mark64, mark283, template321, [
       (EN.Certificate.SharedKeys.v33854, maskMove566), (EN.Certificate.SharedKeys.v34266,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 284), mark64, mark284, template321, [
       (EN.Certificate.SharedKeys.v33861, maskMove566), (EN.Certificate.SharedKeys.v34271,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 285), mark64, mark285, template321, [
       (EN.Certificate.SharedKeys.v33863, maskMove566), (EN.Certificate.SharedKeys.v34272,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 286), mark64, mark286, template321, [
       (EN.Certificate.SharedKeys.v33865, maskMove566), (EN.Certificate.SharedKeys.v34274,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 287), mark64, mark287, template321, [
       (EN.Certificate.SharedKeys.v33838, maskMove567), (EN.Certificate.SharedKeys.v34203,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 288), mark64, mark288, template321, [
       (EN.Certificate.SharedKeys.v33848, maskMove567), (EN.Certificate.SharedKeys.v34215,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 289), mark64, mark289, template321, [
       (EN.Certificate.SharedKeys.v33856, maskMove567), (EN.Certificate.SharedKeys.v34236,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 290), mark64, mark290, template321, [
       (EN.Certificate.SharedKeys.v33862, maskMove566), (EN.Certificate.SharedKeys.v34245,
       maskMove1340)]⟩,
     ⟨(blockIndex 64), (blockIndex 291), mark64, mark291, template322, [
       (EN.Certificate.SharedKeys.v33889, maskMove569), (EN.Certificate.SharedKeys.v34358,
       maskMove1345)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12000
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12032


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 292), mark64, mark292, template322, [
      (EN.Certificate.SharedKeys.v33900, maskMove569), (EN.Certificate.SharedKeys.v34365,
      maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 293), mark64, mark293, template322, [
       (EN.Certificate.SharedKeys.v33909, maskMove569), (EN.Certificate.SharedKeys.v34371,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 294), mark64, mark294, template322, [
       (EN.Certificate.SharedKeys.v33916, maskMove569), (EN.Certificate.SharedKeys.v34376,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 295), mark64, mark295, template322, [
       (EN.Certificate.SharedKeys.v33881, maskMove569), (EN.Certificate.SharedKeys.v34295,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 296), mark64, mark296, template322, [
       (EN.Certificate.SharedKeys.v33918, maskMove569), (EN.Certificate.SharedKeys.v34377,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 297), mark64, mark297, template322, [
       (EN.Certificate.SharedKeys.v33920, maskMove569), (EN.Certificate.SharedKeys.v34379,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 298), mark64, mark298, template322, [
       (EN.Certificate.SharedKeys.v33893, maskMove570), (EN.Certificate.SharedKeys.v34308,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 299), mark64, mark299, template322, [
       (EN.Certificate.SharedKeys.v33903, maskMove570), (EN.Certificate.SharedKeys.v34320,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 300), mark64, mark300, template322, [
       (EN.Certificate.SharedKeys.v33911, maskMove570), (EN.Certificate.SharedKeys.v34341,
       maskMove1345)]⟩,
     ⟨(blockIndex 64), (blockIndex 301), mark64, mark301, template322, [
       (EN.Certificate.SharedKeys.v33917, maskMove569), (EN.Certificate.SharedKeys.v34350,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 65), mark65, mark65, template298, [
       (EN.Certificate.SharedKeys.v19492, maskMove151), (EN.Certificate.SharedKeys.v23310,
       maskMove894)]⟩,
     ⟨(blockIndex 65), (blockIndex 66), mark65, mark66, template298, [
       (EN.Certificate.SharedKeys.v19494, maskMove151), (EN.Certificate.SharedKeys.v23312,
       maskMove894)]⟩,
     ⟨(blockIndex 65), (blockIndex 67), mark65, mark67, template298, [
       (EN.Certificate.SharedKeys.v19493, maskMove152), (EN.Certificate.SharedKeys.v23311,
       maskMove895)]⟩,
     ⟨(blockIndex 65), (blockIndex 68), mark65, mark68, template298, [
       (EN.Certificate.SharedKeys.v19495, maskMove152), (EN.Certificate.SharedKeys.v23313,
       maskMove895)]⟩,
     ⟨(blockIndex 65), (blockIndex 69), mark65, mark69, template299, [
       (EN.Certificate.SharedKeys.v19665, maskMove153), (EN.Certificate.SharedKeys.v23374,
       maskMove896)]⟩,
     ⟨(blockIndex 65), (blockIndex 70), mark65, mark70, template299, [
       (EN.Certificate.SharedKeys.v19675, maskMove153), (EN.Certificate.SharedKeys.v23383,
       maskMove896)]⟩,
     ⟨(blockIndex 65), (blockIndex 71), mark65, mark71, template299, [
       (EN.Certificate.SharedKeys.v19692, maskMove153), (EN.Certificate.SharedKeys.v23392,
       maskMove896)]⟩,
     ⟨(blockIndex 65), (blockIndex 72), mark65, mark72, template299, [
       (EN.Certificate.SharedKeys.v19699, maskMove153), (EN.Certificate.SharedKeys.v23398,
       maskMove896)]⟩,
     ⟨(blockIndex 65), (blockIndex 73), mark65, mark73, template299, [
       (EN.Certificate.SharedKeys.v19684, maskMove153), (EN.Certificate.SharedKeys.v23384,
       maskMove897)]⟩,
     ⟨(blockIndex 65), (blockIndex 74), mark65, mark74, template299, [
       (EN.Certificate.SharedKeys.v19705, maskMove153), (EN.Certificate.SharedKeys.v23403,
       maskMove896)]⟩,
     ⟨(blockIndex 65), (blockIndex 75), mark65, mark75, template299, [
       (EN.Certificate.SharedKeys.v19708, maskMove153), (EN.Certificate.SharedKeys.v23406,
       maskMove896)]⟩,
     ⟨(blockIndex 65), (blockIndex 76), mark65, mark76, template299, [
       (EN.Certificate.SharedKeys.v19706, maskMove153), (EN.Certificate.SharedKeys.v23404,
       maskMove896)]⟩,
     ⟨(blockIndex 65), (blockIndex 77), mark65, mark77, template299, [
       (EN.Certificate.SharedKeys.v19709, maskMove153), (EN.Certificate.SharedKeys.v23407,
       maskMove896)]⟩,
     ⟨(blockIndex 65), (blockIndex 103), mark65, mark103, template300, [
       (EN.Certificate.SharedKeys.v24256, maskMove186), (EN.Certificate.SharedKeys.v27043,
       maskMove936)]⟩,
     ⟨(blockIndex 65), (blockIndex 104), mark65, mark104, template300, [
       (EN.Certificate.SharedKeys.v24257, maskMove186), (EN.Certificate.SharedKeys.v27044,
       maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 105), mark65, mark105, template300, [
       (EN.Certificate.SharedKeys.v24258, maskMove186), (EN.Certificate.SharedKeys.v27038,
       maskMove936)]⟩,
     ⟨(blockIndex 65), (blockIndex 106), mark65, mark106, template300, [
       (EN.Certificate.SharedKeys.v24261, maskMove186), (EN.Certificate.SharedKeys.v27046,
       maskMove936)]⟩,
     ⟨(blockIndex 65), (blockIndex 107), mark65, mark107, template301, [
       (EN.Certificate.SharedKeys.v24368, maskMove188), (EN.Certificate.SharedKeys.v27125,
       maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 108), mark65, mark108, template301, [
       (EN.Certificate.SharedKeys.v24376, maskMove188), (EN.Certificate.SharedKeys.v27146,
       maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 109), mark65, mark109, template301, [
       (EN.Certificate.SharedKeys.v24384, maskMove188), (EN.Certificate.SharedKeys.v27155,
       maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 110), mark65, mark110, template301, [
       (EN.Certificate.SharedKeys.v24391, maskMove188), (EN.Certificate.SharedKeys.v27163,
       maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 111), mark65, mark111, template301, [
       (EN.Certificate.SharedKeys.v24384, maskMove189), (EN.Certificate.SharedKeys.v27136,
       maskMove938)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12032
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12064


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 112), mark65, mark112, template301, [
      (EN.Certificate.SharedKeys.v24396, maskMove188), (EN.Certificate.SharedKeys.v27181,
      maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 113), mark65, mark113, template301, [
       (EN.Certificate.SharedKeys.v24397, maskMove188), (EN.Certificate.SharedKeys.v27182,
       maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 114), mark65, mark114, template301, [
       (EN.Certificate.SharedKeys.v24397, maskMove189), (EN.Certificate.SharedKeys.v27170,
       maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 115), mark65, mark115, template301, [
       (EN.Certificate.SharedKeys.v24400, maskMove188), (EN.Certificate.SharedKeys.v27184,
       maskMove938)]⟩,
     ⟨(blockIndex 65), (blockIndex 116), mark65, mark116, template302, [
       (EN.Certificate.SharedKeys.v25796, maskMove240), (EN.Certificate.SharedKeys.v30523,
       maskMove985)]⟩,
     ⟨(blockIndex 65), (blockIndex 117), mark65, mark117, template302, [
       (EN.Certificate.SharedKeys.v25787, maskMove240), (EN.Certificate.SharedKeys.v30533,
       maskMove985)]⟩,
     ⟨(blockIndex 65), (blockIndex 118), mark65, mark118, template302, [
       (EN.Certificate.SharedKeys.v25804, maskMove240), (EN.Certificate.SharedKeys.v30542,
       maskMove985)]⟩,
     ⟨(blockIndex 65), (blockIndex 119), mark65, mark119, template302, [
       (EN.Certificate.SharedKeys.v25811, maskMove240), (EN.Certificate.SharedKeys.v30550,
       maskMove985)]⟩,
     ⟨(blockIndex 65), (blockIndex 120), mark65, mark120, template302, [
       (EN.Certificate.SharedKeys.v25817, maskMove240), (EN.Certificate.SharedKeys.v30557,
       maskMove985)]⟩,
     ⟨(blockIndex 65), (blockIndex 121), mark65, mark121, template302, [
       (EN.Certificate.SharedKeys.v25820, maskMove240), (EN.Certificate.SharedKeys.v30559,
       maskMove985)]⟩,
     ⟨(blockIndex 65), (blockIndex 122), mark65, mark122, template302, [
       (EN.Certificate.SharedKeys.v25818, maskMove240), (EN.Certificate.SharedKeys.v30560,
       maskMove985)]⟩,
     ⟨(blockIndex 65), (blockIndex 123), mark65, mark123, template302, [
       (EN.Certificate.SharedKeys.v25822, maskMove240), (EN.Certificate.SharedKeys.v30562,
       maskMove985)]⟩,
     ⟨(blockIndex 65), (blockIndex 124), mark65, mark124, template303, [
       (EN.Certificate.SharedKeys.v25925, maskMove242), (EN.Certificate.SharedKeys.v30590,
       maskMove988)]⟩,
     ⟨(blockIndex 65), (blockIndex 125), mark65, mark125, template303, [
       (EN.Certificate.SharedKeys.v25925, maskMove243), (EN.Certificate.SharedKeys.v30600,
       maskMove988)]⟩,
     ⟨(blockIndex 65), (blockIndex 126), mark65, mark126, template303, [
       (EN.Certificate.SharedKeys.v25934, maskMove243), (EN.Certificate.SharedKeys.v30606,
       maskMove988)]⟩,
     ⟨(blockIndex 65), (blockIndex 127), mark65, mark127, template303, [
       (EN.Certificate.SharedKeys.v25941, maskMove242), (EN.Certificate.SharedKeys.v30611,
       maskMove988)]⟩,
     ⟨(blockIndex 65), (blockIndex 128), mark65, mark128, template303, [
       (EN.Certificate.SharedKeys.v25934, maskMove242), (EN.Certificate.SharedKeys.v30593,
       maskMove989)]⟩,
     ⟨(blockIndex 65), (blockIndex 129), mark65, mark129, template303, [
       (EN.Certificate.SharedKeys.v25945, maskMove242), (EN.Certificate.SharedKeys.v30615,
       maskMove988)]⟩,
     ⟨(blockIndex 65), (blockIndex 130), mark65, mark130, template303, [
       (EN.Certificate.SharedKeys.v25946, maskMove242), (EN.Certificate.SharedKeys.v30617,
       maskMove988)]⟩,
     ⟨(blockIndex 65), (blockIndex 131), mark65, mark131, template303, [
       (EN.Certificate.SharedKeys.v25946, maskMove243), (EN.Certificate.SharedKeys.v30618,
       maskMove988)]⟩,
     ⟨(blockIndex 65), (blockIndex 132), mark65, mark132, template303, [
       (EN.Certificate.SharedKeys.v25948, maskMove242), (EN.Certificate.SharedKeys.v30620,
       maskMove988)]⟩,
     ⟨(blockIndex 65), (blockIndex 133), mark65, mark133, template304, [
       (EN.Certificate.SharedKeys.v26656, maskMove253), (EN.Certificate.SharedKeys.v31022,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 134), mark65, mark134, template304, [
       (EN.Certificate.SharedKeys.v26666, maskMove253), (EN.Certificate.SharedKeys.v31033,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 135), mark65, mark135, template304, [
       (EN.Certificate.SharedKeys.v26675, maskMove253), (EN.Certificate.SharedKeys.v31043,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 136), mark65, mark136, template304, [
       (EN.Certificate.SharedKeys.v26683, maskMove253), (EN.Certificate.SharedKeys.v31052,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 137), mark65, mark137, template304, [
       (EN.Certificate.SharedKeys.v26690, maskMove253), (EN.Certificate.SharedKeys.v31067,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 138), mark65, mark138, template304, [
       (EN.Certificate.SharedKeys.v26692, maskMove253), (EN.Certificate.SharedKeys.v31069,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 139), mark65, mark139, template304, [
       (EN.Certificate.SharedKeys.v26691, maskMove253), (EN.Certificate.SharedKeys.v31060,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 140), mark65, mark140, template304, [
       (EN.Certificate.SharedKeys.v26694, maskMove253), (EN.Certificate.SharedKeys.v31070,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 141), mark65, mark141, template304, [
       (EN.Certificate.SharedKeys.v26696, maskMove253), (EN.Certificate.SharedKeys.v31072,
       maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 142), mark65, mark142, template305, [
       (EN.Certificate.SharedKeys.v26910, maskMove255), (EN.Certificate.SharedKeys.v31101,
       maskMove1003)]⟩,
     ⟨(blockIndex 65), (blockIndex 143), mark65, mark143, template305, [
       (EN.Certificate.SharedKeys.v26921, maskMove255), (EN.Certificate.SharedKeys.v31112,
       maskMove1003)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12064
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12096


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 144), mark65, mark144, template305, [
      (EN.Certificate.SharedKeys.v26940, maskMove255), (EN.Certificate.SharedKeys.v31119,
      maskMove1003)]⟩,
     ⟨(blockIndex 65), (blockIndex 145), mark65, mark145, template305, [
       (EN.Certificate.SharedKeys.v26948, maskMove255), (EN.Certificate.SharedKeys.v31125,
       maskMove1003)]⟩,
     ⟨(blockIndex 65), (blockIndex 146), mark65, mark146, template305, [
       (EN.Certificate.SharedKeys.v26931, maskMove255), (EN.Certificate.SharedKeys.v31104,
       maskMove1004)]⟩,
     ⟨(blockIndex 65), (blockIndex 147), mark65, mark147, template305, [
       (EN.Certificate.SharedKeys.v26955, maskMove255), (EN.Certificate.SharedKeys.v31134,
       maskMove1003)]⟩,
     ⟨(blockIndex 65), (blockIndex 148), mark65, mark148, template305, [
       (EN.Certificate.SharedKeys.v26957, maskMove255), (EN.Certificate.SharedKeys.v31136,
       maskMove1003)]⟩,
     ⟨(blockIndex 65), (blockIndex 149), mark65, mark149, template305, [
       (EN.Certificate.SharedKeys.v26956, maskMove255), (EN.Certificate.SharedKeys.v31130,
       maskMove1003)]⟩,
     ⟨(blockIndex 65), (blockIndex 150), mark65, mark150, template305, [
       (EN.Certificate.SharedKeys.v26959, maskMove255), (EN.Certificate.SharedKeys.v31137,
       maskMove1003)]⟩,
     ⟨(blockIndex 65), (blockIndex 151), mark65, mark151, template305, [
       (EN.Certificate.SharedKeys.v26961, maskMove255), (EN.Certificate.SharedKeys.v31139,
       maskMove1003)]⟩,
     ⟨(blockIndex 65), (blockIndex 152), mark65, mark152, template306, [
       (EN.Certificate.SharedKeys.v06432, maskMove19)]⟩,
     ⟨(blockIndex 65), (blockIndex 153), mark65, mark153, template307, [
       (EN.Certificate.SharedKeys.v24712, maskMove339), (EN.Certificate.SharedKeys.v28483,
       maskMove1085)]⟩,
     ⟨(blockIndex 65), (blockIndex 154), mark65, mark154, template306, [
       (EN.Certificate.SharedKeys.v06481, maskMove19)]⟩,
     ⟨(blockIndex 65), (blockIndex 155), mark65, mark155, template307, [
       (EN.Certificate.SharedKeys.v24724, maskMove339), (EN.Certificate.SharedKeys.v28492,
       maskMove1085)]⟩,
     ⟨(blockIndex 65), (blockIndex 156), mark65, mark156, template306, [
       (EN.Certificate.SharedKeys.v06523, maskMove19)]⟩,
     ⟨(blockIndex 65), (blockIndex 157), mark65, mark157, template307, [
       (EN.Certificate.SharedKeys.v24725, maskMove339), (EN.Certificate.SharedKeys.v28507,
       maskMove1085)]⟩,
     ⟨(blockIndex 65), (blockIndex 158), mark65, mark158, template306, [
       (EN.Certificate.SharedKeys.v06558, maskMove19)]⟩,
     ⟨(blockIndex 65), (blockIndex 159), mark65, mark159, template307, [
       (EN.Certificate.SharedKeys.v24723, maskMove339), (EN.Certificate.SharedKeys.v28500,
       maskMove1085)]⟩,
     ⟨(blockIndex 65), (blockIndex 160), mark65, mark160, template306, [
       (EN.Certificate.SharedKeys.v06586, maskMove19)]⟩,
     ⟨(blockIndex 65), (blockIndex 161), mark65, mark161, template307, [
       (EN.Certificate.SharedKeys.v24720, maskMove339), (EN.Certificate.SharedKeys.v28518,
       maskMove1085)]⟩,
     ⟨(blockIndex 65), (blockIndex 162), mark65, mark162, template306, [
       (EN.Certificate.SharedKeys.v06600, maskMove19)]⟩,
     ⟨(blockIndex 65), (blockIndex 163), mark65, mark163, template307, [
       (EN.Certificate.SharedKeys.v24722, maskMove339), (EN.Certificate.SharedKeys.v28519,
       maskMove1085)]⟩,
     ⟨(blockIndex 65), (blockIndex 164), mark65, mark164, template307, [
       (EN.Certificate.SharedKeys.v24726, maskMove339), (EN.Certificate.SharedKeys.v28521,
       maskMove1085)]⟩,
     ⟨(blockIndex 65), (blockIndex 165), mark65, mark165, template308, [
       (EN.Certificate.SharedKeys.v25196, maskMove342), (EN.Certificate.SharedKeys.v28594,
       maskMove1087)]⟩,
     ⟨(blockIndex 65), (blockIndex 166), mark65, mark166, template308, [
       (EN.Certificate.SharedKeys.v25212, maskMove342), (EN.Certificate.SharedKeys.v28613,
       maskMove1087)]⟩,
     ⟨(blockIndex 65), (blockIndex 167), mark65, mark167, template308, [
       (EN.Certificate.SharedKeys.v25218, maskMove342), (EN.Certificate.SharedKeys.v28628,
       maskMove1087)]⟩,
     ⟨(blockIndex 65), (blockIndex 168), mark65, mark168, template308, [
       (EN.Certificate.SharedKeys.v25205, maskMove342), (EN.Certificate.SharedKeys.v28621,
       maskMove1087)]⟩,
     ⟨(blockIndex 65), (blockIndex 169), mark65, mark169, template308, [
       (EN.Certificate.SharedKeys.v25205, maskMove343), (EN.Certificate.SharedKeys.v28604,
       maskMove1087)]⟩,
     ⟨(blockIndex 65), (blockIndex 170), mark65, mark170, template308, [
       (EN.Certificate.SharedKeys.v25223, maskMove342), (EN.Certificate.SharedKeys.v28639,
       maskMove1087)]⟩,
     ⟨(blockIndex 65), (blockIndex 171), mark65, mark171, template308, [
       (EN.Certificate.SharedKeys.v25225, maskMove342), (EN.Certificate.SharedKeys.v28640,
       maskMove1087)]⟩,
     ⟨(blockIndex 65), (blockIndex 172), mark65, mark172, template308, [
       (EN.Certificate.SharedKeys.v25226, maskMove342), (EN.Certificate.SharedKeys.v28642,
       maskMove1087)]⟩,
     ⟨(blockIndex 65), (blockIndex 173), mark65, mark173, template309, [
       (EN.Certificate.SharedKeys.v24932, maskMove354), (EN.Certificate.SharedKeys.v29143,
       maskMove1094)]⟩,
     ⟨(blockIndex 65), (blockIndex 174), mark65, mark174, template309, [
       (EN.Certificate.SharedKeys.v24945, maskMove354), (EN.Certificate.SharedKeys.v29153,
       maskMove1094)]⟩,
     ⟨(blockIndex 65), (blockIndex 175), mark65, mark175, template309, [
       (EN.Certificate.SharedKeys.v24947, maskMove354), (EN.Certificate.SharedKeys.v29170,
       maskMove1094)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12096
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12128


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 176), mark65, mark176, template309, [
      (EN.Certificate.SharedKeys.v24946, maskMove354), (EN.Certificate.SharedKeys.v29162,
      maskMove1094)]⟩,
     ⟨(blockIndex 65), (blockIndex 177), mark65, mark177, template309, [
       (EN.Certificate.SharedKeys.v24941, maskMove354), (EN.Certificate.SharedKeys.v29188,
       maskMove1094)]⟩,
     ⟨(blockIndex 65), (blockIndex 178), mark65, mark178, template309, [
       (EN.Certificate.SharedKeys.v24944, maskMove354), (EN.Certificate.SharedKeys.v29189,
       maskMove1094)]⟩,
     ⟨(blockIndex 65), (blockIndex 179), mark65, mark179, template309, [
       (EN.Certificate.SharedKeys.v24942, maskMove354), (EN.Certificate.SharedKeys.v29177,
       maskMove1094)]⟩,
     ⟨(blockIndex 65), (blockIndex 180), mark65, mark180, template309, [
       (EN.Certificate.SharedKeys.v24949, maskMove354), (EN.Certificate.SharedKeys.v29191,
       maskMove1094)]⟩,
     ⟨(blockIndex 65), (blockIndex 181), mark65, mark181, template310, [
       (EN.Certificate.SharedKeys.v25393, maskMove360), (EN.Certificate.SharedKeys.v29276,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 182), mark65, mark182, template310, [
       (EN.Certificate.SharedKeys.v25402, maskMove360), (EN.Certificate.SharedKeys.v29297,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 183), mark65, mark183, template310, [
       (EN.Certificate.SharedKeys.v25405, maskMove360), (EN.Certificate.SharedKeys.v29314,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 184), mark65, mark184, template310, [
       (EN.Certificate.SharedKeys.v25404, maskMove360), (EN.Certificate.SharedKeys.v29306,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 185), mark65, mark185, template310, [
       (EN.Certificate.SharedKeys.v25403, maskMove359), (EN.Certificate.SharedKeys.v29287,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 186), mark65, mark186, template310, [
       (EN.Certificate.SharedKeys.v25398, maskMove360), (EN.Certificate.SharedKeys.v29332,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 187), mark65, mark187, template310, [
       (EN.Certificate.SharedKeys.v25401, maskMove360), (EN.Certificate.SharedKeys.v29333,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 188), mark65, mark188, template310, [
       (EN.Certificate.SharedKeys.v25399, maskMove360), (EN.Certificate.SharedKeys.v29321,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 189), mark65, mark189, template310, [
       (EN.Certificate.SharedKeys.v25407, maskMove360), (EN.Certificate.SharedKeys.v29335,
       maskMove1096)]⟩,
     ⟨(blockIndex 65), (blockIndex 190), mark65, mark190, template311, [
       (EN.Certificate.SharedKeys.v27727, maskMove387), (EN.Certificate.SharedKeys.v31411,
       maskMove1134)]⟩,
     ⟨(blockIndex 65), (blockIndex 191), mark65, mark191, template311, [
       (EN.Certificate.SharedKeys.v27730, maskMove388), (EN.Certificate.SharedKeys.v31421,
       maskMove1134)]⟩,
     ⟨(blockIndex 65), (blockIndex 192), mark65, mark192, template311, [
       (EN.Certificate.SharedKeys.v27734, maskMove388), (EN.Certificate.SharedKeys.v31438,
       maskMove1134)]⟩,
     ⟨(blockIndex 65), (blockIndex 193), mark65, mark193, template311, [
       (EN.Certificate.SharedKeys.v27733, maskMove388), (EN.Certificate.SharedKeys.v31430,
       maskMove1134)]⟩,
     ⟨(blockIndex 65), (blockIndex 194), mark65, mark194, template311, [
       (EN.Certificate.SharedKeys.v27726, maskMove388), (EN.Certificate.SharedKeys.v31445,
       maskMove1134)]⟩,
     ⟨(blockIndex 65), (blockIndex 195), mark65, mark195, template311, [
       (EN.Certificate.SharedKeys.v27728, maskMove388), (EN.Certificate.SharedKeys.v31447,
       maskMove1134)]⟩,
     ⟨(blockIndex 65), (blockIndex 196), mark65, mark196, template311, [
       (EN.Certificate.SharedKeys.v27731, maskMove388), (EN.Certificate.SharedKeys.v31448,
       maskMove1134)]⟩,
     ⟨(blockIndex 65), (blockIndex 197), mark65, mark197, template311, [
       (EN.Certificate.SharedKeys.v27735, maskMove388), (EN.Certificate.SharedKeys.v31450,
       maskMove1134)]⟩,
     ⟨(blockIndex 65), (blockIndex 198), mark65, mark198, template312, [
       (EN.Certificate.SharedKeys.v28372, maskMove390), (EN.Certificate.SharedKeys.v31478,
       maskMove1137)]⟩,
     ⟨(blockIndex 65), (blockIndex 199), mark65, mark199, template312, [
       (EN.Certificate.SharedKeys.v28391, maskMove390), (EN.Certificate.SharedKeys.v31487,
       maskMove1137)]⟩,
     ⟨(blockIndex 65), (blockIndex 200), mark65, mark200, template312, [
       (EN.Certificate.SharedKeys.v28406, maskMove390), (EN.Certificate.SharedKeys.v31496,
       maskMove1138)]⟩,
     ⟨(blockIndex 65), (blockIndex 201), mark65, mark201, template312, [
       (EN.Certificate.SharedKeys.v28399, maskMove390), (EN.Certificate.SharedKeys.v31493,
       maskMove1137)]⟩,
     ⟨(blockIndex 65), (blockIndex 202), mark65, mark202, template312, [
       (EN.Certificate.SharedKeys.v28382, maskMove390), (EN.Certificate.SharedKeys.v31481,
       maskMove1138)]⟩,
     ⟨(blockIndex 65), (blockIndex 203), mark65, mark203, template312, [
       (EN.Certificate.SharedKeys.v28412, maskMove390), (EN.Certificate.SharedKeys.v31500,
       maskMove1137)]⟩,
     ⟨(blockIndex 65), (blockIndex 204), mark65, mark204, template312, [
       (EN.Certificate.SharedKeys.v28414, maskMove390), (EN.Certificate.SharedKeys.v31502,
       maskMove1137)]⟩,
     ⟨(blockIndex 65), (blockIndex 205), mark65, mark205, template312, [
       (EN.Certificate.SharedKeys.v28415, maskMove390), (EN.Certificate.SharedKeys.v31503,
       maskMove1137)]⟩,
     ⟨(blockIndex 65), (blockIndex 206), mark65, mark206, template312, [
       (EN.Certificate.SharedKeys.v28416, maskMove390), (EN.Certificate.SharedKeys.v31505,
       maskMove1137)]⟩,
     ⟨(blockIndex 65), (blockIndex 207), mark65, mark207, template313, [
       (EN.Certificate.SharedKeys.v27869, maskMove403), (EN.Certificate.SharedKeys.v31774,
       maskMove1149)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12128
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1216


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 140), mark7, mark140, template76, [
      (EN.Certificate.SharedKeys.v17872, maskMove217), (EN.Certificate.SharedKeys.v19807,
      maskMove960)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), mark7, mark142, template77, [
       (EN.Certificate.SharedKeys.v17895, maskMove220), (EN.Certificate.SharedKeys.v19853,
       maskMove962)]⟩,
     ⟨(blockIndex 7), (blockIndex 143), mark7, mark143, template77, [
       (EN.Certificate.SharedKeys.v17897, maskMove220), (EN.Certificate.SharedKeys.v19854,
       maskMove962)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), mark7, mark145, template77, [
       (EN.Certificate.SharedKeys.v17898, maskMove220), (EN.Certificate.SharedKeys.v19856,
       maskMove962)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), mark7, mark146, template77, [
       (EN.Certificate.SharedKeys.v17896, maskMove220), (EN.Certificate.SharedKeys.v19845,
       maskMove962)]⟩,
     ⟨(blockIndex 7), (blockIndex 147), mark7, mark147, template77, [
       (EN.Certificate.SharedKeys.v17900, maskMove220), (EN.Certificate.SharedKeys.v19860,
       maskMove962)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), mark7, mark149, template77, [
       (EN.Certificate.SharedKeys.v17899, maskMove220), (EN.Certificate.SharedKeys.v19857,
       maskMove962)]⟩,
     ⟨(blockIndex 7), (blockIndex 150), mark7, mark150, template77, [
       (EN.Certificate.SharedKeys.v17901, maskMove220), (EN.Certificate.SharedKeys.v19858,
       maskMove962)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), mark7, mark152, template78, [
       (EN.Certificate.SharedKeys.v04128, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 153), mark7, mark153, template79, [
       (EN.Certificate.SharedKeys.v16791, maskMove291), (EN.Certificate.SharedKeys.v19904,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 154), mark7, mark154, template78, [
       (EN.Certificate.SharedKeys.v04133, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), mark7, mark155, template79, [
       (EN.Certificate.SharedKeys.v16793, maskMove291), (EN.Certificate.SharedKeys.v19906,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 158), mark7, mark158, template78, [
       (EN.Certificate.SharedKeys.v04140, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 159), mark7, mark159, template79, [
       (EN.Certificate.SharedKeys.v16792, maskMove291), (EN.Certificate.SharedKeys.v19905,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 160), mark7, mark160, template78, [
       (EN.Certificate.SharedKeys.v04145, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 161), mark7, mark161, template79, [
       (EN.Certificate.SharedKeys.v16795, maskMove291), (EN.Certificate.SharedKeys.v19907,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 164), mark7, mark164, template79, [
       (EN.Certificate.SharedKeys.v16796, maskMove291), (EN.Certificate.SharedKeys.v19908,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 165), mark7, mark165, template80, [
       (EN.Certificate.SharedKeys.v16834, maskMove293), (EN.Certificate.SharedKeys.v19925,
       maskMove1049)]⟩,
     ⟨(blockIndex 7), (blockIndex 166), mark7, mark166, template80, [
       (EN.Certificate.SharedKeys.v16836, maskMove293), (EN.Certificate.SharedKeys.v19928,
       maskMove1049)]⟩,
     ⟨(blockIndex 7), (blockIndex 168), mark7, mark168, template80, [
       (EN.Certificate.SharedKeys.v16835, maskMove293), (EN.Certificate.SharedKeys.v19927,
       maskMove1049)]⟩,
     ⟨(blockIndex 7), (blockIndex 169), mark7, mark169, template80, [
       (EN.Certificate.SharedKeys.v16835, maskMove294), (EN.Certificate.SharedKeys.v19926,
       maskMove1049)]⟩,
     ⟨(blockIndex 7), (blockIndex 170), mark7, mark170, template80, [
       (EN.Certificate.SharedKeys.v16838, maskMove293), (EN.Certificate.SharedKeys.v19929,
       maskMove1049)]⟩,
     ⟨(blockIndex 7), (blockIndex 172), mark7, mark172, template80, [
       (EN.Certificate.SharedKeys.v16839, maskMove293), (EN.Certificate.SharedKeys.v19930,
       maskMove1049)]⟩,
     ⟨(blockIndex 7), (blockIndex 173), mark7, mark173, template81, [
       (EN.Certificate.SharedKeys.v17135, maskMove311), (EN.Certificate.SharedKeys.v19952,
       maskMove1063)]⟩,
     ⟨(blockIndex 7), (blockIndex 174), mark7, mark174, template81, [
       (EN.Certificate.SharedKeys.v17137, maskMove311), (EN.Certificate.SharedKeys.v19954,
       maskMove1063)]⟩,
     ⟨(blockIndex 7), (blockIndex 176), mark7, mark176, template81, [
       (EN.Certificate.SharedKeys.v17136, maskMove311), (EN.Certificate.SharedKeys.v19953,
       maskMove1063)]⟩,
     ⟨(blockIndex 7), (blockIndex 177), mark7, mark177, template81, [
       (EN.Certificate.SharedKeys.v17140, maskMove311), (EN.Certificate.SharedKeys.v19956,
       maskMove1063)]⟩,
     ⟨(blockIndex 7), (blockIndex 179), mark7, mark179, template81, [
       (EN.Certificate.SharedKeys.v17139, maskMove311), (EN.Certificate.SharedKeys.v19955,
       maskMove1063)]⟩,
     ⟨(blockIndex 7), (blockIndex 180), mark7, mark180, template81, [
       (EN.Certificate.SharedKeys.v17141, maskMove311), (EN.Certificate.SharedKeys.v19957,
       maskMove1063)]⟩,
     ⟨(blockIndex 7), (blockIndex 181), mark7, mark181, template82, [
       (EN.Certificate.SharedKeys.v17197, maskMove313), (EN.Certificate.SharedKeys.v19979,
       maskMove1066)]⟩,
     ⟨(blockIndex 7), (blockIndex 182), mark7, mark182, template82, [
       (EN.Certificate.SharedKeys.v17200, maskMove313), (EN.Certificate.SharedKeys.v19982,
       maskMove1066)]⟩,
     ⟨(blockIndex 7), (blockIndex 184), mark7, mark184, template82, [
       (EN.Certificate.SharedKeys.v17199, maskMove313), (EN.Certificate.SharedKeys.v19981,
       maskMove1066)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1216
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12160


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 208), mark65, mark208, template313, [
      (EN.Certificate.SharedKeys.v27883, maskMove403), (EN.Certificate.SharedKeys.v31785,
      maskMove1149)]⟩,
     ⟨(blockIndex 65), (blockIndex 209), mark65, mark209, template313, [
       (EN.Certificate.SharedKeys.v27885, maskMove403), (EN.Certificate.SharedKeys.v31804,
       maskMove1149)]⟩,
     ⟨(blockIndex 65), (blockIndex 210), mark65, mark210, template313, [
       (EN.Certificate.SharedKeys.v27884, maskMove403), (EN.Certificate.SharedKeys.v31795,
       maskMove1149)]⟩,
     ⟨(blockIndex 65), (blockIndex 211), mark65, mark211, template313, [
       (EN.Certificate.SharedKeys.v27879, maskMove403), (EN.Certificate.SharedKeys.v31819,
       maskMove1149)]⟩,
     ⟨(blockIndex 65), (blockIndex 212), mark65, mark212, template313, [
       (EN.Certificate.SharedKeys.v27882, maskMove403), (EN.Certificate.SharedKeys.v31821,
       maskMove1149)]⟩,
     ⟨(blockIndex 65), (blockIndex 213), mark65, mark213, template313, [
       (EN.Certificate.SharedKeys.v27880, maskMove403), (EN.Certificate.SharedKeys.v31812,
       maskMove1149)]⟩,
     ⟨(blockIndex 65), (blockIndex 214), mark65, mark214, template313, [
       (EN.Certificate.SharedKeys.v27886, maskMove403), (EN.Certificate.SharedKeys.v31822,
       maskMove1149)]⟩,
     ⟨(blockIndex 65), (blockIndex 215), mark65, mark215, template313, [
       (EN.Certificate.SharedKeys.v27888, maskMove403), (EN.Certificate.SharedKeys.v31824,
       maskMove1149)]⟩,
     ⟨(blockIndex 65), (blockIndex 216), mark65, mark216, template314, [
       (EN.Certificate.SharedKeys.v29040, maskMove406), (EN.Certificate.SharedKeys.v31853,
       maskMove1152)]⟩,
     ⟨(blockIndex 65), (blockIndex 217), mark65, mark217, template314, [
       (EN.Certificate.SharedKeys.v29050, maskMove406), (EN.Certificate.SharedKeys.v31863,
       maskMove1152)]⟩,
     ⟨(blockIndex 65), (blockIndex 218), mark65, mark218, template314, [
       (EN.Certificate.SharedKeys.v29053, maskMove406), (EN.Certificate.SharedKeys.v31873,
       maskMove1153)]⟩,
     ⟨(blockIndex 65), (blockIndex 219), mark65, mark219, template314, [
       (EN.Certificate.SharedKeys.v29052, maskMove406), (EN.Certificate.SharedKeys.v31870,
       maskMove1152)]⟩,
     ⟨(blockIndex 65), (blockIndex 220), mark65, mark220, template314, [
       (EN.Certificate.SharedKeys.v29051, maskMove405), (EN.Certificate.SharedKeys.v31856,
       maskMove1153)]⟩,
     ⟨(blockIndex 65), (blockIndex 221), mark65, mark221, template314, [
       (EN.Certificate.SharedKeys.v29046, maskMove406), (EN.Certificate.SharedKeys.v31882,
       maskMove1152)]⟩,
     ⟨(blockIndex 65), (blockIndex 222), mark65, mark222, template314, [
       (EN.Certificate.SharedKeys.v29049, maskMove406), (EN.Certificate.SharedKeys.v31884,
       maskMove1152)]⟩,
     ⟨(blockIndex 65), (blockIndex 223), mark65, mark223, template314, [
       (EN.Certificate.SharedKeys.v29047, maskMove406), (EN.Certificate.SharedKeys.v31878,
       maskMove1152)]⟩,
     ⟨(blockIndex 65), (blockIndex 224), mark65, mark224, template314, [
       (EN.Certificate.SharedKeys.v29054, maskMove406), (EN.Certificate.SharedKeys.v31885,
       maskMove1152)]⟩,
     ⟨(blockIndex 65), (blockIndex 225), mark65, mark225, template314, [
       (EN.Certificate.SharedKeys.v29056, maskMove406), (EN.Certificate.SharedKeys.v31887,
       maskMove1152)]⟩,
     ⟨(blockIndex 65), (blockIndex 226), mark65, mark226, template315, [
       (EN.Certificate.SharedKeys.v32216, maskMove507), (EN.Certificate.SharedKeys.v33382,
       maskMove1252)]⟩,
     ⟨(blockIndex 65), (blockIndex 227), mark65, mark227, template315, [
       (EN.Certificate.SharedKeys.v32225, maskMove507), (EN.Certificate.SharedKeys.v33392,
       maskMove1252)]⟩,
     ⟨(blockIndex 65), (blockIndex 228), mark65, mark228, template315, [
       (EN.Certificate.SharedKeys.v32233, maskMove507), (EN.Certificate.SharedKeys.v33401,
       maskMove1252)]⟩,
     ⟨(blockIndex 65), (blockIndex 229), mark65, mark229, template315, [
       (EN.Certificate.SharedKeys.v32240, maskMove507), (EN.Certificate.SharedKeys.v33409,
       maskMove1252)]⟩,
     ⟨(blockIndex 65), (blockIndex 230), mark65, mark230, template315, [
       (EN.Certificate.SharedKeys.v32255, maskMove507), (EN.Certificate.SharedKeys.v33434,
       maskMove1252)]⟩,
     ⟨(blockIndex 65), (blockIndex 231), mark65, mark231, template315, [
       (EN.Certificate.SharedKeys.v32257, maskMove507), (EN.Certificate.SharedKeys.v33435,
       maskMove1252)]⟩,
     ⟨(blockIndex 65), (blockIndex 232), mark65, mark232, template315, [
       (EN.Certificate.SharedKeys.v32246, maskMove507), (EN.Certificate.SharedKeys.v33422,
       maskMove1252)]⟩,
     ⟨(blockIndex 65), (blockIndex 233), mark65, mark233, template315, [
       (EN.Certificate.SharedKeys.v32251, maskMove507), (EN.Certificate.SharedKeys.v33427,
       maskMove1252)]⟩,
     ⟨(blockIndex 65), (blockIndex 234), mark65, mark234, template316, [
       (EN.Certificate.SharedKeys.v32282, maskMove510), (EN.Certificate.SharedKeys.v33460,
       maskMove1254)]⟩,
     ⟨(blockIndex 65), (blockIndex 235), mark65, mark235, template316, [
       (EN.Certificate.SharedKeys.v32291, maskMove510), (EN.Certificate.SharedKeys.v33470,
       maskMove1254)]⟩,
     ⟨(blockIndex 65), (blockIndex 236), mark65, mark236, template316, [
       (EN.Certificate.SharedKeys.v32299, maskMove510), (EN.Certificate.SharedKeys.v33479,
       maskMove1254)]⟩,
     ⟨(blockIndex 65), (blockIndex 237), mark65, mark237, template316, [
       (EN.Certificate.SharedKeys.v32306, maskMove510), (EN.Certificate.SharedKeys.v33487,
       maskMove1254)]⟩,
     ⟨(blockIndex 65), (blockIndex 238), mark65, mark238, template316, [
       (EN.Certificate.SharedKeys.v32272, maskMove510), (EN.Certificate.SharedKeys.v33449,
       maskMove1254)]⟩,
     ⟨(blockIndex 65), (blockIndex 239), mark65, mark239, template316, [
       (EN.Certificate.SharedKeys.v32321, maskMove510), (EN.Certificate.SharedKeys.v33512,
       maskMove1254)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12160
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12192


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 240), mark65, mark240, template316, [
      (EN.Certificate.SharedKeys.v32323, maskMove510), (EN.Certificate.SharedKeys.v33513,
      maskMove1254)]⟩,
     ⟨(blockIndex 65), (blockIndex 241), mark65, mark241, template316, [
       (EN.Certificate.SharedKeys.v32312, maskMove510), (EN.Certificate.SharedKeys.v33500,
       maskMove1254)]⟩,
     ⟨(blockIndex 65), (blockIndex 242), mark65, mark242, template316, [
       (EN.Certificate.SharedKeys.v32317, maskMove510), (EN.Certificate.SharedKeys.v33505,
       maskMove1254)]⟩,
     ⟨(blockIndex 65), (blockIndex 243), mark65, mark243, template317, [
       (EN.Certificate.SharedKeys.v32715, maskMove517), (EN.Certificate.SharedKeys.v33941,
       maskMove1260)]⟩,
     ⟨(blockIndex 65), (blockIndex 244), mark65, mark244, template317, [
       (EN.Certificate.SharedKeys.v32725, maskMove517), (EN.Certificate.SharedKeys.v33951,
       maskMove1260)]⟩,
     ⟨(blockIndex 65), (blockIndex 245), mark65, mark245, template317, [
       (EN.Certificate.SharedKeys.v32734, maskMove517), (EN.Certificate.SharedKeys.v33959,
       maskMove1260)]⟩,
     ⟨(blockIndex 65), (blockIndex 246), mark65, mark246, template317, [
       (EN.Certificate.SharedKeys.v32742, maskMove517), (EN.Certificate.SharedKeys.v33965,
       maskMove1260)]⟩,
     ⟨(blockIndex 65), (blockIndex 247), mark65, mark247, template317, [
       (EN.Certificate.SharedKeys.v32764, maskMove517), (EN.Certificate.SharedKeys.v33968,
       maskMove1261)]⟩,
     ⟨(blockIndex 65), (blockIndex 248), mark65, mark248, template317, [
       (EN.Certificate.SharedKeys.v32766, maskMove517), (EN.Certificate.SharedKeys.v33970,
       maskMove1261)]⟩,
     ⟨(blockIndex 65), (blockIndex 249), mark65, mark249, template317, [
       (EN.Certificate.SharedKeys.v32749, maskMove517), (EN.Certificate.SharedKeys.v33940,
       maskMove1261)]⟩,
     ⟨(blockIndex 65), (blockIndex 250), mark65, mark250, template317, [
       (EN.Certificate.SharedKeys.v32755, maskMove517), (EN.Certificate.SharedKeys.v33958,
       maskMove1261)]⟩,
     ⟨(blockIndex 65), (blockIndex 251), mark65, mark251, template317, [
       (EN.Certificate.SharedKeys.v32760, maskMove517), (EN.Certificate.SharedKeys.v33964,
       maskMove1261)]⟩,
     ⟨(blockIndex 65), (blockIndex 252), mark65, mark252, template318, [
       (EN.Certificate.SharedKeys.v32793, maskMove520), (EN.Certificate.SharedKeys.v33992,
       maskMove1263)]⟩,
     ⟨(blockIndex 65), (blockIndex 253), mark65, mark253, template318, [
       (EN.Certificate.SharedKeys.v32803, maskMove520), (EN.Certificate.SharedKeys.v34002,
       maskMove1263)]⟩,
     ⟨(blockIndex 65), (blockIndex 254), mark65, mark254, template318, [
       (EN.Certificate.SharedKeys.v32812, maskMove520), (EN.Certificate.SharedKeys.v34010,
       maskMove1263)]⟩,
     ⟨(blockIndex 65), (blockIndex 255), mark65, mark255, template318, [
       (EN.Certificate.SharedKeys.v32820, maskMove520), (EN.Certificate.SharedKeys.v34016,
       maskMove1263)]⟩,
     ⟨(blockIndex 65), (blockIndex 256), mark65, mark256, template318, [
       (EN.Certificate.SharedKeys.v32782, maskMove520), (EN.Certificate.SharedKeys.v33980,
       maskMove1264)]⟩,
     ⟨(blockIndex 65), (blockIndex 257), mark65, mark257, template318, [
       (EN.Certificate.SharedKeys.v32842, maskMove520), (EN.Certificate.SharedKeys.v34019,
       maskMove1264)]⟩,
     ⟨(blockIndex 65), (blockIndex 258), mark65, mark258, template318, [
       (EN.Certificate.SharedKeys.v32844, maskMove520), (EN.Certificate.SharedKeys.v34021,
       maskMove1264)]⟩,
     ⟨(blockIndex 65), (blockIndex 259), mark65, mark259, template318, [
       (EN.Certificate.SharedKeys.v32827, maskMove520), (EN.Certificate.SharedKeys.v33991,
       maskMove1264)]⟩,
     ⟨(blockIndex 65), (blockIndex 260), mark65, mark260, template318, [
       (EN.Certificate.SharedKeys.v32833, maskMove520), (EN.Certificate.SharedKeys.v34009,
       maskMove1264)]⟩,
     ⟨(blockIndex 65), (blockIndex 261), mark65, mark261, template318, [
       (EN.Certificate.SharedKeys.v32838, maskMove520), (EN.Certificate.SharedKeys.v34015,
       maskMove1264)]⟩,
     ⟨(blockIndex 65), (blockIndex 262), mark65, mark262, template319, [
       (EN.Certificate.SharedKeys.v33168, maskMove556), (EN.Certificate.SharedKeys.v34072,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 263), mark65, mark263, template319, [
       (EN.Certificate.SharedKeys.v33178, maskMove556), (EN.Certificate.SharedKeys.v34079,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 264), mark65, mark264, template319, [
       (EN.Certificate.SharedKeys.v33187, maskMove556), (EN.Certificate.SharedKeys.v34085,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 265), mark65, mark265, template319, [
       (EN.Certificate.SharedKeys.v33195, maskMove556), (EN.Certificate.SharedKeys.v34090,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 266), mark65, mark266, template319, [
       (EN.Certificate.SharedKeys.v33217, maskMove556), (EN.Certificate.SharedKeys.v34094,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 267), mark65, mark267, template319, [
       (EN.Certificate.SharedKeys.v33219, maskMove556), (EN.Certificate.SharedKeys.v34096,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 268), mark65, mark268, template319, [
       (EN.Certificate.SharedKeys.v33202, maskMove556), (EN.Certificate.SharedKeys.v34034,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 269), mark65, mark269, template319, [
       (EN.Certificate.SharedKeys.v33208, maskMove556), (EN.Certificate.SharedKeys.v34055,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 270), mark65, mark270, template319, [
       (EN.Certificate.SharedKeys.v33213, maskMove556), (EN.Certificate.SharedKeys.v34064,
       maskMove1324)]⟩,
     ⟨(blockIndex 65), (blockIndex 271), mark65, mark271, template320, [
       (EN.Certificate.SharedKeys.v33246, maskMove558), (EN.Certificate.SharedKeys.v34163,
       maskMove1327)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12192
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12224


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 272), mark65, mark272, template320, [
      (EN.Certificate.SharedKeys.v33256, maskMove558), (EN.Certificate.SharedKeys.v34170,
      maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 273), mark65, mark273, template320, [
       (EN.Certificate.SharedKeys.v33265, maskMove558), (EN.Certificate.SharedKeys.v34176,
       maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 274), mark65, mark274, template320, [
       (EN.Certificate.SharedKeys.v33273, maskMove558), (EN.Certificate.SharedKeys.v34181,
       maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 275), mark65, mark275, template320, [
       (EN.Certificate.SharedKeys.v33235, maskMove558), (EN.Certificate.SharedKeys.v34113,
       maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 276), mark65, mark276, template320, [
       (EN.Certificate.SharedKeys.v33295, maskMove558), (EN.Certificate.SharedKeys.v34185,
       maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 277), mark65, mark277, template320, [
       (EN.Certificate.SharedKeys.v33297, maskMove558), (EN.Certificate.SharedKeys.v34187,
       maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 278), mark65, mark278, template320, [
       (EN.Certificate.SharedKeys.v33280, maskMove558), (EN.Certificate.SharedKeys.v34125,
       maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 279), mark65, mark279, template320, [
       (EN.Certificate.SharedKeys.v33286, maskMove558), (EN.Certificate.SharedKeys.v34146,
       maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 280), mark65, mark280, template320, [
       (EN.Certificate.SharedKeys.v33291, maskMove558), (EN.Certificate.SharedKeys.v34155,
       maskMove1327)]⟩,
     ⟨(blockIndex 65), (blockIndex 281), mark65, mark281, template321, [
       (EN.Certificate.SharedKeys.v33839, maskMove566), (EN.Certificate.SharedKeys.v34254,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 282), mark65, mark282, template321, [
       (EN.Certificate.SharedKeys.v33849, maskMove566), (EN.Certificate.SharedKeys.v34261,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 283), mark65, mark283, template321, [
       (EN.Certificate.SharedKeys.v33857, maskMove566), (EN.Certificate.SharedKeys.v34267,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 284), mark65, mark284, template321, [
       (EN.Certificate.SharedKeys.v33863, maskMove566), (EN.Certificate.SharedKeys.v34272,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 285), mark65, mark285, template321, [
       (EN.Certificate.SharedKeys.v33867, maskMove566), (EN.Certificate.SharedKeys.v34276,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 286), mark65, mark286, template321, [
       (EN.Certificate.SharedKeys.v33869, maskMove566), (EN.Certificate.SharedKeys.v34278,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 287), mark65, mark287, template321, [
       (EN.Certificate.SharedKeys.v33839, maskMove567), (EN.Certificate.SharedKeys.v34204,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 288), mark65, mark288, template321, [
       (EN.Certificate.SharedKeys.v33849, maskMove567), (EN.Certificate.SharedKeys.v34216,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 289), mark65, mark289, template321, [
       (EN.Certificate.SharedKeys.v33857, maskMove567), (EN.Certificate.SharedKeys.v34237,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 290), mark65, mark290, template321, [
       (EN.Certificate.SharedKeys.v33863, maskMove567), (EN.Certificate.SharedKeys.v34246,
       maskMove1340)]⟩,
     ⟨(blockIndex 65), (blockIndex 291), mark65, mark291, template322, [
       (EN.Certificate.SharedKeys.v33894, maskMove569), (EN.Certificate.SharedKeys.v34359,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 292), mark65, mark292, template322, [
       (EN.Certificate.SharedKeys.v33904, maskMove569), (EN.Certificate.SharedKeys.v34366,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 293), mark65, mark293, template322, [
       (EN.Certificate.SharedKeys.v33912, maskMove569), (EN.Certificate.SharedKeys.v34372,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 294), mark65, mark294, template322, [
       (EN.Certificate.SharedKeys.v33918, maskMove569), (EN.Certificate.SharedKeys.v34377,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 295), mark65, mark295, template322, [
       (EN.Certificate.SharedKeys.v33882, maskMove569), (EN.Certificate.SharedKeys.v34296,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 296), mark65, mark296, template322, [
       (EN.Certificate.SharedKeys.v33922, maskMove569), (EN.Certificate.SharedKeys.v34381,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 297), mark65, mark297, template322, [
       (EN.Certificate.SharedKeys.v33924, maskMove569), (EN.Certificate.SharedKeys.v34383,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 298), mark65, mark298, template322, [
       (EN.Certificate.SharedKeys.v33894, maskMove570), (EN.Certificate.SharedKeys.v34309,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 299), mark65, mark299, template322, [
       (EN.Certificate.SharedKeys.v33904, maskMove570), (EN.Certificate.SharedKeys.v34321,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 300), mark65, mark300, template322, [
       (EN.Certificate.SharedKeys.v33912, maskMove570), (EN.Certificate.SharedKeys.v34342,
       maskMove1345)]⟩,
     ⟨(blockIndex 65), (blockIndex 301), mark65, mark301, template322, [
       (EN.Certificate.SharedKeys.v33918, maskMove570), (EN.Certificate.SharedKeys.v34351,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 66), mark66, mark66, template298, [
       (EN.Certificate.SharedKeys.v19501, maskMove151), (EN.Certificate.SharedKeys.v23321,
       maskMove894)]⟩,
     ⟨(blockIndex 66), (blockIndex 67), mark66, mark67, template298, [
       (EN.Certificate.SharedKeys.v19498, maskMove152), (EN.Certificate.SharedKeys.v23317,
       maskMove895)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12224
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12256


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 68), mark66, mark68, template298, [
      (EN.Certificate.SharedKeys.v19502, maskMove152), (EN.Certificate.SharedKeys.v23322,
      maskMove895)]⟩,
     ⟨(blockIndex 66), (blockIndex 69), mark66, mark69, template299, [
       (EN.Certificate.SharedKeys.v19668, maskMove153), (EN.Certificate.SharedKeys.v23376,
       maskMove896)]⟩,
     ⟨(blockIndex 66), (blockIndex 70), mark66, mark70, template299, [
       (EN.Certificate.SharedKeys.v19678, maskMove153), (EN.Certificate.SharedKeys.v23386,
       maskMove896)]⟩,
     ⟨(blockIndex 66), (blockIndex 71), mark66, mark71, template299, [
       (EN.Certificate.SharedKeys.v19695, maskMove153), (EN.Certificate.SharedKeys.v23394,
       maskMove896)]⟩,
     ⟨(blockIndex 66), (blockIndex 72), mark66, mark72, template299, [
       (EN.Certificate.SharedKeys.v19702, maskMove153), (EN.Certificate.SharedKeys.v23400,
       maskMove896)]⟩,
     ⟨(blockIndex 66), (blockIndex 73), mark66, mark73, template299, [
       (EN.Certificate.SharedKeys.v19687, maskMove153), (EN.Certificate.SharedKeys.v23386,
       maskMove897)]⟩,
     ⟨(blockIndex 66), (blockIndex 74), mark66, mark74, template299, [
       (EN.Certificate.SharedKeys.v19708, maskMove153), (EN.Certificate.SharedKeys.v23406,
       maskMove896)]⟩,
     ⟨(blockIndex 66), (blockIndex 75), mark66, mark75, template299, [
       (EN.Certificate.SharedKeys.v19720, maskMove153), (EN.Certificate.SharedKeys.v23414,
       maskMove896)]⟩,
     ⟨(blockIndex 66), (blockIndex 76), mark66, mark76, template299, [
       (EN.Certificate.SharedKeys.v19713, maskMove153), (EN.Certificate.SharedKeys.v23406,
       maskMove897)]⟩,
     ⟨(blockIndex 66), (blockIndex 77), mark66, mark77, template299, [
       (EN.Certificate.SharedKeys.v19721, maskMove153), (EN.Certificate.SharedKeys.v23415,
       maskMove896)]⟩,
     ⟨(blockIndex 66), (blockIndex 103), mark66, mark103, template300, [
       (EN.Certificate.SharedKeys.v24257, maskMove186), (EN.Certificate.SharedKeys.v27044,
       maskMove937)]⟩,
     ⟨(blockIndex 66), (blockIndex 105), mark66, mark105, template300, [
       (EN.Certificate.SharedKeys.v24259, maskMove187), (EN.Certificate.SharedKeys.v27039,
       maskMove936)]⟩,
     ⟨(blockIndex 66), (blockIndex 106), mark66, mark106, template300, [
       (EN.Certificate.SharedKeys.v24260, maskMove187), (EN.Certificate.SharedKeys.v27047,
       maskMove937)]⟩,
     ⟨(blockIndex 66), (blockIndex 107), mark66, mark107, template301, [
       (EN.Certificate.SharedKeys.v24369, maskMove188), (EN.Certificate.SharedKeys.v27126,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 108), mark66, mark108, template301, [
       (EN.Certificate.SharedKeys.v24377, maskMove188), (EN.Certificate.SharedKeys.v27147,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 109), mark66, mark109, template301, [
       (EN.Certificate.SharedKeys.v24385, maskMove188), (EN.Certificate.SharedKeys.v27156,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 110), mark66, mark110, template301, [
       (EN.Certificate.SharedKeys.v24392, maskMove188), (EN.Certificate.SharedKeys.v27164,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 111), mark66, mark111, template301, [
       (EN.Certificate.SharedKeys.v24386, maskMove189), (EN.Certificate.SharedKeys.v27137,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 112), mark66, mark112, template301, [
       (EN.Certificate.SharedKeys.v24397, maskMove188), (EN.Certificate.SharedKeys.v27182,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 113), mark66, mark113, template301, [
       (EN.Certificate.SharedKeys.v24401, maskMove188), (EN.Certificate.SharedKeys.v27186,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 114), mark66, mark114, template301, [
       (EN.Certificate.SharedKeys.v24402, maskMove188), (EN.Certificate.SharedKeys.v27171,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 115), mark66, mark115, template301, [
       (EN.Certificate.SharedKeys.v24405, maskMove188), (EN.Certificate.SharedKeys.v27188,
       maskMove938)]⟩,
     ⟨(blockIndex 66), (blockIndex 116), mark66, mark116, template302, [
       (EN.Certificate.SharedKeys.v25799, maskMove240), (EN.Certificate.SharedKeys.v30525,
       maskMove985)]⟩,
     ⟨(blockIndex 66), (blockIndex 117), mark66, mark117, template302, [
       (EN.Certificate.SharedKeys.v25790, maskMove240), (EN.Certificate.SharedKeys.v30535,
       maskMove985)]⟩,
     ⟨(blockIndex 66), (blockIndex 118), mark66, mark118, template302, [
       (EN.Certificate.SharedKeys.v25807, maskMove240), (EN.Certificate.SharedKeys.v30544,
       maskMove985)]⟩,
     ⟨(blockIndex 66), (blockIndex 119), mark66, mark119, template302, [
       (EN.Certificate.SharedKeys.v25814, maskMove240), (EN.Certificate.SharedKeys.v30552,
       maskMove985)]⟩,
     ⟨(blockIndex 66), (blockIndex 120), mark66, mark120, template302, [
       (EN.Certificate.SharedKeys.v25820, maskMove240), (EN.Certificate.SharedKeys.v30559,
       maskMove985)]⟩,
     ⟨(blockIndex 66), (blockIndex 121), mark66, mark121, template302, [
       (EN.Certificate.SharedKeys.v25832, maskMove240), (EN.Certificate.SharedKeys.v30570,
       maskMove985)]⟩,
     ⟨(blockIndex 66), (blockIndex 122), mark66, mark122, template302, [
       (EN.Certificate.SharedKeys.v25825, maskMove240), (EN.Certificate.SharedKeys.v30571,
       maskMove985)]⟩,
     ⟨(blockIndex 66), (blockIndex 123), mark66, mark123, template302, [
       (EN.Certificate.SharedKeys.v25834, maskMove240), (EN.Certificate.SharedKeys.v30573,
       maskMove985)]⟩,
     ⟨(blockIndex 66), (blockIndex 124), mark66, mark124, template303, [
       (EN.Certificate.SharedKeys.v25926, maskMove242), (EN.Certificate.SharedKeys.v30592,
       maskMove988)]⟩,
     ⟨(blockIndex 66), (blockIndex 125), mark66, mark125, template303, [
       (EN.Certificate.SharedKeys.v25928, maskMove243), (EN.Certificate.SharedKeys.v30602,
       maskMove988)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12256
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12288


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 126), mark66, mark126, template303, [
      (EN.Certificate.SharedKeys.v25937, maskMove243), (EN.Certificate.SharedKeys.v30608,
      maskMove988)]⟩,
     ⟨(blockIndex 66), (blockIndex 127), mark66, mark127, template303, [
       (EN.Certificate.SharedKeys.v25942, maskMove242), (EN.Certificate.SharedKeys.v30613,
       maskMove988)]⟩,
     ⟨(blockIndex 66), (blockIndex 128), mark66, mark128, template303, [
       (EN.Certificate.SharedKeys.v25935, maskMove242), (EN.Certificate.SharedKeys.v30595,
       maskMove989)]⟩,
     ⟨(blockIndex 66), (blockIndex 129), mark66, mark129, template303, [
       (EN.Certificate.SharedKeys.v25946, maskMove242), (EN.Certificate.SharedKeys.v30617,
       maskMove988)]⟩,
     ⟨(blockIndex 66), (blockIndex 130), mark66, mark130, template303, [
       (EN.Certificate.SharedKeys.v25949, maskMove242), (EN.Certificate.SharedKeys.v30627,
       maskMove988)]⟩,
     ⟨(blockIndex 66), (blockIndex 131), mark66, mark131, template303, [
       (EN.Certificate.SharedKeys.v25951, maskMove242), (EN.Certificate.SharedKeys.v30620,
       maskMove989)]⟩,
     ⟨(blockIndex 66), (blockIndex 132), mark66, mark132, template303, [
       (EN.Certificate.SharedKeys.v25953, maskMove242), (EN.Certificate.SharedKeys.v30628,
       maskMove988)]⟩,
     ⟨(blockIndex 66), (blockIndex 133), mark66, mark133, template304, [
       (EN.Certificate.SharedKeys.v26658, maskMove253), (EN.Certificate.SharedKeys.v31024,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 134), mark66, mark134, template304, [
       (EN.Certificate.SharedKeys.v26668, maskMove253), (EN.Certificate.SharedKeys.v31035,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 135), mark66, mark135, template304, [
       (EN.Certificate.SharedKeys.v26677, maskMove253), (EN.Certificate.SharedKeys.v31045,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 136), mark66, mark136, template304, [
       (EN.Certificate.SharedKeys.v26685, maskMove253), (EN.Certificate.SharedKeys.v31054,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 137), mark66, mark137, template304, [
       (EN.Certificate.SharedKeys.v26692, maskMove253), (EN.Certificate.SharedKeys.v31069,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 138), mark66, mark138, template304, [
       (EN.Certificate.SharedKeys.v26703, maskMove253), (EN.Certificate.SharedKeys.v31080,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 139), mark66, mark139, template304, [
       (EN.Certificate.SharedKeys.v26698, maskMove253), (EN.Certificate.SharedKeys.v31062,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 140), mark66, mark140, template304, [
       (EN.Certificate.SharedKeys.v26705, maskMove253), (EN.Certificate.SharedKeys.v31081,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 141), mark66, mark141, template304, [
       (EN.Certificate.SharedKeys.v26707, maskMove253), (EN.Certificate.SharedKeys.v31083,
       maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 142), mark66, mark142, template305, [
       (EN.Certificate.SharedKeys.v26912, maskMove255), (EN.Certificate.SharedKeys.v31103,
       maskMove1003)]⟩,
     ⟨(blockIndex 66), (blockIndex 143), mark66, mark143, template305, [
       (EN.Certificate.SharedKeys.v26923, maskMove255), (EN.Certificate.SharedKeys.v31114,
       maskMove1003)]⟩,
     ⟨(blockIndex 66), (blockIndex 144), mark66, mark144, template305, [
       (EN.Certificate.SharedKeys.v26942, maskMove255), (EN.Certificate.SharedKeys.v31121,
       maskMove1003)]⟩,
     ⟨(blockIndex 66), (blockIndex 145), mark66, mark145, template305, [
       (EN.Certificate.SharedKeys.v26950, maskMove255), (EN.Certificate.SharedKeys.v31127,
       maskMove1003)]⟩,
     ⟨(blockIndex 66), (blockIndex 146), mark66, mark146, template305, [
       (EN.Certificate.SharedKeys.v26933, maskMove255), (EN.Certificate.SharedKeys.v31106,
       maskMove1004)]⟩,
     ⟨(blockIndex 66), (blockIndex 147), mark66, mark147, template305, [
       (EN.Certificate.SharedKeys.v26957, maskMove255), (EN.Certificate.SharedKeys.v31136,
       maskMove1003)]⟩,
     ⟨(blockIndex 66), (blockIndex 148), mark66, mark148, template305, [
       (EN.Certificate.SharedKeys.v26968, maskMove255), (EN.Certificate.SharedKeys.v31146,
       maskMove1003)]⟩,
     ⟨(blockIndex 66), (blockIndex 149), mark66, mark149, template305, [
       (EN.Certificate.SharedKeys.v26963, maskMove255), (EN.Certificate.SharedKeys.v31132,
       maskMove1003)]⟩,
     ⟨(blockIndex 66), (blockIndex 150), mark66, mark150, template305, [
       (EN.Certificate.SharedKeys.v26970, maskMove255), (EN.Certificate.SharedKeys.v31139,
       maskMove1004)]⟩,
     ⟨(blockIndex 66), (blockIndex 151), mark66, mark151, template305, [
       (EN.Certificate.SharedKeys.v26972, maskMove255), (EN.Certificate.SharedKeys.v31147,
       maskMove1003)]⟩,
     ⟨(blockIndex 66), (blockIndex 152), mark66, mark152, template306, [
       (EN.Certificate.SharedKeys.v06446, maskMove19)]⟩,
     ⟨(blockIndex 66), (blockIndex 153), mark66, mark153, template307, [
       (EN.Certificate.SharedKeys.v24714, maskMove339), (EN.Certificate.SharedKeys.v28484,
       maskMove1085)]⟩,
     ⟨(blockIndex 66), (blockIndex 154), mark66, mark154, template306, [
       (EN.Certificate.SharedKeys.v06495, maskMove19)]⟩,
     ⟨(blockIndex 66), (blockIndex 155), mark66, mark155, template307, [
       (EN.Certificate.SharedKeys.v24737, maskMove339), (EN.Certificate.SharedKeys.v28493,
       maskMove1085)]⟩,
     ⟨(blockIndex 66), (blockIndex 156), mark66, mark156, template306, [
       (EN.Certificate.SharedKeys.v06537, maskMove19)]⟩,
     ⟨(blockIndex 66), (blockIndex 157), mark66, mark157, template307, [
       (EN.Certificate.SharedKeys.v24738, maskMove339), (EN.Certificate.SharedKeys.v28508,
       maskMove1085)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12288
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12320


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 158), mark66, mark158, template306, [
      (EN.Certificate.SharedKeys.v06572, maskMove19)]⟩,
     ⟨(blockIndex 66), (blockIndex 159), mark66, mark159, template307, [
       (EN.Certificate.SharedKeys.v24736, maskMove339), (EN.Certificate.SharedKeys.v28501,
       maskMove1085)]⟩,
     ⟨(blockIndex 66), (blockIndex 160), mark66, mark160, template306, [
       (EN.Certificate.SharedKeys.v06600, maskMove19)]⟩,
     ⟨(blockIndex 66), (blockIndex 161), mark66, mark161, template307, [
       (EN.Certificate.SharedKeys.v24722, maskMove339), (EN.Certificate.SharedKeys.v28519,
       maskMove1085)]⟩,
     ⟨(blockIndex 66), (blockIndex 162), mark66, mark162, template306, [
       (EN.Certificate.SharedKeys.v06635, maskMove19)]⟩,
     ⟨(blockIndex 66), (blockIndex 163), mark66, mark163, template307, [
       (EN.Certificate.SharedKeys.v24735, maskMove339), (EN.Certificate.SharedKeys.v28523,
       maskMove1085)]⟩,
     ⟨(blockIndex 66), (blockIndex 164), mark66, mark164, template307, [
       (EN.Certificate.SharedKeys.v24739, maskMove339), (EN.Certificate.SharedKeys.v28525,
       maskMove1085)]⟩,
     ⟨(blockIndex 66), (blockIndex 165), mark66, mark165, template308, [
       (EN.Certificate.SharedKeys.v25198, maskMove342), (EN.Certificate.SharedKeys.v28595,
       maskMove1087)]⟩,
     ⟨(blockIndex 66), (blockIndex 166), mark66, mark166, template308, [
       (EN.Certificate.SharedKeys.v25214, maskMove342), (EN.Certificate.SharedKeys.v28614,
       maskMove1087)]⟩,
     ⟨(blockIndex 66), (blockIndex 167), mark66, mark167, template308, [
       (EN.Certificate.SharedKeys.v25220, maskMove342), (EN.Certificate.SharedKeys.v28629,
       maskMove1087)]⟩,
     ⟨(blockIndex 66), (blockIndex 168), mark66, mark168, template308, [
       (EN.Certificate.SharedKeys.v25207, maskMove342), (EN.Certificate.SharedKeys.v28622,
       maskMove1087)]⟩,
     ⟨(blockIndex 66), (blockIndex 169), mark66, mark169, template308, [
       (EN.Certificate.SharedKeys.v25207, maskMove343), (EN.Certificate.SharedKeys.v28605,
       maskMove1087)]⟩,
     ⟨(blockIndex 66), (blockIndex 170), mark66, mark170, template308, [
       (EN.Certificate.SharedKeys.v25225, maskMove342), (EN.Certificate.SharedKeys.v28640,
       maskMove1087)]⟩,
     ⟨(blockIndex 66), (blockIndex 171), mark66, mark171, template308, [
       (EN.Certificate.SharedKeys.v25232, maskMove342), (EN.Certificate.SharedKeys.v28644,
       maskMove1087)]⟩,
     ⟨(blockIndex 66), (blockIndex 172), mark66, mark172, template308, [
       (EN.Certificate.SharedKeys.v25233, maskMove342), (EN.Certificate.SharedKeys.v28646,
       maskMove1087)]⟩,
     ⟨(blockIndex 66), (blockIndex 173), mark66, mark173, template309, [
       (EN.Certificate.SharedKeys.v24935, maskMove354), (EN.Certificate.SharedKeys.v29144,
       maskMove1094)]⟩,
     ⟨(blockIndex 66), (blockIndex 174), mark66, mark174, template309, [
       (EN.Certificate.SharedKeys.v24966, maskMove354), (EN.Certificate.SharedKeys.v29154,
       maskMove1094)]⟩,
     ⟨(blockIndex 66), (blockIndex 175), mark66, mark175, template309, [
       (EN.Certificate.SharedKeys.v24968, maskMove354), (EN.Certificate.SharedKeys.v29171,
       maskMove1094)]⟩,
     ⟨(blockIndex 66), (blockIndex 176), mark66, mark176, template309, [
       (EN.Certificate.SharedKeys.v24967, maskMove354), (EN.Certificate.SharedKeys.v29163,
       maskMove1094)]⟩,
     ⟨(blockIndex 66), (blockIndex 177), mark66, mark177, template309, [
       (EN.Certificate.SharedKeys.v24944, maskMove354), (EN.Certificate.SharedKeys.v29189,
       maskMove1094)]⟩,
     ⟨(blockIndex 66), (blockIndex 178), mark66, mark178, template309, [
       (EN.Certificate.SharedKeys.v24965, maskMove354), (EN.Certificate.SharedKeys.v29193,
       maskMove1094)]⟩,
     ⟨(blockIndex 66), (blockIndex 179), mark66, mark179, template309, [
       (EN.Certificate.SharedKeys.v24952, maskMove354), (EN.Certificate.SharedKeys.v29178,
       maskMove1094)]⟩,
     ⟨(blockIndex 66), (blockIndex 180), mark66, mark180, template309, [
       (EN.Certificate.SharedKeys.v24970, maskMove354), (EN.Certificate.SharedKeys.v29195,
       maskMove1094)]⟩,
     ⟨(blockIndex 66), (blockIndex 181), mark66, mark181, template310, [
       (EN.Certificate.SharedKeys.v25396, maskMove360), (EN.Certificate.SharedKeys.v29277,
       maskMove1096)]⟩,
     ⟨(blockIndex 66), (blockIndex 182), mark66, mark182, template310, [
       (EN.Certificate.SharedKeys.v25413, maskMove359), (EN.Certificate.SharedKeys.v29298,
       maskMove1096)]⟩,
     ⟨(blockIndex 66), (blockIndex 183), mark66, mark183, template310, [
       (EN.Certificate.SharedKeys.v25423, maskMove359), (EN.Certificate.SharedKeys.v29315,
       maskMove1096)]⟩,
     ⟨(blockIndex 66), (blockIndex 184), mark66, mark184, template310, [
       (EN.Certificate.SharedKeys.v25419, maskMove359), (EN.Certificate.SharedKeys.v29307,
       maskMove1096)]⟩,
     ⟨(blockIndex 66), (blockIndex 185), mark66, mark185, template310, [
       (EN.Certificate.SharedKeys.v25405, maskMove359), (EN.Certificate.SharedKeys.v29288,
       maskMove1096)]⟩,
     ⟨(blockIndex 66), (blockIndex 186), mark66, mark186, template310, [
       (EN.Certificate.SharedKeys.v25401, maskMove360), (EN.Certificate.SharedKeys.v29333,
       maskMove1096)]⟩,
     ⟨(blockIndex 66), (blockIndex 187), mark66, mark187, template310, [
       (EN.Certificate.SharedKeys.v25422, maskMove360), (EN.Certificate.SharedKeys.v29337,
       maskMove1096)]⟩,
     ⟨(blockIndex 66), (blockIndex 188), mark66, mark188, template310, [
       (EN.Certificate.SharedKeys.v25410, maskMove360), (EN.Certificate.SharedKeys.v29322,
       maskMove1096)]⟩,
     ⟨(blockIndex 66), (blockIndex 189), mark66, mark189, template310, [
       (EN.Certificate.SharedKeys.v25425, maskMove360), (EN.Certificate.SharedKeys.v29339,
       maskMove1096)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12320
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12352


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 190), mark66, mark190, template311, [
      (EN.Certificate.SharedKeys.v27729, maskMove387), (EN.Certificate.SharedKeys.v31413,
      maskMove1134)]⟩,
     ⟨(blockIndex 66), (blockIndex 191), mark66, mark191, template311, [
       (EN.Certificate.SharedKeys.v27738, maskMove388), (EN.Certificate.SharedKeys.v31423,
       maskMove1134)]⟩,
     ⟨(blockIndex 66), (blockIndex 192), mark66, mark192, template311, [
       (EN.Certificate.SharedKeys.v27742, maskMove388), (EN.Certificate.SharedKeys.v31440,
       maskMove1134)]⟩,
     ⟨(blockIndex 66), (blockIndex 193), mark66, mark193, template311, [
       (EN.Certificate.SharedKeys.v27741, maskMove388), (EN.Certificate.SharedKeys.v31432,
       maskMove1134)]⟩,
     ⟨(blockIndex 66), (blockIndex 194), mark66, mark194, template311, [
       (EN.Certificate.SharedKeys.v27728, maskMove388), (EN.Certificate.SharedKeys.v31447,
       maskMove1134)]⟩,
     ⟨(blockIndex 66), (blockIndex 195), mark66, mark195, template311, [
       (EN.Certificate.SharedKeys.v27736, maskMove388), (EN.Certificate.SharedKeys.v31458,
       maskMove1134)]⟩,
     ⟨(blockIndex 66), (blockIndex 196), mark66, mark196, template311, [
       (EN.Certificate.SharedKeys.v27739, maskMove388), (EN.Certificate.SharedKeys.v31459,
       maskMove1134)]⟩,
     ⟨(blockIndex 66), (blockIndex 197), mark66, mark197, template311, [
       (EN.Certificate.SharedKeys.v27743, maskMove388), (EN.Certificate.SharedKeys.v31461,
       maskMove1134)]⟩,
     ⟨(blockIndex 66), (blockIndex 198), mark66, mark198, template312, [
       (EN.Certificate.SharedKeys.v28374, maskMove390), (EN.Certificate.SharedKeys.v31480,
       maskMove1137)]⟩,
     ⟨(blockIndex 66), (blockIndex 199), mark66, mark199, template312, [
       (EN.Certificate.SharedKeys.v28393, maskMove390), (EN.Certificate.SharedKeys.v31489,
       maskMove1137)]⟩,
     ⟨(blockIndex 66), (blockIndex 200), mark66, mark200, template312, [
       (EN.Certificate.SharedKeys.v28408, maskMove390), (EN.Certificate.SharedKeys.v31498,
       maskMove1138)]⟩,
     ⟨(blockIndex 66), (blockIndex 201), mark66, mark201, template312, [
       (EN.Certificate.SharedKeys.v28401, maskMove390), (EN.Certificate.SharedKeys.v31495,
       maskMove1137)]⟩,
     ⟨(blockIndex 66), (blockIndex 202), mark66, mark202, template312, [
       (EN.Certificate.SharedKeys.v28384, maskMove390), (EN.Certificate.SharedKeys.v31483,
       maskMove1138)]⟩,
     ⟨(blockIndex 66), (blockIndex 203), mark66, mark203, template312, [
       (EN.Certificate.SharedKeys.v28414, maskMove390), (EN.Certificate.SharedKeys.v31502,
       maskMove1137)]⟩,
     ⟨(blockIndex 66), (blockIndex 204), mark66, mark204, template312, [
       (EN.Certificate.SharedKeys.v28423, maskMove390), (EN.Certificate.SharedKeys.v31512,
       maskMove1137)]⟩,
     ⟨(blockIndex 66), (blockIndex 205), mark66, mark205, template312, [
       (EN.Certificate.SharedKeys.v28424, maskMove390), (EN.Certificate.SharedKeys.v31505,
       maskMove1138)]⟩,
     ⟨(blockIndex 66), (blockIndex 206), mark66, mark206, template312, [
       (EN.Certificate.SharedKeys.v28425, maskMove390), (EN.Certificate.SharedKeys.v31513,
       maskMove1137)]⟩,
     ⟨(blockIndex 66), (blockIndex 207), mark66, mark207, template313, [
       (EN.Certificate.SharedKeys.v27872, maskMove403), (EN.Certificate.SharedKeys.v31776,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 208), mark66, mark208, template313, [
       (EN.Certificate.SharedKeys.v27907, maskMove403), (EN.Certificate.SharedKeys.v31787,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 209), mark66, mark209, template313, [
       (EN.Certificate.SharedKeys.v27909, maskMove403), (EN.Certificate.SharedKeys.v31806,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 210), mark66, mark210, template313, [
       (EN.Certificate.SharedKeys.v27908, maskMove403), (EN.Certificate.SharedKeys.v31797,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 211), mark66, mark211, template313, [
       (EN.Certificate.SharedKeys.v27882, maskMove403), (EN.Certificate.SharedKeys.v31821,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 212), mark66, mark212, template313, [
       (EN.Certificate.SharedKeys.v27906, maskMove403), (EN.Certificate.SharedKeys.v31832,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 213), mark66, mark213, template313, [
       (EN.Certificate.SharedKeys.v27891, maskMove403), (EN.Certificate.SharedKeys.v31814,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 214), mark66, mark214, template313, [
       (EN.Certificate.SharedKeys.v27910, maskMove403), (EN.Certificate.SharedKeys.v31833,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 215), mark66, mark215, template313, [
       (EN.Certificate.SharedKeys.v27912, maskMove403), (EN.Certificate.SharedKeys.v31835,
       maskMove1149)]⟩,
     ⟨(blockIndex 66), (blockIndex 216), mark66, mark216, template314, [
       (EN.Certificate.SharedKeys.v29043, maskMove406), (EN.Certificate.SharedKeys.v31855,
       maskMove1152)]⟩,
     ⟨(blockIndex 66), (blockIndex 217), mark66, mark217, template314, [
       (EN.Certificate.SharedKeys.v29062, maskMove405), (EN.Certificate.SharedKeys.v31865,
       maskMove1152)]⟩,
     ⟨(blockIndex 66), (blockIndex 218), mark66, mark218, template314, [
       (EN.Certificate.SharedKeys.v29074, maskMove405), (EN.Certificate.SharedKeys.v31875,
       maskMove1153)]⟩,
     ⟨(blockIndex 66), (blockIndex 219), mark66, mark219, template314, [
       (EN.Certificate.SharedKeys.v29069, maskMove405), (EN.Certificate.SharedKeys.v31872,
       maskMove1152)]⟩,
     ⟨(blockIndex 66), (blockIndex 220), mark66, mark220, template314, [
       (EN.Certificate.SharedKeys.v29053, maskMove405), (EN.Certificate.SharedKeys.v31858,
       maskMove1153)]⟩,
     ⟨(blockIndex 66), (blockIndex 221), mark66, mark221, template314, [
       (EN.Certificate.SharedKeys.v29049, maskMove406), (EN.Certificate.SharedKeys.v31884,
       maskMove1152)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12352
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12384


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 222), mark66, mark222, template314, [
      (EN.Certificate.SharedKeys.v29073, maskMove406), (EN.Certificate.SharedKeys.v31894,
      maskMove1152)]⟩,
     ⟨(blockIndex 66), (blockIndex 223), mark66, mark223, template314, [
       (EN.Certificate.SharedKeys.v29059, maskMove406), (EN.Certificate.SharedKeys.v31880,
       maskMove1152)]⟩,
     ⟨(blockIndex 66), (blockIndex 224), mark66, mark224, template314, [
       (EN.Certificate.SharedKeys.v29075, maskMove406), (EN.Certificate.SharedKeys.v31887,
       maskMove1153)]⟩,
     ⟨(blockIndex 66), (blockIndex 225), mark66, mark225, template314, [
       (EN.Certificate.SharedKeys.v29077, maskMove406), (EN.Certificate.SharedKeys.v31895,
       maskMove1152)]⟩,
     ⟨(blockIndex 66), (blockIndex 226), mark66, mark226, template315, [
       (EN.Certificate.SharedKeys.v32218, maskMove507), (EN.Certificate.SharedKeys.v33383,
       maskMove1252)]⟩,
     ⟨(blockIndex 66), (blockIndex 227), mark66, mark227, template315, [
       (EN.Certificate.SharedKeys.v32227, maskMove507), (EN.Certificate.SharedKeys.v33393,
       maskMove1252)]⟩,
     ⟨(blockIndex 66), (blockIndex 228), mark66, mark228, template315, [
       (EN.Certificate.SharedKeys.v32235, maskMove507), (EN.Certificate.SharedKeys.v33402,
       maskMove1252)]⟩,
     ⟨(blockIndex 66), (blockIndex 229), mark66, mark229, template315, [
       (EN.Certificate.SharedKeys.v32242, maskMove507), (EN.Certificate.SharedKeys.v33410,
       maskMove1252)]⟩,
     ⟨(blockIndex 66), (blockIndex 230), mark66, mark230, template315, [
       (EN.Certificate.SharedKeys.v32257, maskMove507), (EN.Certificate.SharedKeys.v33435,
       maskMove1252)]⟩,
     ⟨(blockIndex 66), (blockIndex 231), mark66, mark231, template315, [
       (EN.Certificate.SharedKeys.v32262, maskMove507), (EN.Certificate.SharedKeys.v33437,
       maskMove1252)]⟩,
     ⟨(blockIndex 66), (blockIndex 232), mark66, mark232, template315, [
       (EN.Certificate.SharedKeys.v32248, maskMove507), (EN.Certificate.SharedKeys.v33423,
       maskMove1252)]⟩,
     ⟨(blockIndex 66), (blockIndex 233), mark66, mark233, template315, [
       (EN.Certificate.SharedKeys.v32253, maskMove507), (EN.Certificate.SharedKeys.v33428,
       maskMove1252)]⟩,
     ⟨(blockIndex 66), (blockIndex 234), mark66, mark234, template316, [
       (EN.Certificate.SharedKeys.v32284, maskMove510), (EN.Certificate.SharedKeys.v33461,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 235), mark66, mark235, template316, [
       (EN.Certificate.SharedKeys.v32293, maskMove510), (EN.Certificate.SharedKeys.v33471,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 236), mark66, mark236, template316, [
       (EN.Certificate.SharedKeys.v32301, maskMove510), (EN.Certificate.SharedKeys.v33480,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 237), mark66, mark237, template316, [
       (EN.Certificate.SharedKeys.v32308, maskMove510), (EN.Certificate.SharedKeys.v33488,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 238), mark66, mark238, template316, [
       (EN.Certificate.SharedKeys.v32274, maskMove510), (EN.Certificate.SharedKeys.v33450,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 239), mark66, mark239, template316, [
       (EN.Certificate.SharedKeys.v32323, maskMove510), (EN.Certificate.SharedKeys.v33513,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 240), mark66, mark240, template316, [
       (EN.Certificate.SharedKeys.v32328, maskMove510), (EN.Certificate.SharedKeys.v33515,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 241), mark66, mark241, template316, [
       (EN.Certificate.SharedKeys.v32314, maskMove510), (EN.Certificate.SharedKeys.v33501,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 242), mark66, mark242, template316, [
       (EN.Certificate.SharedKeys.v32319, maskMove510), (EN.Certificate.SharedKeys.v33506,
       maskMove1254)]⟩,
     ⟨(blockIndex 66), (blockIndex 243), mark66, mark243, template317, [
       (EN.Certificate.SharedKeys.v32717, maskMove517), (EN.Certificate.SharedKeys.v33942,
       maskMove1260)]⟩,
     ⟨(blockIndex 66), (blockIndex 244), mark66, mark244, template317, [
       (EN.Certificate.SharedKeys.v32727, maskMove517), (EN.Certificate.SharedKeys.v33952,
       maskMove1260)]⟩,
     ⟨(blockIndex 66), (blockIndex 245), mark66, mark245, template317, [
       (EN.Certificate.SharedKeys.v32736, maskMove517), (EN.Certificate.SharedKeys.v33960,
       maskMove1260)]⟩,
     ⟨(blockIndex 66), (blockIndex 246), mark66, mark246, template317, [
       (EN.Certificate.SharedKeys.v32744, maskMove517), (EN.Certificate.SharedKeys.v33966,
       maskMove1260)]⟩,
     ⟨(blockIndex 66), (blockIndex 247), mark66, mark247, template317, [
       (EN.Certificate.SharedKeys.v32766, maskMove517), (EN.Certificate.SharedKeys.v33970,
       maskMove1261)]⟩,
     ⟨(blockIndex 66), (blockIndex 248), mark66, mark248, template317, [
       (EN.Certificate.SharedKeys.v32771, maskMove517), (EN.Certificate.SharedKeys.v33972,
       maskMove1260)]⟩,
     ⟨(blockIndex 66), (blockIndex 249), mark66, mark249, template317, [
       (EN.Certificate.SharedKeys.v32751, maskMove517), (EN.Certificate.SharedKeys.v33942,
       maskMove1261)]⟩,
     ⟨(blockIndex 66), (blockIndex 250), mark66, mark250, template317, [
       (EN.Certificate.SharedKeys.v32757, maskMove517), (EN.Certificate.SharedKeys.v33960,
       maskMove1261)]⟩,
     ⟨(blockIndex 66), (blockIndex 251), mark66, mark251, template317, [
       (EN.Certificate.SharedKeys.v32762, maskMove517), (EN.Certificate.SharedKeys.v33966,
       maskMove1261)]⟩,
     ⟨(blockIndex 66), (blockIndex 252), mark66, mark252, template318, [
       (EN.Certificate.SharedKeys.v32795, maskMove520), (EN.Certificate.SharedKeys.v33993,
       maskMove1263)]⟩,
     ⟨(blockIndex 66), (blockIndex 253), mark66, mark253, template318, [
       (EN.Certificate.SharedKeys.v32805, maskMove520), (EN.Certificate.SharedKeys.v34003,
       maskMove1263)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12384
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12416


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 254), mark66, mark254, template318, [
      (EN.Certificate.SharedKeys.v32814, maskMove520), (EN.Certificate.SharedKeys.v34011,
      maskMove1263)]⟩,
     ⟨(blockIndex 66), (blockIndex 255), mark66, mark255, template318, [
       (EN.Certificate.SharedKeys.v32822, maskMove520), (EN.Certificate.SharedKeys.v34017,
       maskMove1263)]⟩,
     ⟨(blockIndex 66), (blockIndex 256), mark66, mark256, template318, [
       (EN.Certificate.SharedKeys.v32784, maskMove520), (EN.Certificate.SharedKeys.v33981,
       maskMove1263)]⟩,
     ⟨(blockIndex 66), (blockIndex 257), mark66, mark257, template318, [
       (EN.Certificate.SharedKeys.v32844, maskMove520), (EN.Certificate.SharedKeys.v34021,
       maskMove1264)]⟩,
     ⟨(blockIndex 66), (blockIndex 258), mark66, mark258, template318, [
       (EN.Certificate.SharedKeys.v32849, maskMove520), (EN.Certificate.SharedKeys.v34023,
       maskMove1263)]⟩,
     ⟨(blockIndex 66), (blockIndex 259), mark66, mark259, template318, [
       (EN.Certificate.SharedKeys.v32829, maskMove520), (EN.Certificate.SharedKeys.v33993,
       maskMove1264)]⟩,
     ⟨(blockIndex 66), (blockIndex 260), mark66, mark260, template318, [
       (EN.Certificate.SharedKeys.v32835, maskMove520), (EN.Certificate.SharedKeys.v34011,
       maskMove1264)]⟩,
     ⟨(blockIndex 66), (blockIndex 261), mark66, mark261, template318, [
       (EN.Certificate.SharedKeys.v32840, maskMove520), (EN.Certificate.SharedKeys.v34017,
       maskMove1264)]⟩,
     ⟨(blockIndex 66), (blockIndex 262), mark66, mark262, template319, [
       (EN.Certificate.SharedKeys.v33170, maskMove556), (EN.Certificate.SharedKeys.v34074,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 263), mark66, mark263, template319, [
       (EN.Certificate.SharedKeys.v33180, maskMove556), (EN.Certificate.SharedKeys.v34081,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 264), mark66, mark264, template319, [
       (EN.Certificate.SharedKeys.v33189, maskMove556), (EN.Certificate.SharedKeys.v34087,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 265), mark66, mark265, template319, [
       (EN.Certificate.SharedKeys.v33197, maskMove556), (EN.Certificate.SharedKeys.v34092,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 266), mark66, mark266, template319, [
       (EN.Certificate.SharedKeys.v33219, maskMove556), (EN.Certificate.SharedKeys.v34096,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 267), mark66, mark267, template319, [
       (EN.Certificate.SharedKeys.v33224, maskMove556), (EN.Certificate.SharedKeys.v34101,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 268), mark66, mark268, template319, [
       (EN.Certificate.SharedKeys.v33204, maskMove556), (EN.Certificate.SharedKeys.v34036,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 269), mark66, mark269, template319, [
       (EN.Certificate.SharedKeys.v33210, maskMove556), (EN.Certificate.SharedKeys.v34057,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 270), mark66, mark270, template319, [
       (EN.Certificate.SharedKeys.v33215, maskMove556), (EN.Certificate.SharedKeys.v34066,
       maskMove1324)]⟩,
     ⟨(blockIndex 66), (blockIndex 271), mark66, mark271, template320, [
       (EN.Certificate.SharedKeys.v33248, maskMove558), (EN.Certificate.SharedKeys.v34165,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 272), mark66, mark272, template320, [
       (EN.Certificate.SharedKeys.v33258, maskMove558), (EN.Certificate.SharedKeys.v34172,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 273), mark66, mark273, template320, [
       (EN.Certificate.SharedKeys.v33267, maskMove558), (EN.Certificate.SharedKeys.v34178,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 274), mark66, mark274, template320, [
       (EN.Certificate.SharedKeys.v33275, maskMove558), (EN.Certificate.SharedKeys.v34183,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 275), mark66, mark275, template320, [
       (EN.Certificate.SharedKeys.v33237, maskMove558), (EN.Certificate.SharedKeys.v34115,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 276), mark66, mark276, template320, [
       (EN.Certificate.SharedKeys.v33297, maskMove558), (EN.Certificate.SharedKeys.v34187,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 277), mark66, mark277, template320, [
       (EN.Certificate.SharedKeys.v33302, maskMove558), (EN.Certificate.SharedKeys.v34192,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 278), mark66, mark278, template320, [
       (EN.Certificate.SharedKeys.v33282, maskMove558), (EN.Certificate.SharedKeys.v34127,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 279), mark66, mark279, template320, [
       (EN.Certificate.SharedKeys.v33288, maskMove558), (EN.Certificate.SharedKeys.v34148,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 280), mark66, mark280, template320, [
       (EN.Certificate.SharedKeys.v33293, maskMove558), (EN.Certificate.SharedKeys.v34157,
       maskMove1327)]⟩,
     ⟨(blockIndex 66), (blockIndex 281), mark66, mark281, template321, [
       (EN.Certificate.SharedKeys.v33841, maskMove566), (EN.Certificate.SharedKeys.v34256,
       maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 282), mark66, mark282, template321, [
       (EN.Certificate.SharedKeys.v33851, maskMove566), (EN.Certificate.SharedKeys.v34263,
       maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 283), mark66, mark283, template321, [
       (EN.Certificate.SharedKeys.v33859, maskMove566), (EN.Certificate.SharedKeys.v34269,
       maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 284), mark66, mark284, template321, [
       (EN.Certificate.SharedKeys.v33865, maskMove566), (EN.Certificate.SharedKeys.v34274,
       maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 285), mark66, mark285, template321, [
       (EN.Certificate.SharedKeys.v33869, maskMove566), (EN.Certificate.SharedKeys.v34278,
       maskMove1340)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12416
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12448


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 286), mark66, mark286, template321, [
      (EN.Certificate.SharedKeys.v33874, maskMove566), (EN.Certificate.SharedKeys.v34283,
      maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 287), mark66, mark287, template321, [
       (EN.Certificate.SharedKeys.v33841, maskMove567), (EN.Certificate.SharedKeys.v34206,
       maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 288), mark66, mark288, template321, [
       (EN.Certificate.SharedKeys.v33851, maskMove567), (EN.Certificate.SharedKeys.v34218,
       maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 289), mark66, mark289, template321, [
       (EN.Certificate.SharedKeys.v33859, maskMove567), (EN.Certificate.SharedKeys.v34239,
       maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 290), mark66, mark290, template321, [
       (EN.Certificate.SharedKeys.v33865, maskMove567), (EN.Certificate.SharedKeys.v34248,
       maskMove1340)]⟩,
     ⟨(blockIndex 66), (blockIndex 291), mark66, mark291, template322, [
       (EN.Certificate.SharedKeys.v33896, maskMove569), (EN.Certificate.SharedKeys.v34361,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 292), mark66, mark292, template322, [
       (EN.Certificate.SharedKeys.v33906, maskMove569), (EN.Certificate.SharedKeys.v34368,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 293), mark66, mark293, template322, [
       (EN.Certificate.SharedKeys.v33914, maskMove569), (EN.Certificate.SharedKeys.v34374,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 294), mark66, mark294, template322, [
       (EN.Certificate.SharedKeys.v33920, maskMove569), (EN.Certificate.SharedKeys.v34379,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 295), mark66, mark295, template322, [
       (EN.Certificate.SharedKeys.v33884, maskMove569), (EN.Certificate.SharedKeys.v34298,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 296), mark66, mark296, template322, [
       (EN.Certificate.SharedKeys.v33924, maskMove569), (EN.Certificate.SharedKeys.v34383,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 297), mark66, mark297, template322, [
       (EN.Certificate.SharedKeys.v33929, maskMove569), (EN.Certificate.SharedKeys.v34388,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 298), mark66, mark298, template322, [
       (EN.Certificate.SharedKeys.v33896, maskMove570), (EN.Certificate.SharedKeys.v34311,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 299), mark66, mark299, template322, [
       (EN.Certificate.SharedKeys.v33906, maskMove570), (EN.Certificate.SharedKeys.v34323,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 300), mark66, mark300, template322, [
       (EN.Certificate.SharedKeys.v33914, maskMove570), (EN.Certificate.SharedKeys.v34344,
       maskMove1345)]⟩,
     ⟨(blockIndex 66), (blockIndex 301), mark66, mark301, template322, [
       (EN.Certificate.SharedKeys.v33920, maskMove570), (EN.Certificate.SharedKeys.v34353,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 67), mark67, mark67, template298, [
       (EN.Certificate.SharedKeys.v19497, maskMove151), (EN.Certificate.SharedKeys.v23316,
       maskMove894)]⟩,
     ⟨(blockIndex 67), (blockIndex 68), mark67, mark68, template298, [
       (EN.Certificate.SharedKeys.v19500, maskMove151), (EN.Certificate.SharedKeys.v23319,
       maskMove894)]⟩,
     ⟨(blockIndex 67), (blockIndex 69), mark67, mark69, template299, [
       (EN.Certificate.SharedKeys.v19667, maskMove153), (EN.Certificate.SharedKeys.v23375,
       maskMove896)]⟩,
     ⟨(blockIndex 67), (blockIndex 70), mark67, mark70, template299, [
       (EN.Certificate.SharedKeys.v19677, maskMove153), (EN.Certificate.SharedKeys.v23385,
       maskMove896)]⟩,
     ⟨(blockIndex 67), (blockIndex 71), mark67, mark71, template299, [
       (EN.Certificate.SharedKeys.v19694, maskMove153), (EN.Certificate.SharedKeys.v23393,
       maskMove896)]⟩,
     ⟨(blockIndex 67), (blockIndex 72), mark67, mark72, template299, [
       (EN.Certificate.SharedKeys.v19701, maskMove153), (EN.Certificate.SharedKeys.v23399,
       maskMove896)]⟩,
     ⟨(blockIndex 67), (blockIndex 73), mark67, mark73, template299, [
       (EN.Certificate.SharedKeys.v19686, maskMove153), (EN.Certificate.SharedKeys.v23385,
       maskMove897)]⟩,
     ⟨(blockIndex 67), (blockIndex 74), mark67, mark74, template299, [
       (EN.Certificate.SharedKeys.v19707, maskMove153), (EN.Certificate.SharedKeys.v23405,
       maskMove896)]⟩,
     ⟨(blockIndex 67), (blockIndex 75), mark67, mark75, template299, [
       (EN.Certificate.SharedKeys.v19717, maskMove153), (EN.Certificate.SharedKeys.v23411,
       maskMove896)]⟩,
     ⟨(blockIndex 67), (blockIndex 76), mark67, mark76, template299, [
       (EN.Certificate.SharedKeys.v19712, maskMove153), (EN.Certificate.SharedKeys.v23405,
       maskMove897)]⟩,
     ⟨(blockIndex 67), (blockIndex 77), mark67, mark77, template299, [
       (EN.Certificate.SharedKeys.v19718, maskMove153), (EN.Certificate.SharedKeys.v23412,
       maskMove896)]⟩,
     ⟨(blockIndex 67), (blockIndex 105), mark67, mark105, template300, [
       (EN.Certificate.SharedKeys.v24263, maskMove186), (EN.Certificate.SharedKeys.v27037,
       maskMove937)]⟩,
     ⟨(blockIndex 67), (blockIndex 106), mark67, mark106, template300, [
       (EN.Certificate.SharedKeys.v24264, maskMove187), (EN.Certificate.SharedKeys.v27042,
       maskMove937)]⟩,
     ⟨(blockIndex 67), (blockIndex 107), mark67, mark107, template301, [
       (EN.Certificate.SharedKeys.v24370, maskMove188), (EN.Certificate.SharedKeys.v27124,
       maskMove938)]⟩,
     ⟨(blockIndex 67), (blockIndex 108), mark67, mark108, template301, [
       (EN.Certificate.SharedKeys.v24378, maskMove188), (EN.Certificate.SharedKeys.v27145,
       maskMove938)]⟩,
     ⟨(blockIndex 67), (blockIndex 109), mark67, mark109, template301, [
       (EN.Certificate.SharedKeys.v24387, maskMove188), (EN.Certificate.SharedKeys.v27154,
       maskMove938)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12448
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1248


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 185), mark7, mark185, template82, [
      (EN.Certificate.SharedKeys.v17198, maskMove313), (EN.Certificate.SharedKeys.v19980,
      maskMove1066)]⟩,
     ⟨(blockIndex 7), (blockIndex 186), mark7, mark186, template82, [
       (EN.Certificate.SharedKeys.v17203, maskMove313), (EN.Certificate.SharedKeys.v19984,
       maskMove1066)]⟩,
     ⟨(blockIndex 7), (blockIndex 188), mark7, mark188, template82, [
       (EN.Certificate.SharedKeys.v17202, maskMove313), (EN.Certificate.SharedKeys.v19983,
       maskMove1066)]⟩,
     ⟨(blockIndex 7), (blockIndex 189), mark7, mark189, template82, [
       (EN.Certificate.SharedKeys.v17204, maskMove313), (EN.Certificate.SharedKeys.v19985,
       maskMove1066)]⟩,
     ⟨(blockIndex 7), (blockIndex 190), mark7, mark190, template83, [
       (EN.Certificate.SharedKeys.v18298, maskMove363), (EN.Certificate.SharedKeys.v20275,
       maskMove1098)]⟩,
     ⟨(blockIndex 7), (blockIndex 191), mark7, mark191, template83, [
       (EN.Certificate.SharedKeys.v18299, maskMove363), (EN.Certificate.SharedKeys.v20276,
       maskMove1098)]⟩,
     ⟨(blockIndex 7), (blockIndex 192), mark7, mark192, template83, [
       (EN.Certificate.SharedKeys.v18301, maskMove363), (EN.Certificate.SharedKeys.v20277,
       maskMove1098)]⟩,
     ⟨(blockIndex 7), (blockIndex 193), mark7, mark193, template83, [
       (EN.Certificate.SharedKeys.v18300, maskMove363), (EN.Certificate.SharedKeys.v20278,
       maskMove1098)]⟩,
     ⟨(blockIndex 7), (blockIndex 194), mark7, mark194, template83, [
       (EN.Certificate.SharedKeys.v18303, maskMove363), (EN.Certificate.SharedKeys.v20281,
       maskMove1098)]⟩,
     ⟨(blockIndex 7), (blockIndex 195), mark7, mark195, template83, [
       (EN.Certificate.SharedKeys.v18304, maskMove363), (EN.Certificate.SharedKeys.v20282,
       maskMove1098)]⟩,
     ⟨(blockIndex 7), (blockIndex 196), mark7, mark196, template83, [
       (EN.Certificate.SharedKeys.v18305, maskMove363), (EN.Certificate.SharedKeys.v20279,
       maskMove1098)]⟩,
     ⟨(blockIndex 7), (blockIndex 197), mark7, mark197, template83, [
       (EN.Certificate.SharedKeys.v18306, maskMove363), (EN.Certificate.SharedKeys.v20280,
       maskMove1098)]⟩,
     ⟨(blockIndex 7), (blockIndex 198), mark7, mark198, template84, [
       (EN.Certificate.SharedKeys.v18343, maskMove364), (EN.Certificate.SharedKeys.v20323,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 199), mark7, mark199, template84, [
       (EN.Certificate.SharedKeys.v18345, maskMove364), (EN.Certificate.SharedKeys.v20324,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 200), mark7, mark200, template84, [
       (EN.Certificate.SharedKeys.v18347, maskMove364), (EN.Certificate.SharedKeys.v20325,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 201), mark7, mark201, template84, [
       (EN.Certificate.SharedKeys.v18346, maskMove364), (EN.Certificate.SharedKeys.v20326,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 202), mark7, mark202, template84, [
       (EN.Certificate.SharedKeys.v18344, maskMove364), (EN.Certificate.SharedKeys.v20315,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 203), mark7, mark203, template84, [
       (EN.Certificate.SharedKeys.v18349, maskMove364), (EN.Certificate.SharedKeys.v20329,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 204), mark7, mark204, template84, [
       (EN.Certificate.SharedKeys.v18350, maskMove364), (EN.Certificate.SharedKeys.v20330,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 205), mark7, mark205, template84, [
       (EN.Certificate.SharedKeys.v18351, maskMove364), (EN.Certificate.SharedKeys.v20327,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 206), mark7, mark206, template84, [
       (EN.Certificate.SharedKeys.v18352, maskMove364), (EN.Certificate.SharedKeys.v20328,
       maskMove1100)]⟩,
     ⟨(blockIndex 7), (blockIndex 207), mark7, mark207, template85, [
       (EN.Certificate.SharedKeys.v18736, maskMove372), (EN.Certificate.SharedKeys.v20550,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 208), mark7, mark208, template85, [
       (EN.Certificate.SharedKeys.v18737, maskMove372), (EN.Certificate.SharedKeys.v20551,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 209), mark7, mark209, template85, [
       (EN.Certificate.SharedKeys.v18739, maskMove372), (EN.Certificate.SharedKeys.v20552,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 210), mark7, mark210, template85, [
       (EN.Certificate.SharedKeys.v18738, maskMove372), (EN.Certificate.SharedKeys.v20553,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 211), mark7, mark211, template85, [
       (EN.Certificate.SharedKeys.v18742, maskMove372), (EN.Certificate.SharedKeys.v20557,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 212), mark7, mark212, template85, [
       (EN.Certificate.SharedKeys.v18743, maskMove372), (EN.Certificate.SharedKeys.v20558,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 213), mark7, mark213, template85, [
       (EN.Certificate.SharedKeys.v18741, maskMove372), (EN.Certificate.SharedKeys.v20554,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 214), mark7, mark214, template85, [
       (EN.Certificate.SharedKeys.v18744, maskMove372), (EN.Certificate.SharedKeys.v20555,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 215), mark7, mark215, template85, [
       (EN.Certificate.SharedKeys.v18745, maskMove372), (EN.Certificate.SharedKeys.v20556,
       maskMove1112)]⟩,
     ⟨(blockIndex 7), (blockIndex 216), mark7, mark216, template86, [
       (EN.Certificate.SharedKeys.v18791, maskMove373), (EN.Certificate.SharedKeys.v20608,
       maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 217), mark7, mark217, template86, [
       (EN.Certificate.SharedKeys.v18793, maskMove373), (EN.Certificate.SharedKeys.v20609,
       maskMove1114)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1248
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12480


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 110), mark67, mark110, template301, [
      (EN.Certificate.SharedKeys.v24393, maskMove188), (EN.Certificate.SharedKeys.v27162,
      maskMove938)]⟩,
     ⟨(blockIndex 67), (blockIndex 111), mark67, mark111, template301, [
       (EN.Certificate.SharedKeys.v24387, maskMove189), (EN.Certificate.SharedKeys.v27135,
       maskMove938)]⟩,
     ⟨(blockIndex 67), (blockIndex 112), mark67, mark112, template301, [
       (EN.Certificate.SharedKeys.v24398, maskMove188), (EN.Certificate.SharedKeys.v27176,
       maskMove938)]⟩,
     ⟨(blockIndex 67), (blockIndex 113), mark67, mark113, template301, [
       (EN.Certificate.SharedKeys.v24403, maskMove188), (EN.Certificate.SharedKeys.v27177,
       maskMove938)]⟩,
     ⟨(blockIndex 67), (blockIndex 114), mark67, mark114, template301, [
       (EN.Certificate.SharedKeys.v24403, maskMove189), (EN.Certificate.SharedKeys.v27169,
       maskMove938)]⟩,
     ⟨(blockIndex 67), (blockIndex 115), mark67, mark115, template301, [
       (EN.Certificate.SharedKeys.v24408, maskMove188), (EN.Certificate.SharedKeys.v27179,
       maskMove938)]⟩,
     ⟨(blockIndex 67), (blockIndex 116), mark67, mark116, template302, [
       (EN.Certificate.SharedKeys.v25800, maskMove240), (EN.Certificate.SharedKeys.v30524,
       maskMove985)]⟩,
     ⟨(blockIndex 67), (blockIndex 117), mark67, mark117, template302, [
       (EN.Certificate.SharedKeys.v25791, maskMove240), (EN.Certificate.SharedKeys.v30534,
       maskMove985)]⟩,
     ⟨(blockIndex 67), (blockIndex 118), mark67, mark118, template302, [
       (EN.Certificate.SharedKeys.v25808, maskMove240), (EN.Certificate.SharedKeys.v30543,
       maskMove985)]⟩,
     ⟨(blockIndex 67), (blockIndex 119), mark67, mark119, template302, [
       (EN.Certificate.SharedKeys.v25815, maskMove240), (EN.Certificate.SharedKeys.v30551,
       maskMove985)]⟩,
     ⟨(blockIndex 67), (blockIndex 120), mark67, mark120, template302, [
       (EN.Certificate.SharedKeys.v25821, maskMove240), (EN.Certificate.SharedKeys.v30558,
       maskMove985)]⟩,
     ⟨(blockIndex 67), (blockIndex 121), mark67, mark121, template302, [
       (EN.Certificate.SharedKeys.v25833, maskMove240), (EN.Certificate.SharedKeys.v30565,
       maskMove985)]⟩,
     ⟨(blockIndex 67), (blockIndex 122), mark67, mark122, template302, [
       (EN.Certificate.SharedKeys.v25826, maskMove240), (EN.Certificate.SharedKeys.v30566,
       maskMove985)]⟩,
     ⟨(blockIndex 67), (blockIndex 123), mark67, mark123, template302, [
       (EN.Certificate.SharedKeys.v25836, maskMove240), (EN.Certificate.SharedKeys.v30568,
       maskMove985)]⟩,
     ⟨(blockIndex 67), (blockIndex 124), mark67, mark124, template303, [
       (EN.Certificate.SharedKeys.v25927, maskMove242), (EN.Certificate.SharedKeys.v30591,
       maskMove988)]⟩,
     ⟨(blockIndex 67), (blockIndex 125), mark67, mark125, template303, [
       (EN.Certificate.SharedKeys.v25929, maskMove243), (EN.Certificate.SharedKeys.v30601,
       maskMove988)]⟩,
     ⟨(blockIndex 67), (blockIndex 126), mark67, mark126, template303, [
       (EN.Certificate.SharedKeys.v25938, maskMove243), (EN.Certificate.SharedKeys.v30607,
       maskMove988)]⟩,
     ⟨(blockIndex 67), (blockIndex 127), mark67, mark127, template303, [
       (EN.Certificate.SharedKeys.v25943, maskMove242), (EN.Certificate.SharedKeys.v30612,
       maskMove988)]⟩,
     ⟨(blockIndex 67), (blockIndex 128), mark67, mark128, template303, [
       (EN.Certificate.SharedKeys.v25936, maskMove242), (EN.Certificate.SharedKeys.v30594,
       maskMove989)]⟩,
     ⟨(blockIndex 67), (blockIndex 129), mark67, mark129, template303, [
       (EN.Certificate.SharedKeys.v25947, maskMove242), (EN.Certificate.SharedKeys.v30616,
       maskMove988)]⟩,
     ⟨(blockIndex 67), (blockIndex 130), mark67, mark130, template303, [
       (EN.Certificate.SharedKeys.v25950, maskMove242), (EN.Certificate.SharedKeys.v30623,
       maskMove988)]⟩,
     ⟨(blockIndex 67), (blockIndex 131), mark67, mark131, template303, [
       (EN.Certificate.SharedKeys.v25952, maskMove243), (EN.Certificate.SharedKeys.v30619,
       maskMove989)]⟩,
     ⟨(blockIndex 67), (blockIndex 132), mark67, mark132, template303, [
       (EN.Certificate.SharedKeys.v25956, maskMove242), (EN.Certificate.SharedKeys.v30625,
       maskMove988)]⟩,
     ⟨(blockIndex 67), (blockIndex 133), mark67, mark133, template304, [
       (EN.Certificate.SharedKeys.v26659, maskMove253), (EN.Certificate.SharedKeys.v31023,
       maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 134), mark67, mark134, template304, [
       (EN.Certificate.SharedKeys.v26669, maskMove253), (EN.Certificate.SharedKeys.v31034,
       maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 135), mark67, mark135, template304, [
       (EN.Certificate.SharedKeys.v26678, maskMove253), (EN.Certificate.SharedKeys.v31044,
       maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 136), mark67, mark136, template304, [
       (EN.Certificate.SharedKeys.v26686, maskMove253), (EN.Certificate.SharedKeys.v31053,
       maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 137), mark67, mark137, template304, [
       (EN.Certificate.SharedKeys.v26693, maskMove253), (EN.Certificate.SharedKeys.v31068,
       maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 138), mark67, mark138, template304, [
       (EN.Certificate.SharedKeys.v26704, maskMove253), (EN.Certificate.SharedKeys.v31075,
       maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 139), mark67, mark139, template304, [
       (EN.Certificate.SharedKeys.v26699, maskMove253), (EN.Certificate.SharedKeys.v31061,
       maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 140), mark67, mark140, template304, [
       (EN.Certificate.SharedKeys.v26709, maskMove253), (EN.Certificate.SharedKeys.v31076,
       maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 141), mark67, mark141, template304, [
       (EN.Certificate.SharedKeys.v26711, maskMove253), (EN.Certificate.SharedKeys.v31078,
       maskMove1000)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12480
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12512


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 142), mark67, mark142, template305, [
      (EN.Certificate.SharedKeys.v26913, maskMove255), (EN.Certificate.SharedKeys.v31102,
      maskMove1003)]⟩,
     ⟨(blockIndex 67), (blockIndex 143), mark67, mark143, template305, [
       (EN.Certificate.SharedKeys.v26924, maskMove255), (EN.Certificate.SharedKeys.v31113,
       maskMove1003)]⟩,
     ⟨(blockIndex 67), (blockIndex 144), mark67, mark144, template305, [
       (EN.Certificate.SharedKeys.v26943, maskMove255), (EN.Certificate.SharedKeys.v31120,
       maskMove1003)]⟩,
     ⟨(blockIndex 67), (blockIndex 145), mark67, mark145, template305, [
       (EN.Certificate.SharedKeys.v26951, maskMove255), (EN.Certificate.SharedKeys.v31126,
       maskMove1003)]⟩,
     ⟨(blockIndex 67), (blockIndex 146), mark67, mark146, template305, [
       (EN.Certificate.SharedKeys.v26934, maskMove255), (EN.Certificate.SharedKeys.v31105,
       maskMove1004)]⟩,
     ⟨(blockIndex 67), (blockIndex 147), mark67, mark147, template305, [
       (EN.Certificate.SharedKeys.v26958, maskMove255), (EN.Certificate.SharedKeys.v31135,
       maskMove1003)]⟩,
     ⟨(blockIndex 67), (blockIndex 148), mark67, mark148, template305, [
       (EN.Certificate.SharedKeys.v26969, maskMove255), (EN.Certificate.SharedKeys.v31142,
       maskMove1003)]⟩,
     ⟨(blockIndex 67), (blockIndex 149), mark67, mark149, template305, [
       (EN.Certificate.SharedKeys.v26964, maskMove255), (EN.Certificate.SharedKeys.v31131,
       maskMove1003)]⟩,
     ⟨(blockIndex 67), (blockIndex 150), mark67, mark150, template305, [
       (EN.Certificate.SharedKeys.v26974, maskMove255), (EN.Certificate.SharedKeys.v31138,
       maskMove1004)]⟩,
     ⟨(blockIndex 67), (blockIndex 151), mark67, mark151, template305, [
       (EN.Certificate.SharedKeys.v26976, maskMove255), (EN.Certificate.SharedKeys.v31144,
       maskMove1003)]⟩,
     ⟨(blockIndex 67), (blockIndex 152), mark67, mark152, template306, [
       (EN.Certificate.SharedKeys.v06439, maskMove19)]⟩,
     ⟨(blockIndex 67), (blockIndex 153), mark67, mark153, template307, [
       (EN.Certificate.SharedKeys.v24713, maskMove339), (EN.Certificate.SharedKeys.v28482,
       maskMove1085)]⟩,
     ⟨(blockIndex 67), (blockIndex 154), mark67, mark154, template306, [
       (EN.Certificate.SharedKeys.v06488, maskMove19)]⟩,
     ⟨(blockIndex 67), (blockIndex 155), mark67, mark155, template307, [
       (EN.Certificate.SharedKeys.v24731, maskMove339), (EN.Certificate.SharedKeys.v28491,
       maskMove1085)]⟩,
     ⟨(blockIndex 67), (blockIndex 156), mark67, mark156, template306, [
       (EN.Certificate.SharedKeys.v06530, maskMove19)]⟩,
     ⟨(blockIndex 67), (blockIndex 157), mark67, mark157, template307, [
       (EN.Certificate.SharedKeys.v24732, maskMove339), (EN.Certificate.SharedKeys.v28506,
       maskMove1085)]⟩,
     ⟨(blockIndex 67), (blockIndex 158), mark67, mark158, template306, [
       (EN.Certificate.SharedKeys.v06565, maskMove19)]⟩,
     ⟨(blockIndex 67), (blockIndex 159), mark67, mark159, template307, [
       (EN.Certificate.SharedKeys.v24730, maskMove339), (EN.Certificate.SharedKeys.v28499,
       maskMove1085)]⟩,
     ⟨(blockIndex 67), (blockIndex 160), mark67, mark160, template306, [
       (EN.Certificate.SharedKeys.v06593, maskMove19)]⟩,
     ⟨(blockIndex 67), (blockIndex 161), mark67, mark161, template307, [
       (EN.Certificate.SharedKeys.v24721, maskMove339), (EN.Certificate.SharedKeys.v28513,
       maskMove1085)]⟩,
     ⟨(blockIndex 67), (blockIndex 162), mark67, mark162, template306, [
       (EN.Certificate.SharedKeys.v06621, maskMove19)]⟩,
     ⟨(blockIndex 67), (blockIndex 163), mark67, mark163, template307, [
       (EN.Certificate.SharedKeys.v24729, maskMove339), (EN.Certificate.SharedKeys.v28514,
       maskMove1085)]⟩,
     ⟨(blockIndex 67), (blockIndex 164), mark67, mark164, template307, [
       (EN.Certificate.SharedKeys.v24733, maskMove339), (EN.Certificate.SharedKeys.v28516,
       maskMove1085)]⟩,
     ⟨(blockIndex 67), (blockIndex 165), mark67, mark165, template308, [
       (EN.Certificate.SharedKeys.v25197, maskMove342), (EN.Certificate.SharedKeys.v28593,
       maskMove1087)]⟩,
     ⟨(blockIndex 67), (blockIndex 166), mark67, mark166, template308, [
       (EN.Certificate.SharedKeys.v25213, maskMove342), (EN.Certificate.SharedKeys.v28612,
       maskMove1087)]⟩,
     ⟨(blockIndex 67), (blockIndex 167), mark67, mark167, template308, [
       (EN.Certificate.SharedKeys.v25219, maskMove342), (EN.Certificate.SharedKeys.v28627,
       maskMove1087)]⟩,
     ⟨(blockIndex 67), (blockIndex 168), mark67, mark168, template308, [
       (EN.Certificate.SharedKeys.v25206, maskMove342), (EN.Certificate.SharedKeys.v28620,
       maskMove1087)]⟩,
     ⟨(blockIndex 67), (blockIndex 169), mark67, mark169, template308, [
       (EN.Certificate.SharedKeys.v25206, maskMove343), (EN.Certificate.SharedKeys.v28603,
       maskMove1087)]⟩,
     ⟨(blockIndex 67), (blockIndex 170), mark67, mark170, template308, [
       (EN.Certificate.SharedKeys.v25224, maskMove342), (EN.Certificate.SharedKeys.v28634,
       maskMove1087)]⟩,
     ⟨(blockIndex 67), (blockIndex 171), mark67, mark171, template308, [
       (EN.Certificate.SharedKeys.v25229, maskMove342), (EN.Certificate.SharedKeys.v28635,
       maskMove1087)]⟩,
     ⟨(blockIndex 67), (blockIndex 172), mark67, mark172, template308, [
       (EN.Certificate.SharedKeys.v25230, maskMove342), (EN.Certificate.SharedKeys.v28637,
       maskMove1087)]⟩,
     ⟨(blockIndex 67), (blockIndex 173), mark67, mark173, template309, [
       (EN.Certificate.SharedKeys.v24934, maskMove354), (EN.Certificate.SharedKeys.v29142,
       maskMove1094)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12512
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12544


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 174), mark67, mark174, template309, [
      (EN.Certificate.SharedKeys.v24960, maskMove354), (EN.Certificate.SharedKeys.v29152,
      maskMove1094)]⟩,
     ⟨(blockIndex 67), (blockIndex 175), mark67, mark175, template309, [
       (EN.Certificate.SharedKeys.v24962, maskMove354), (EN.Certificate.SharedKeys.v29169,
       maskMove1094)]⟩,
     ⟨(blockIndex 67), (blockIndex 176), mark67, mark176, template309, [
       (EN.Certificate.SharedKeys.v24961, maskMove354), (EN.Certificate.SharedKeys.v29161,
       maskMove1094)]⟩,
     ⟨(blockIndex 67), (blockIndex 177), mark67, mark177, template309, [
       (EN.Certificate.SharedKeys.v24943, maskMove354), (EN.Certificate.SharedKeys.v29183,
       maskMove1094)]⟩,
     ⟨(blockIndex 67), (blockIndex 178), mark67, mark178, template309, [
       (EN.Certificate.SharedKeys.v24959, maskMove354), (EN.Certificate.SharedKeys.v29184,
       maskMove1094)]⟩,
     ⟨(blockIndex 67), (blockIndex 179), mark67, mark179, template309, [
       (EN.Certificate.SharedKeys.v24951, maskMove354), (EN.Certificate.SharedKeys.v29176,
       maskMove1094)]⟩,
     ⟨(blockIndex 67), (blockIndex 180), mark67, mark180, template309, [
       (EN.Certificate.SharedKeys.v24964, maskMove354), (EN.Certificate.SharedKeys.v29186,
       maskMove1094)]⟩,
     ⟨(blockIndex 67), (blockIndex 181), mark67, mark181, template310, [
       (EN.Certificate.SharedKeys.v25395, maskMove360), (EN.Certificate.SharedKeys.v29275,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 182), mark67, mark182, template310, [
       (EN.Certificate.SharedKeys.v25412, maskMove359), (EN.Certificate.SharedKeys.v29296,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 183), mark67, mark183, template310, [
       (EN.Certificate.SharedKeys.v25419, maskMove360), (EN.Certificate.SharedKeys.v29313,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 184), mark67, mark184, template310, [
       (EN.Certificate.SharedKeys.v25418, maskMove359), (EN.Certificate.SharedKeys.v29305,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 185), mark67, mark185, template310, [
       (EN.Certificate.SharedKeys.v25404, maskMove359), (EN.Certificate.SharedKeys.v29286,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 186), mark67, mark186, template310, [
       (EN.Certificate.SharedKeys.v25400, maskMove360), (EN.Certificate.SharedKeys.v29327,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 187), mark67, mark187, template310, [
       (EN.Certificate.SharedKeys.v25417, maskMove360), (EN.Certificate.SharedKeys.v29328,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 188), mark67, mark188, template310, [
       (EN.Certificate.SharedKeys.v25409, maskMove360), (EN.Certificate.SharedKeys.v29320,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 189), mark67, mark189, template310, [
       (EN.Certificate.SharedKeys.v25421, maskMove360), (EN.Certificate.SharedKeys.v29330,
       maskMove1096)]⟩,
     ⟨(blockIndex 67), (blockIndex 190), mark67, mark190, template311, [
       (EN.Certificate.SharedKeys.v27728, maskMove387), (EN.Certificate.SharedKeys.v31412,
       maskMove1134)]⟩,
     ⟨(blockIndex 67), (blockIndex 191), mark67, mark191, template311, [
       (EN.Certificate.SharedKeys.v27738, maskMove387), (EN.Certificate.SharedKeys.v31422,
       maskMove1134)]⟩,
     ⟨(blockIndex 67), (blockIndex 192), mark67, mark192, template311, [
       (EN.Certificate.SharedKeys.v27740, maskMove387), (EN.Certificate.SharedKeys.v31439,
       maskMove1134)]⟩,
     ⟨(blockIndex 67), (blockIndex 193), mark67, mark193, template311, [
       (EN.Certificate.SharedKeys.v27739, maskMove387), (EN.Certificate.SharedKeys.v31431,
       maskMove1134)]⟩,
     ⟨(blockIndex 67), (blockIndex 194), mark67, mark194, template311, [
       (EN.Certificate.SharedKeys.v27729, maskMove388), (EN.Certificate.SharedKeys.v31446,
       maskMove1134)]⟩,
     ⟨(blockIndex 67), (blockIndex 195), mark67, mark195, template311, [
       (EN.Certificate.SharedKeys.v27737, maskMove387), (EN.Certificate.SharedKeys.v31453,
       maskMove1134)]⟩,
     ⟨(blockIndex 67), (blockIndex 196), mark67, mark196, template311, [
       (EN.Certificate.SharedKeys.v27741, maskMove387), (EN.Certificate.SharedKeys.v31454,
       maskMove1134)]⟩,
     ⟨(blockIndex 67), (blockIndex 197), mark67, mark197, template311, [
       (EN.Certificate.SharedKeys.v27743, maskMove387), (EN.Certificate.SharedKeys.v31456,
       maskMove1134)]⟩,
     ⟨(blockIndex 67), (blockIndex 198), mark67, mark198, template312, [
       (EN.Certificate.SharedKeys.v28373, maskMove390), (EN.Certificate.SharedKeys.v31479,
       maskMove1137)]⟩,
     ⟨(blockIndex 67), (blockIndex 199), mark67, mark199, template312, [
       (EN.Certificate.SharedKeys.v28392, maskMove390), (EN.Certificate.SharedKeys.v31488,
       maskMove1137)]⟩,
     ⟨(blockIndex 67), (blockIndex 200), mark67, mark200, template312, [
       (EN.Certificate.SharedKeys.v28407, maskMove390), (EN.Certificate.SharedKeys.v31497,
       maskMove1138)]⟩,
     ⟨(blockIndex 67), (blockIndex 201), mark67, mark201, template312, [
       (EN.Certificate.SharedKeys.v28400, maskMove390), (EN.Certificate.SharedKeys.v31494,
       maskMove1137)]⟩,
     ⟨(blockIndex 67), (blockIndex 202), mark67, mark202, template312, [
       (EN.Certificate.SharedKeys.v28383, maskMove390), (EN.Certificate.SharedKeys.v31482,
       maskMove1138)]⟩,
     ⟨(blockIndex 67), (blockIndex 203), mark67, mark203, template312, [
       (EN.Certificate.SharedKeys.v28413, maskMove390), (EN.Certificate.SharedKeys.v31501,
       maskMove1137)]⟩,
     ⟨(blockIndex 67), (blockIndex 204), mark67, mark204, template312, [
       (EN.Certificate.SharedKeys.v28419, maskMove390), (EN.Certificate.SharedKeys.v31508,
       maskMove1137)]⟩,
     ⟨(blockIndex 67), (blockIndex 205), mark67, mark205, template312, [
       (EN.Certificate.SharedKeys.v28420, maskMove390), (EN.Certificate.SharedKeys.v31504,
       maskMove1138)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12544
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0015 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12576


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 206), mark67, mark206, template312, [
      (EN.Certificate.SharedKeys.v28421, maskMove390), (EN.Certificate.SharedKeys.v31510,
      maskMove1137)]⟩,
     ⟨(blockIndex 67), (blockIndex 207), mark67, mark207, template313, [
       (EN.Certificate.SharedKeys.v27871, maskMove403), (EN.Certificate.SharedKeys.v31775,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 208), mark67, mark208, template313, [
       (EN.Certificate.SharedKeys.v27900, maskMove403), (EN.Certificate.SharedKeys.v31786,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 209), mark67, mark209, template313, [
       (EN.Certificate.SharedKeys.v27902, maskMove403), (EN.Certificate.SharedKeys.v31805,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 210), mark67, mark210, template313, [
       (EN.Certificate.SharedKeys.v27901, maskMove403), (EN.Certificate.SharedKeys.v31796,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 211), mark67, mark211, template313, [
       (EN.Certificate.SharedKeys.v27881, maskMove403), (EN.Certificate.SharedKeys.v31820,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 212), mark67, mark212, template313, [
       (EN.Certificate.SharedKeys.v27899, maskMove403), (EN.Certificate.SharedKeys.v31827,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 213), mark67, mark213, template313, [
       (EN.Certificate.SharedKeys.v27890, maskMove403), (EN.Certificate.SharedKeys.v31813,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 214), mark67, mark214, template313, [
       (EN.Certificate.SharedKeys.v27903, maskMove403), (EN.Certificate.SharedKeys.v31828,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 215), mark67, mark215, template313, [
       (EN.Certificate.SharedKeys.v27905, maskMove403), (EN.Certificate.SharedKeys.v31830,
       maskMove1149)]⟩,
     ⟨(blockIndex 67), (blockIndex 216), mark67, mark216, template314, [
       (EN.Certificate.SharedKeys.v29042, maskMove406), (EN.Certificate.SharedKeys.v31854,
       maskMove1152)]⟩,
     ⟨(blockIndex 67), (blockIndex 217), mark67, mark217, template314, [
       (EN.Certificate.SharedKeys.v29061, maskMove405), (EN.Certificate.SharedKeys.v31864,
       maskMove1152)]⟩,
     ⟨(blockIndex 67), (blockIndex 218), mark67, mark218, template314, [
       (EN.Certificate.SharedKeys.v29069, maskMove406), (EN.Certificate.SharedKeys.v31874,
       maskMove1153)]⟩,
     ⟨(blockIndex 67), (blockIndex 219), mark67, mark219, template314, [
       (EN.Certificate.SharedKeys.v29068, maskMove405), (EN.Certificate.SharedKeys.v31871,
       maskMove1152)]⟩,
     ⟨(blockIndex 67), (blockIndex 220), mark67, mark220, template314, [
       (EN.Certificate.SharedKeys.v29052, maskMove405), (EN.Certificate.SharedKeys.v31857,
       maskMove1153)]⟩,
     ⟨(blockIndex 67), (blockIndex 221), mark67, mark221, template314, [
       (EN.Certificate.SharedKeys.v29048, maskMove406), (EN.Certificate.SharedKeys.v31883,
       maskMove1152)]⟩,
     ⟨(blockIndex 67), (blockIndex 222), mark67, mark222, template314, [
       (EN.Certificate.SharedKeys.v29067, maskMove406), (EN.Certificate.SharedKeys.v31890,
       maskMove1152)]⟩,
     ⟨(blockIndex 67), (blockIndex 223), mark67, mark223, template314, [
       (EN.Certificate.SharedKeys.v29058, maskMove406), (EN.Certificate.SharedKeys.v31879,
       maskMove1152)]⟩,
     ⟨(blockIndex 67), (blockIndex 224), mark67, mark224, template314, [
       (EN.Certificate.SharedKeys.v29070, maskMove406), (EN.Certificate.SharedKeys.v31886,
       maskMove1153)]⟩,
     ⟨(blockIndex 67), (blockIndex 225), mark67, mark225, template314, [
       (EN.Certificate.SharedKeys.v29072, maskMove406), (EN.Certificate.SharedKeys.v31892,
       maskMove1152)]⟩,
     ⟨(blockIndex 67), (blockIndex 226), mark67, mark226, template315, [
       (EN.Certificate.SharedKeys.v32217, maskMove507), (EN.Certificate.SharedKeys.v33381,
       maskMove1252)]⟩,
     ⟨(blockIndex 67), (blockIndex 227), mark67, mark227, template315, [
       (EN.Certificate.SharedKeys.v32226, maskMove507), (EN.Certificate.SharedKeys.v33391,
       maskMove1252)]⟩,
     ⟨(blockIndex 67), (blockIndex 228), mark67, mark228, template315, [
       (EN.Certificate.SharedKeys.v32234, maskMove507), (EN.Certificate.SharedKeys.v33400,
       maskMove1252)]⟩,
     ⟨(blockIndex 67), (blockIndex 229), mark67, mark229, template315, [
       (EN.Certificate.SharedKeys.v32241, maskMove507), (EN.Certificate.SharedKeys.v33408,
       maskMove1252)]⟩,
     ⟨(blockIndex 67), (blockIndex 230), mark67, mark230, template315, [
       (EN.Certificate.SharedKeys.v32256, maskMove507), (EN.Certificate.SharedKeys.v33431,
       maskMove1252)]⟩,
     ⟨(blockIndex 67), (blockIndex 231), mark67, mark231, template315, [
       (EN.Certificate.SharedKeys.v32260, maskMove507), (EN.Certificate.SharedKeys.v33432,
       maskMove1252)]⟩,
     ⟨(blockIndex 67), (blockIndex 232), mark67, mark232, template315, [
       (EN.Certificate.SharedKeys.v32247, maskMove507), (EN.Certificate.SharedKeys.v33421,
       maskMove1252)]⟩,
     ⟨(blockIndex 67), (blockIndex 233), mark67, mark233, template315, [
       (EN.Certificate.SharedKeys.v32252, maskMove507), (EN.Certificate.SharedKeys.v33426,
       maskMove1252)]⟩,
     ⟨(blockIndex 67), (blockIndex 234), mark67, mark234, template316, [
       (EN.Certificate.SharedKeys.v32283, maskMove510), (EN.Certificate.SharedKeys.v33459,
       maskMove1254)]⟩,
     ⟨(blockIndex 67), (blockIndex 235), mark67, mark235, template316, [
       (EN.Certificate.SharedKeys.v32292, maskMove510), (EN.Certificate.SharedKeys.v33469,
       maskMove1254)]⟩,
     ⟨(blockIndex 67), (blockIndex 236), mark67, mark236, template316, [
       (EN.Certificate.SharedKeys.v32300, maskMove510), (EN.Certificate.SharedKeys.v33478,
       maskMove1254)]⟩,
     ⟨(blockIndex 67), (blockIndex 237), mark67, mark237, template316, [
       (EN.Certificate.SharedKeys.v32307, maskMove510), (EN.Certificate.SharedKeys.v33486,
       maskMove1254)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12576
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12608


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 238), mark67, mark238, template316, [
      (EN.Certificate.SharedKeys.v32273, maskMove510), (EN.Certificate.SharedKeys.v33448,
      maskMove1254)]⟩,
     ⟨(blockIndex 67), (blockIndex 239), mark67, mark239, template316, [
       (EN.Certificate.SharedKeys.v32322, maskMove510), (EN.Certificate.SharedKeys.v33509,
       maskMove1254)]⟩,
     ⟨(blockIndex 67), (blockIndex 240), mark67, mark240, template316, [
       (EN.Certificate.SharedKeys.v32326, maskMove510), (EN.Certificate.SharedKeys.v33510,
       maskMove1254)]⟩,
     ⟨(blockIndex 67), (blockIndex 241), mark67, mark241, template316, [
       (EN.Certificate.SharedKeys.v32313, maskMove510), (EN.Certificate.SharedKeys.v33499,
       maskMove1254)]⟩,
     ⟨(blockIndex 67), (blockIndex 242), mark67, mark242, template316, [
       (EN.Certificate.SharedKeys.v32318, maskMove510), (EN.Certificate.SharedKeys.v33504,
       maskMove1254)]⟩,
     ⟨(blockIndex 67), (blockIndex 243), mark67, mark243, template317, [
       (EN.Certificate.SharedKeys.v32716, maskMove517), (EN.Certificate.SharedKeys.v33940,
       maskMove1260)]⟩,
     ⟨(blockIndex 67), (blockIndex 244), mark67, mark244, template317, [
       (EN.Certificate.SharedKeys.v32726, maskMove517), (EN.Certificate.SharedKeys.v33950,
       maskMove1260)]⟩,
     ⟨(blockIndex 67), (blockIndex 245), mark67, mark245, template317, [
       (EN.Certificate.SharedKeys.v32735, maskMove517), (EN.Certificate.SharedKeys.v33958,
       maskMove1260)]⟩,
     ⟨(blockIndex 67), (blockIndex 246), mark67, mark246, template317, [
       (EN.Certificate.SharedKeys.v32743, maskMove517), (EN.Certificate.SharedKeys.v33964,
       maskMove1260)]⟩,
     ⟨(blockIndex 67), (blockIndex 247), mark67, mark247, template317, [
       (EN.Certificate.SharedKeys.v32765, maskMove517), (EN.Certificate.SharedKeys.v33969,
       maskMove1260)]⟩,
     ⟨(blockIndex 67), (blockIndex 248), mark67, mark248, template317, [
       (EN.Certificate.SharedKeys.v32769, maskMove517), (EN.Certificate.SharedKeys.v33970,
       maskMove1260)]⟩,
     ⟨(blockIndex 67), (blockIndex 249), mark67, mark249, template317, [
       (EN.Certificate.SharedKeys.v32750, maskMove517), (EN.Certificate.SharedKeys.v33941,
       maskMove1261)]⟩,
     ⟨(blockIndex 67), (blockIndex 250), mark67, mark250, template317, [
       (EN.Certificate.SharedKeys.v32756, maskMove517), (EN.Certificate.SharedKeys.v33959,
       maskMove1261)]⟩,
     ⟨(blockIndex 67), (blockIndex 251), mark67, mark251, template317, [
       (EN.Certificate.SharedKeys.v32761, maskMove517), (EN.Certificate.SharedKeys.v33965,
       maskMove1261)]⟩,
     ⟨(blockIndex 67), (blockIndex 252), mark67, mark252, template318, [
       (EN.Certificate.SharedKeys.v32794, maskMove520), (EN.Certificate.SharedKeys.v33991,
       maskMove1263)]⟩,
     ⟨(blockIndex 67), (blockIndex 253), mark67, mark253, template318, [
       (EN.Certificate.SharedKeys.v32804, maskMove520), (EN.Certificate.SharedKeys.v34001,
       maskMove1263)]⟩,
     ⟨(blockIndex 67), (blockIndex 254), mark67, mark254, template318, [
       (EN.Certificate.SharedKeys.v32813, maskMove520), (EN.Certificate.SharedKeys.v34009,
       maskMove1263)]⟩,
     ⟨(blockIndex 67), (blockIndex 255), mark67, mark255, template318, [
       (EN.Certificate.SharedKeys.v32821, maskMove520), (EN.Certificate.SharedKeys.v34015,
       maskMove1263)]⟩,
     ⟨(blockIndex 67), (blockIndex 256), mark67, mark256, template318, [
       (EN.Certificate.SharedKeys.v32783, maskMove520), (EN.Certificate.SharedKeys.v33980,
       maskMove1263)]⟩,
     ⟨(blockIndex 67), (blockIndex 257), mark67, mark257, template318, [
       (EN.Certificate.SharedKeys.v32843, maskMove520), (EN.Certificate.SharedKeys.v34020,
       maskMove1263)]⟩,
     ⟨(blockIndex 67), (blockIndex 258), mark67, mark258, template318, [
       (EN.Certificate.SharedKeys.v32847, maskMove520), (EN.Certificate.SharedKeys.v34021,
       maskMove1263)]⟩,
     ⟨(blockIndex 67), (blockIndex 259), mark67, mark259, template318, [
       (EN.Certificate.SharedKeys.v32828, maskMove520), (EN.Certificate.SharedKeys.v33992,
       maskMove1264)]⟩,
     ⟨(blockIndex 67), (blockIndex 260), mark67, mark260, template318, [
       (EN.Certificate.SharedKeys.v32834, maskMove520), (EN.Certificate.SharedKeys.v34010,
       maskMove1264)]⟩,
     ⟨(blockIndex 67), (blockIndex 261), mark67, mark261, template318, [
       (EN.Certificate.SharedKeys.v32839, maskMove520), (EN.Certificate.SharedKeys.v34016,
       maskMove1264)]⟩,
     ⟨(blockIndex 67), (blockIndex 262), mark67, mark262, template319, [
       (EN.Certificate.SharedKeys.v33169, maskMove556), (EN.Certificate.SharedKeys.v34073,
       maskMove1324)]⟩,
     ⟨(blockIndex 67), (blockIndex 263), mark67, mark263, template319, [
       (EN.Certificate.SharedKeys.v33179, maskMove556), (EN.Certificate.SharedKeys.v34080,
       maskMove1324)]⟩,
     ⟨(blockIndex 67), (blockIndex 264), mark67, mark264, template319, [
       (EN.Certificate.SharedKeys.v33188, maskMove556), (EN.Certificate.SharedKeys.v34086,
       maskMove1324)]⟩,
     ⟨(blockIndex 67), (blockIndex 265), mark67, mark265, template319, [
       (EN.Certificate.SharedKeys.v33196, maskMove556), (EN.Certificate.SharedKeys.v34091,
       maskMove1324)]⟩,
     ⟨(blockIndex 67), (blockIndex 266), mark67, mark266, template319, [
       (EN.Certificate.SharedKeys.v33218, maskMove556), (EN.Certificate.SharedKeys.v34095,
       maskMove1324)]⟩,
     ⟨(blockIndex 67), (blockIndex 267), mark67, mark267, template319, [
       (EN.Certificate.SharedKeys.v33222, maskMove556), (EN.Certificate.SharedKeys.v34099,
       maskMove1324)]⟩,
     ⟨(blockIndex 67), (blockIndex 268), mark67, mark268, template319, [
       (EN.Certificate.SharedKeys.v33203, maskMove556), (EN.Certificate.SharedKeys.v34035,
       maskMove1324)]⟩,
     ⟨(blockIndex 67), (blockIndex 269), mark67, mark269, template319, [
       (EN.Certificate.SharedKeys.v33209, maskMove556), (EN.Certificate.SharedKeys.v34056,
       maskMove1324)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12608
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12640


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 270), mark67, mark270, template319, [
      (EN.Certificate.SharedKeys.v33214, maskMove556), (EN.Certificate.SharedKeys.v34065,
      maskMove1324)]⟩,
     ⟨(blockIndex 67), (blockIndex 271), mark67, mark271, template320, [
       (EN.Certificate.SharedKeys.v33247, maskMove558), (EN.Certificate.SharedKeys.v34164,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 272), mark67, mark272, template320, [
       (EN.Certificate.SharedKeys.v33257, maskMove558), (EN.Certificate.SharedKeys.v34171,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 273), mark67, mark273, template320, [
       (EN.Certificate.SharedKeys.v33266, maskMove558), (EN.Certificate.SharedKeys.v34177,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 274), mark67, mark274, template320, [
       (EN.Certificate.SharedKeys.v33274, maskMove558), (EN.Certificate.SharedKeys.v34182,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 275), mark67, mark275, template320, [
       (EN.Certificate.SharedKeys.v33236, maskMove558), (EN.Certificate.SharedKeys.v34114,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 276), mark67, mark276, template320, [
       (EN.Certificate.SharedKeys.v33296, maskMove558), (EN.Certificate.SharedKeys.v34186,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 277), mark67, mark277, template320, [
       (EN.Certificate.SharedKeys.v33300, maskMove558), (EN.Certificate.SharedKeys.v34190,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 278), mark67, mark278, template320, [
       (EN.Certificate.SharedKeys.v33281, maskMove558), (EN.Certificate.SharedKeys.v34126,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 279), mark67, mark279, template320, [
       (EN.Certificate.SharedKeys.v33287, maskMove558), (EN.Certificate.SharedKeys.v34147,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 280), mark67, mark280, template320, [
       (EN.Certificate.SharedKeys.v33292, maskMove558), (EN.Certificate.SharedKeys.v34156,
       maskMove1327)]⟩,
     ⟨(blockIndex 67), (blockIndex 281), mark67, mark281, template321, [
       (EN.Certificate.SharedKeys.v33840, maskMove566), (EN.Certificate.SharedKeys.v34255,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 282), mark67, mark282, template321, [
       (EN.Certificate.SharedKeys.v33850, maskMove566), (EN.Certificate.SharedKeys.v34262,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 283), mark67, mark283, template321, [
       (EN.Certificate.SharedKeys.v33858, maskMove566), (EN.Certificate.SharedKeys.v34268,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 284), mark67, mark284, template321, [
       (EN.Certificate.SharedKeys.v33864, maskMove566), (EN.Certificate.SharedKeys.v34273,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 285), mark67, mark285, template321, [
       (EN.Certificate.SharedKeys.v33868, maskMove566), (EN.Certificate.SharedKeys.v34277,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 286), mark67, mark286, template321, [
       (EN.Certificate.SharedKeys.v33872, maskMove566), (EN.Certificate.SharedKeys.v34281,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 287), mark67, mark287, template321, [
       (EN.Certificate.SharedKeys.v33840, maskMove567), (EN.Certificate.SharedKeys.v34205,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 288), mark67, mark288, template321, [
       (EN.Certificate.SharedKeys.v33850, maskMove567), (EN.Certificate.SharedKeys.v34217,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 289), mark67, mark289, template321, [
       (EN.Certificate.SharedKeys.v33858, maskMove567), (EN.Certificate.SharedKeys.v34238,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 290), mark67, mark290, template321, [
       (EN.Certificate.SharedKeys.v33864, maskMove567), (EN.Certificate.SharedKeys.v34247,
       maskMove1340)]⟩,
     ⟨(blockIndex 67), (blockIndex 291), mark67, mark291, template322, [
       (EN.Certificate.SharedKeys.v33895, maskMove569), (EN.Certificate.SharedKeys.v34360,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 292), mark67, mark292, template322, [
       (EN.Certificate.SharedKeys.v33905, maskMove569), (EN.Certificate.SharedKeys.v34367,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 293), mark67, mark293, template322, [
       (EN.Certificate.SharedKeys.v33913, maskMove569), (EN.Certificate.SharedKeys.v34373,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 294), mark67, mark294, template322, [
       (EN.Certificate.SharedKeys.v33919, maskMove569), (EN.Certificate.SharedKeys.v34378,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 295), mark67, mark295, template322, [
       (EN.Certificate.SharedKeys.v33883, maskMove569), (EN.Certificate.SharedKeys.v34297,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 296), mark67, mark296, template322, [
       (EN.Certificate.SharedKeys.v33923, maskMove569), (EN.Certificate.SharedKeys.v34382,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 297), mark67, mark297, template322, [
       (EN.Certificate.SharedKeys.v33927, maskMove569), (EN.Certificate.SharedKeys.v34386,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 298), mark67, mark298, template322, [
       (EN.Certificate.SharedKeys.v33895, maskMove570), (EN.Certificate.SharedKeys.v34310,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 299), mark67, mark299, template322, [
       (EN.Certificate.SharedKeys.v33905, maskMove570), (EN.Certificate.SharedKeys.v34322,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 300), mark67, mark300, template322, [
       (EN.Certificate.SharedKeys.v33913, maskMove570), (EN.Certificate.SharedKeys.v34343,
       maskMove1345)]⟩,
     ⟨(blockIndex 67), (blockIndex 301), mark67, mark301, template322, [
       (EN.Certificate.SharedKeys.v33919, maskMove570), (EN.Certificate.SharedKeys.v34352,
       maskMove1345)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12640
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12672


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 68), mark68, mark68, template298, [
      (EN.Certificate.SharedKeys.v19504, maskMove151), (EN.Certificate.SharedKeys.v23325,
      maskMove894)]⟩,
     ⟨(blockIndex 68), (blockIndex 69), mark68, mark69, template299, [
       (EN.Certificate.SharedKeys.v19670, maskMove153), (EN.Certificate.SharedKeys.v23378,
       maskMove896)]⟩,
     ⟨(blockIndex 68), (blockIndex 70), mark68, mark70, template299, [
       (EN.Certificate.SharedKeys.v19680, maskMove153), (EN.Certificate.SharedKeys.v23388,
       maskMove896)]⟩,
     ⟨(blockIndex 68), (blockIndex 71), mark68, mark71, template299, [
       (EN.Certificate.SharedKeys.v19697, maskMove153), (EN.Certificate.SharedKeys.v23396,
       maskMove896)]⟩,
     ⟨(blockIndex 68), (blockIndex 72), mark68, mark72, template299, [
       (EN.Certificate.SharedKeys.v19704, maskMove153), (EN.Certificate.SharedKeys.v23402,
       maskMove896)]⟩,
     ⟨(blockIndex 68), (blockIndex 73), mark68, mark73, template299, [
       (EN.Certificate.SharedKeys.v19689, maskMove153), (EN.Certificate.SharedKeys.v23389,
       maskMove897)]⟩,
     ⟨(blockIndex 68), (blockIndex 74), mark68, mark74, template299, [
       (EN.Certificate.SharedKeys.v19710, maskMove153), (EN.Certificate.SharedKeys.v23408,
       maskMove896)]⟩,
     ⟨(blockIndex 68), (blockIndex 75), mark68, mark75, template299, [
       (EN.Certificate.SharedKeys.v19722, maskMove153), (EN.Certificate.SharedKeys.v23416,
       maskMove896)]⟩,
     ⟨(blockIndex 68), (blockIndex 76), mark68, mark76, template299, [
       (EN.Certificate.SharedKeys.v19715, maskMove153), (EN.Certificate.SharedKeys.v23409,
       maskMove897)]⟩,
     ⟨(blockIndex 68), (blockIndex 77), mark68, mark77, template299, [
       (EN.Certificate.SharedKeys.v19724, maskMove153), (EN.Certificate.SharedKeys.v23418,
       maskMove896)]⟩,
     ⟨(blockIndex 68), (blockIndex 106), mark68, mark106, template300, [
       (EN.Certificate.SharedKeys.v24267, maskMove186), (EN.Certificate.SharedKeys.v27051,
       maskMove937)]⟩,
     ⟨(blockIndex 68), (blockIndex 107), mark68, mark107, template301, [
       (EN.Certificate.SharedKeys.v24371, maskMove188), (EN.Certificate.SharedKeys.v27129,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 108), mark68, mark108, template301, [
       (EN.Certificate.SharedKeys.v24379, maskMove188), (EN.Certificate.SharedKeys.v27150,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 109), mark68, mark109, template301, [
       (EN.Certificate.SharedKeys.v24388, maskMove188), (EN.Certificate.SharedKeys.v27159,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 110), mark68, mark110, template301, [
       (EN.Certificate.SharedKeys.v24394, maskMove188), (EN.Certificate.SharedKeys.v27167,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 111), mark68, mark111, template301, [
       (EN.Certificate.SharedKeys.v24388, maskMove189), (EN.Certificate.SharedKeys.v27140,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 112), mark68, mark112, template301, [
       (EN.Certificate.SharedKeys.v24399, maskMove188), (EN.Certificate.SharedKeys.v27185,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 113), mark68, mark113, template301, [
       (EN.Certificate.SharedKeys.v24404, maskMove188), (EN.Certificate.SharedKeys.v27189,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 114), mark68, mark114, template301, [
       (EN.Certificate.SharedKeys.v24404, maskMove189), (EN.Certificate.SharedKeys.v27174,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 115), mark68, mark115, template301, [
       (EN.Certificate.SharedKeys.v24410, maskMove188), (EN.Certificate.SharedKeys.v27194,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 116), mark68, mark116, template302, [
       (EN.Certificate.SharedKeys.v25798, maskMove240), (EN.Certificate.SharedKeys.v30529,
       maskMove985)]⟩,
     ⟨(blockIndex 68), (blockIndex 117), mark68, mark117, template302, [
       (EN.Certificate.SharedKeys.v25789, maskMove240), (EN.Certificate.SharedKeys.v30539,
       maskMove985)]⟩,
     ⟨(blockIndex 68), (blockIndex 118), mark68, mark118, template302, [
       (EN.Certificate.SharedKeys.v25806, maskMove240), (EN.Certificate.SharedKeys.v30548,
       maskMove985)]⟩,
     ⟨(blockIndex 68), (blockIndex 119), mark68, mark119, template302, [
       (EN.Certificate.SharedKeys.v25813, maskMove240), (EN.Certificate.SharedKeys.v30556,
       maskMove985)]⟩,
     ⟨(blockIndex 68), (blockIndex 120), mark68, mark120, template302, [
       (EN.Certificate.SharedKeys.v25819, maskMove240), (EN.Certificate.SharedKeys.v30563,
       maskMove985)]⟩,
     ⟨(blockIndex 68), (blockIndex 121), mark68, mark121, template302, [
       (EN.Certificate.SharedKeys.v25829, maskMove240), (EN.Certificate.SharedKeys.v30574,
       maskMove985)]⟩,
     ⟨(blockIndex 68), (blockIndex 122), mark68, mark122, template302, [
       (EN.Certificate.SharedKeys.v25824, maskMove240), (EN.Certificate.SharedKeys.v30578,
       maskMove985)]⟩,
     ⟨(blockIndex 68), (blockIndex 123), mark68, mark123, template302, [
       (EN.Certificate.SharedKeys.v25831, maskMove240), (EN.Certificate.SharedKeys.v30583,
       maskMove985)]⟩,
     ⟨(blockIndex 68), (blockIndex 124), mark68, mark124, template303, [
       (EN.Certificate.SharedKeys.v25929, maskMove242), (EN.Certificate.SharedKeys.v30596,
       maskMove988)]⟩,
     ⟨(blockIndex 68), (blockIndex 125), mark68, mark125, template303, [
       (EN.Certificate.SharedKeys.v25927, maskMove243), (EN.Certificate.SharedKeys.v30603,
       maskMove988)]⟩,
     ⟨(blockIndex 68), (blockIndex 126), mark68, mark126, template303, [
       (EN.Certificate.SharedKeys.v25936, maskMove243), (EN.Certificate.SharedKeys.v30609,
       maskMove988)]⟩,
     ⟨(blockIndex 68), (blockIndex 127), mark68, mark127, template303, [
       (EN.Certificate.SharedKeys.v25943, maskMove243), (EN.Certificate.SharedKeys.v30614,
       maskMove988)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12672
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12704


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 128), mark68, mark128, template303, [
      (EN.Certificate.SharedKeys.v25938, maskMove242), (EN.Certificate.SharedKeys.v30596,
      maskMove989)]⟩,
     ⟨(blockIndex 68), (blockIndex 129), mark68, mark129, template303, [
       (EN.Certificate.SharedKeys.v25947, maskMove243), (EN.Certificate.SharedKeys.v30621,
       maskMove988)]⟩,
     ⟨(blockIndex 68), (blockIndex 130), mark68, mark130, template303, [
       (EN.Certificate.SharedKeys.v25952, maskMove242), (EN.Certificate.SharedKeys.v30629,
       maskMove988)]⟩,
     ⟨(blockIndex 68), (blockIndex 131), mark68, mark131, template303, [
       (EN.Certificate.SharedKeys.v25950, maskMove243), (EN.Certificate.SharedKeys.v30621,
       maskMove989)]⟩,
     ⟨(blockIndex 68), (blockIndex 132), mark68, mark132, template303, [
       (EN.Certificate.SharedKeys.v25956, maskMove243), (EN.Certificate.SharedKeys.v30629,
       maskMove989)]⟩,
     ⟨(blockIndex 68), (blockIndex 133), mark68, mark133, template304, [
       (EN.Certificate.SharedKeys.v26661, maskMove253), (EN.Certificate.SharedKeys.v31028,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 134), mark68, mark134, template304, [
       (EN.Certificate.SharedKeys.v26671, maskMove253), (EN.Certificate.SharedKeys.v31039,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 135), mark68, mark135, template304, [
       (EN.Certificate.SharedKeys.v26680, maskMove253), (EN.Certificate.SharedKeys.v31049,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 136), mark68, mark136, template304, [
       (EN.Certificate.SharedKeys.v26688, maskMove253), (EN.Certificate.SharedKeys.v31058,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 137), mark68, mark137, template304, [
       (EN.Certificate.SharedKeys.v26695, maskMove253), (EN.Certificate.SharedKeys.v31073,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 138), mark68, mark138, template304, [
       (EN.Certificate.SharedKeys.v26706, maskMove253), (EN.Certificate.SharedKeys.v31084,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 139), mark68, mark139, template304, [
       (EN.Certificate.SharedKeys.v26701, maskMove253), (EN.Certificate.SharedKeys.v31066,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 140), mark68, mark140, template304, [
       (EN.Certificate.SharedKeys.v26713, maskMove253), (EN.Certificate.SharedKeys.v31088,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 141), mark68, mark141, template304, [
       (EN.Certificate.SharedKeys.v26716, maskMove253), (EN.Certificate.SharedKeys.v31093,
       maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 142), mark68, mark142, template305, [
       (EN.Certificate.SharedKeys.v26915, maskMove255), (EN.Certificate.SharedKeys.v31107,
       maskMove1003)]⟩,
     ⟨(blockIndex 68), (blockIndex 143), mark68, mark143, template305, [
       (EN.Certificate.SharedKeys.v26926, maskMove255), (EN.Certificate.SharedKeys.v31115,
       maskMove1003)]⟩,
     ⟨(blockIndex 68), (blockIndex 144), mark68, mark144, template305, [
       (EN.Certificate.SharedKeys.v26945, maskMove255), (EN.Certificate.SharedKeys.v31122,
       maskMove1003)]⟩,
     ⟨(blockIndex 68), (blockIndex 145), mark68, mark145, template305, [
       (EN.Certificate.SharedKeys.v26953, maskMove255), (EN.Certificate.SharedKeys.v31128,
       maskMove1003)]⟩,
     ⟨(blockIndex 68), (blockIndex 146), mark68, mark146, template305, [
       (EN.Certificate.SharedKeys.v26936, maskMove255), (EN.Certificate.SharedKeys.v31107,
       maskMove1004)]⟩,
     ⟨(blockIndex 68), (blockIndex 147), mark68, mark147, template305, [
       (EN.Certificate.SharedKeys.v26960, maskMove255), (EN.Certificate.SharedKeys.v31140,
       maskMove1003)]⟩,
     ⟨(blockIndex 68), (blockIndex 148), mark68, mark148, template305, [
       (EN.Certificate.SharedKeys.v26971, maskMove255), (EN.Certificate.SharedKeys.v31148,
       maskMove1003)]⟩,
     ⟨(blockIndex 68), (blockIndex 149), mark68, mark149, template305, [
       (EN.Certificate.SharedKeys.v26966, maskMove255), (EN.Certificate.SharedKeys.v31133,
       maskMove1003)]⟩,
     ⟨(blockIndex 68), (blockIndex 150), mark68, mark150, template305, [
       (EN.Certificate.SharedKeys.v26978, maskMove255), (EN.Certificate.SharedKeys.v31140,
       maskMove1004)]⟩,
     ⟨(blockIndex 68), (blockIndex 151), mark68, mark151, template305, [
       (EN.Certificate.SharedKeys.v26981, maskMove255), (EN.Certificate.SharedKeys.v31148,
       maskMove1004)]⟩,
     ⟨(blockIndex 68), (blockIndex 152), mark68, mark152, template306, [
       (EN.Certificate.SharedKeys.v06453, maskMove19)]⟩,
     ⟨(blockIndex 68), (blockIndex 153), mark68, mark153, template307, [
       (EN.Certificate.SharedKeys.v24719, maskMove339), (EN.Certificate.SharedKeys.v28487,
       maskMove1085)]⟩,
     ⟨(blockIndex 68), (blockIndex 154), mark68, mark154, template306, [
       (EN.Certificate.SharedKeys.v06502, maskMove19)]⟩,
     ⟨(blockIndex 68), (blockIndex 155), mark68, mark155, template307, [
       (EN.Certificate.SharedKeys.v24749, maskMove339), (EN.Certificate.SharedKeys.v28496,
       maskMove1085)]⟩,
     ⟨(blockIndex 68), (blockIndex 156), mark68, mark156, template306, [
       (EN.Certificate.SharedKeys.v06544, maskMove19)]⟩,
     ⟨(blockIndex 68), (blockIndex 157), mark68, mark157, template307, [
       (EN.Certificate.SharedKeys.v24752, maskMove339), (EN.Certificate.SharedKeys.v28511,
       maskMove1085)]⟩,
     ⟨(blockIndex 68), (blockIndex 158), mark68, mark158, template306, [
       (EN.Certificate.SharedKeys.v06579, maskMove19)]⟩,
     ⟨(blockIndex 68), (blockIndex 159), mark68, mark159, template307, [
       (EN.Certificate.SharedKeys.v24745, maskMove339), (EN.Certificate.SharedKeys.v28504,
       maskMove1085)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12704
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12736


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 160), mark68, mark160, template306, [
      (EN.Certificate.SharedKeys.v06607, maskMove19)]⟩,
     ⟨(blockIndex 68), (blockIndex 161), mark68, mark161, template307, [
       (EN.Certificate.SharedKeys.v24727, maskMove339), (EN.Certificate.SharedKeys.v28522,
       maskMove1085)]⟩,
     ⟨(blockIndex 68), (blockIndex 162), mark68, mark162, template306, [
       (EN.Certificate.SharedKeys.v06642, maskMove19)]⟩,
     ⟨(blockIndex 68), (blockIndex 163), mark68, mark163, template307, [
       (EN.Certificate.SharedKeys.v24740, maskMove339), (EN.Certificate.SharedKeys.v28526,
       maskMove1085)]⟩,
     ⟨(blockIndex 68), (blockIndex 164), mark68, mark164, template307, [
       (EN.Certificate.SharedKeys.v24754, maskMove339), (EN.Certificate.SharedKeys.v28531,
       maskMove1085)]⟩,
     ⟨(blockIndex 68), (blockIndex 165), mark68, mark165, template308, [
       (EN.Certificate.SharedKeys.v25200, maskMove342), (EN.Certificate.SharedKeys.v28598,
       maskMove1087)]⟩,
     ⟨(blockIndex 68), (blockIndex 166), mark68, mark166, template308, [
       (EN.Certificate.SharedKeys.v25216, maskMove342), (EN.Certificate.SharedKeys.v28617,
       maskMove1087)]⟩,
     ⟨(blockIndex 68), (blockIndex 167), mark68, mark167, template308, [
       (EN.Certificate.SharedKeys.v25222, maskMove342), (EN.Certificate.SharedKeys.v28632,
       maskMove1087)]⟩,
     ⟨(blockIndex 68), (blockIndex 168), mark68, mark168, template308, [
       (EN.Certificate.SharedKeys.v25209, maskMove342), (EN.Certificate.SharedKeys.v28625,
       maskMove1087)]⟩,
     ⟨(blockIndex 68), (blockIndex 169), mark68, mark169, template308, [
       (EN.Certificate.SharedKeys.v25209, maskMove343), (EN.Certificate.SharedKeys.v28608,
       maskMove1087)]⟩,
     ⟨(blockIndex 68), (blockIndex 170), mark68, mark170, template308, [
       (EN.Certificate.SharedKeys.v25227, maskMove342), (EN.Certificate.SharedKeys.v28643,
       maskMove1087)]⟩,
     ⟨(blockIndex 68), (blockIndex 171), mark68, mark171, template308, [
       (EN.Certificate.SharedKeys.v25234, maskMove342), (EN.Certificate.SharedKeys.v28647,
       maskMove1087)]⟩,
     ⟨(blockIndex 68), (blockIndex 172), mark68, mark172, template308, [
       (EN.Certificate.SharedKeys.v25236, maskMove342), (EN.Certificate.SharedKeys.v28652,
       maskMove1087)]⟩,
     ⟨(blockIndex 68), (blockIndex 173), mark68, mark173, template309, [
       (EN.Certificate.SharedKeys.v24939, maskMove354), (EN.Certificate.SharedKeys.v29147,
       maskMove1094)]⟩,
     ⟨(blockIndex 68), (blockIndex 174), mark68, mark174, template309, [
       (EN.Certificate.SharedKeys.v24974, maskMove354), (EN.Certificate.SharedKeys.v29157,
       maskMove1094)]⟩,
     ⟨(blockIndex 68), (blockIndex 175), mark68, mark175, template309, [
       (EN.Certificate.SharedKeys.v24981, maskMove354), (EN.Certificate.SharedKeys.v29174,
       maskMove1094)]⟩,
     ⟨(blockIndex 68), (blockIndex 176), mark68, mark176, template309, [
       (EN.Certificate.SharedKeys.v24978, maskMove354), (EN.Certificate.SharedKeys.v29166,
       maskMove1094)]⟩,
     ⟨(blockIndex 68), (blockIndex 177), mark68, mark177, template309, [
       (EN.Certificate.SharedKeys.v24948, maskMove354), (EN.Certificate.SharedKeys.v29192,
       maskMove1094)]⟩,
     ⟨(blockIndex 68), (blockIndex 178), mark68, mark178, template309, [
       (EN.Certificate.SharedKeys.v24969, maskMove354), (EN.Certificate.SharedKeys.v29196,
       maskMove1094)]⟩,
     ⟨(blockIndex 68), (blockIndex 179), mark68, mark179, template309, [
       (EN.Certificate.SharedKeys.v24956, maskMove354), (EN.Certificate.SharedKeys.v29181,
       maskMove1094)]⟩,
     ⟨(blockIndex 68), (blockIndex 180), mark68, mark180, template309, [
       (EN.Certificate.SharedKeys.v24984, maskMove354), (EN.Certificate.SharedKeys.v29201,
       maskMove1094)]⟩,
     ⟨(blockIndex 68), (blockIndex 181), mark68, mark181, template310, [
       (EN.Certificate.SharedKeys.v25397, maskMove360), (EN.Certificate.SharedKeys.v29280,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 182), mark68, mark182, template310, [
       (EN.Certificate.SharedKeys.v25415, maskMove359), (EN.Certificate.SharedKeys.v29301,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 183), mark68, mark183, template310, [
       (EN.Certificate.SharedKeys.v25425, maskMove359), (EN.Certificate.SharedKeys.v29318,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 184), mark68, mark184, template310, [
       (EN.Certificate.SharedKeys.v25421, maskMove359), (EN.Certificate.SharedKeys.v29310,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 185), mark68, mark185, template310, [
       (EN.Certificate.SharedKeys.v25407, maskMove359), (EN.Certificate.SharedKeys.v29291,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 186), mark68, mark186, template310, [
       (EN.Certificate.SharedKeys.v25406, maskMove360), (EN.Certificate.SharedKeys.v29336,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 187), mark68, mark187, template310, [
       (EN.Certificate.SharedKeys.v25424, maskMove360), (EN.Certificate.SharedKeys.v29340,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 188), mark68, mark188, template310, [
       (EN.Certificate.SharedKeys.v25414, maskMove360), (EN.Certificate.SharedKeys.v29325,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 189), mark68, mark189, template310, [
       (EN.Certificate.SharedKeys.v25427, maskMove359), (EN.Certificate.SharedKeys.v29345,
       maskMove1096)]⟩,
     ⟨(blockIndex 68), (blockIndex 190), mark68, mark190, template311, [
       (EN.Certificate.SharedKeys.v27734, maskMove387), (EN.Certificate.SharedKeys.v31417,
       maskMove1134)]⟩,
     ⟨(blockIndex 68), (blockIndex 191), mark68, mark191, template311, [
       (EN.Certificate.SharedKeys.v27746, maskMove388), (EN.Certificate.SharedKeys.v31427,
       maskMove1134)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12736
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12768


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 192), mark68, mark192, template311, [
      (EN.Certificate.SharedKeys.v27754, maskMove387), (EN.Certificate.SharedKeys.v31444,
      maskMove1134)]⟩,
     ⟨(blockIndex 68), (blockIndex 193), mark68, mark193, template311, [
       (EN.Certificate.SharedKeys.v27751, maskMove387), (EN.Certificate.SharedKeys.v31436,
       maskMove1134)]⟩,
     ⟨(blockIndex 68), (blockIndex 194), mark68, mark194, template311, [
       (EN.Certificate.SharedKeys.v27732, maskMove388), (EN.Certificate.SharedKeys.v31451,
       maskMove1134)]⟩,
     ⟨(blockIndex 68), (blockIndex 195), mark68, mark195, template311, [
       (EN.Certificate.SharedKeys.v27740, maskMove388), (EN.Certificate.SharedKeys.v31462,
       maskMove1134)]⟩,
     ⟨(blockIndex 68), (blockIndex 196), mark68, mark196, template311, [
       (EN.Certificate.SharedKeys.v27749, maskMove388), (EN.Certificate.SharedKeys.v31466,
       maskMove1134)]⟩,
     ⟨(blockIndex 68), (blockIndex 197), mark68, mark197, template311, [
       (EN.Certificate.SharedKeys.v27755, maskMove388), (EN.Certificate.SharedKeys.v31471,
       maskMove1134)]⟩,
     ⟨(blockIndex 68), (blockIndex 198), mark68, mark198, template312, [
       (EN.Certificate.SharedKeys.v28377, maskMove390), (EN.Certificate.SharedKeys.v31484,
       maskMove1137)]⟩,
     ⟨(blockIndex 68), (blockIndex 199), mark68, mark199, template312, [
       (EN.Certificate.SharedKeys.v28396, maskMove390), (EN.Certificate.SharedKeys.v31490,
       maskMove1137)]⟩,
     ⟨(blockIndex 68), (blockIndex 200), mark68, mark200, template312, [
       (EN.Certificate.SharedKeys.v28411, maskMove390), (EN.Certificate.SharedKeys.v31499,
       maskMove1138)]⟩,
     ⟨(blockIndex 68), (blockIndex 201), mark68, mark201, template312, [
       (EN.Certificate.SharedKeys.v28404, maskMove390), (EN.Certificate.SharedKeys.v31499,
       maskMove1137)]⟩,
     ⟨(blockIndex 68), (blockIndex 202), mark68, mark202, template312, [
       (EN.Certificate.SharedKeys.v28387, maskMove390), (EN.Certificate.SharedKeys.v31484,
       maskMove1138)]⟩,
     ⟨(blockIndex 68), (blockIndex 203), mark68, mark203, template312, [
       (EN.Certificate.SharedKeys.v28417, maskMove390), (EN.Certificate.SharedKeys.v31506,
       maskMove1137)]⟩,
     ⟨(blockIndex 68), (blockIndex 204), mark68, mark204, template312, [
       (EN.Certificate.SharedKeys.v28426, maskMove390), (EN.Certificate.SharedKeys.v31514,
       maskMove1137)]⟩,
     ⟨(blockIndex 68), (blockIndex 205), mark68, mark205, template312, [
       (EN.Certificate.SharedKeys.v28429, maskMove390), (EN.Certificate.SharedKeys.v31506,
       maskMove1138)]⟩,
     ⟨(blockIndex 68), (blockIndex 206), mark68, mark206, template312, [
       (EN.Certificate.SharedKeys.v28431, maskMove390), (EN.Certificate.SharedKeys.v31514,
       maskMove1138)]⟩,
     ⟨(blockIndex 68), (blockIndex 207), mark68, mark207, template313, [
       (EN.Certificate.SharedKeys.v27877, maskMove403), (EN.Certificate.SharedKeys.v31780,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 208), mark68, mark208, template313, [
       (EN.Certificate.SharedKeys.v27917, maskMove403), (EN.Certificate.SharedKeys.v31791,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 209), mark68, mark209, template313, [
       (EN.Certificate.SharedKeys.v27926, maskMove403), (EN.Certificate.SharedKeys.v31810,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 210), mark68, mark210, template313, [
       (EN.Certificate.SharedKeys.v27922, maskMove403), (EN.Certificate.SharedKeys.v31801,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 211), mark68, mark211, template313, [
       (EN.Certificate.SharedKeys.v27887, maskMove403), (EN.Certificate.SharedKeys.v31825,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 212), mark68, mark212, template313, [
       (EN.Certificate.SharedKeys.v27911, maskMove403), (EN.Certificate.SharedKeys.v31836,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 213), mark68, mark213, template313, [
       (EN.Certificate.SharedKeys.v27896, maskMove403), (EN.Certificate.SharedKeys.v31818,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 214), mark68, mark214, template313, [
       (EN.Certificate.SharedKeys.v27929, maskMove403), (EN.Certificate.SharedKeys.v31840,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 215), mark68, mark215, template313, [
       (EN.Certificate.SharedKeys.v27932, maskMove403), (EN.Certificate.SharedKeys.v31845,
       maskMove1149)]⟩,
     ⟨(blockIndex 68), (blockIndex 216), mark68, mark216, template314, [
       (EN.Certificate.SharedKeys.v29045, maskMove406), (EN.Certificate.SharedKeys.v31859,
       maskMove1152)]⟩,
     ⟨(blockIndex 68), (blockIndex 217), mark68, mark217, template314, [
       (EN.Certificate.SharedKeys.v29065, maskMove405), (EN.Certificate.SharedKeys.v31866,
       maskMove1152)]⟩,
     ⟨(blockIndex 68), (blockIndex 218), mark68, mark218, template314, [
       (EN.Certificate.SharedKeys.v29077, maskMove405), (EN.Certificate.SharedKeys.v31876,
       maskMove1153)]⟩,
     ⟨(blockIndex 68), (blockIndex 219), mark68, mark219, template314, [
       (EN.Certificate.SharedKeys.v29072, maskMove405), (EN.Certificate.SharedKeys.v31876,
       maskMove1152)]⟩,
     ⟨(blockIndex 68), (blockIndex 220), mark68, mark220, template314, [
       (EN.Certificate.SharedKeys.v29056, maskMove405), (EN.Certificate.SharedKeys.v31859,
       maskMove1153)]⟩,
     ⟨(blockIndex 68), (blockIndex 221), mark68, mark221, template314, [
       (EN.Certificate.SharedKeys.v29055, maskMove406), (EN.Certificate.SharedKeys.v31888,
       maskMove1152)]⟩,
     ⟨(blockIndex 68), (blockIndex 222), mark68, mark222, template314, [
       (EN.Certificate.SharedKeys.v29076, maskMove406), (EN.Certificate.SharedKeys.v31896,
       maskMove1152)]⟩,
     ⟨(blockIndex 68), (blockIndex 223), mark68, mark223, template314, [
       (EN.Certificate.SharedKeys.v29064, maskMove406), (EN.Certificate.SharedKeys.v31881,
       maskMove1152)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12768
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1280


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 218), mark7, mark218, template86, [
      (EN.Certificate.SharedKeys.v18795, maskMove373), (EN.Certificate.SharedKeys.v20610,
      maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 219), mark7, mark219, template86, [
       (EN.Certificate.SharedKeys.v18794, maskMove373), (EN.Certificate.SharedKeys.v20611,
       maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 220), mark7, mark220, template86, [
       (EN.Certificate.SharedKeys.v18792, maskMove373), (EN.Certificate.SharedKeys.v20599,
       maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 221), mark7, mark221, template86, [
       (EN.Certificate.SharedKeys.v18798, maskMove373), (EN.Certificate.SharedKeys.v20615,
       maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 222), mark7, mark222, template86, [
       (EN.Certificate.SharedKeys.v18799, maskMove373), (EN.Certificate.SharedKeys.v20616,
       maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 223), mark7, mark223, template86, [
       (EN.Certificate.SharedKeys.v18797, maskMove373), (EN.Certificate.SharedKeys.v20612,
       maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 224), mark7, mark224, template86, [
       (EN.Certificate.SharedKeys.v18800, maskMove373), (EN.Certificate.SharedKeys.v20613,
       maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 225), mark7, mark225, template86, [
       (EN.Certificate.SharedKeys.v18801, maskMove373), (EN.Certificate.SharedKeys.v20614,
       maskMove1114)]⟩,
     ⟨(blockIndex 7), (blockIndex 262), mark7, mark262, template87, [
       (EN.Certificate.SharedKeys.v19259, maskMove523), (EN.Certificate.SharedKeys.v20690,
       maskMove1266)]⟩,
     ⟨(blockIndex 7), (blockIndex 263), mark7, mark263, template87, [
       (EN.Certificate.SharedKeys.v19260, maskMove523), (EN.Certificate.SharedKeys.v20691,
       maskMove1266)]⟩,
     ⟨(blockIndex 7), (blockIndex 265), mark7, mark265, template87, [
       (EN.Certificate.SharedKeys.v19261, maskMove523), (EN.Certificate.SharedKeys.v20692,
       maskMove1266)]⟩,
     ⟨(blockIndex 7), (blockIndex 266), mark7, mark266, template87, [
       (EN.Certificate.SharedKeys.v19265, maskMove523), (EN.Certificate.SharedKeys.v20695,
       maskMove1266)]⟩,
     ⟨(blockIndex 7), (blockIndex 268), mark7, mark268, template87, [
       (EN.Certificate.SharedKeys.v19263, maskMove523), (EN.Certificate.SharedKeys.v20693,
       maskMove1266)]⟩,
     ⟨(blockIndex 7), (blockIndex 270), mark7, mark270, template87, [
       (EN.Certificate.SharedKeys.v19264, maskMove523), (EN.Certificate.SharedKeys.v20694,
       maskMove1266)]⟩,
     ⟨(blockIndex 7), (blockIndex 271), mark7, mark271, template88, [
       (EN.Certificate.SharedKeys.v19301, maskMove525), (EN.Certificate.SharedKeys.v20727,
       maskMove1269)]⟩,
     ⟨(blockIndex 7), (blockIndex 272), mark7, mark272, template88, [
       (EN.Certificate.SharedKeys.v19302, maskMove525), (EN.Certificate.SharedKeys.v20728,
       maskMove1269)]⟩,
     ⟨(blockIndex 7), (blockIndex 274), mark7, mark274, template88, [
       (EN.Certificate.SharedKeys.v19303, maskMove525), (EN.Certificate.SharedKeys.v20729,
       maskMove1269)]⟩,
     ⟨(blockIndex 7), (blockIndex 275), mark7, mark275, template88, [
       (EN.Certificate.SharedKeys.v19294, maskMove525), (EN.Certificate.SharedKeys.v20721,
       maskMove1269)]⟩,
     ⟨(blockIndex 7), (blockIndex 276), mark7, mark276, template88, [
       (EN.Certificate.SharedKeys.v19307, maskMove525), (EN.Certificate.SharedKeys.v20732,
       maskMove1269)]⟩,
     ⟨(blockIndex 7), (blockIndex 278), mark7, mark278, template88, [
       (EN.Certificate.SharedKeys.v19305, maskMove525), (EN.Certificate.SharedKeys.v20730,
       maskMove1269)]⟩,
     ⟨(blockIndex 7), (blockIndex 280), mark7, mark280, template88, [
       (EN.Certificate.SharedKeys.v19306, maskMove525), (EN.Certificate.SharedKeys.v20731,
       maskMove1269)]⟩,
     ⟨(blockIndex 7), (blockIndex 281), mark7, mark281, template89, [
       (EN.Certificate.SharedKeys.v19802, maskMove536), (EN.Certificate.SharedKeys.v20757,
       maskMove1286)]⟩,
     ⟨(blockIndex 7), (blockIndex 282), mark7, mark282, template89, [
       (EN.Certificate.SharedKeys.v19803, maskMove536), (EN.Certificate.SharedKeys.v20758,
       maskMove1286)]⟩,
     ⟨(blockIndex 7), (blockIndex 284), mark7, mark284, template89, [
       (EN.Certificate.SharedKeys.v19804, maskMove536), (EN.Certificate.SharedKeys.v20759,
       maskMove1286)]⟩,
     ⟨(blockIndex 7), (blockIndex 285), mark7, mark285, template89, [
       (EN.Certificate.SharedKeys.v19809, maskMove536), (EN.Certificate.SharedKeys.v20763,
       maskMove1286)]⟩,
     ⟨(blockIndex 7), (blockIndex 287), mark7, mark287, template89, [
       (EN.Certificate.SharedKeys.v19806, maskMove536), (EN.Certificate.SharedKeys.v20760,
       maskMove1286)]⟩,
     ⟨(blockIndex 7), (blockIndex 288), mark7, mark288, template89, [
       (EN.Certificate.SharedKeys.v19807, maskMove536), (EN.Certificate.SharedKeys.v20761,
       maskMove1286)]⟩,
     ⟨(blockIndex 7), (blockIndex 290), mark7, mark290, template89, [
       (EN.Certificate.SharedKeys.v19808, maskMove536), (EN.Certificate.SharedKeys.v20762,
       maskMove1286)]⟩,
     ⟨(blockIndex 7), (blockIndex 291), mark7, mark291, template90, [
       (EN.Certificate.SharedKeys.v19853, maskMove538), (EN.Certificate.SharedKeys.v20784,
       maskMove1292)]⟩,
     ⟨(blockIndex 7), (blockIndex 292), mark7, mark292, template90, [
       (EN.Certificate.SharedKeys.v19854, maskMove538), (EN.Certificate.SharedKeys.v20785,
       maskMove1292)]⟩,
     ⟨(blockIndex 7), (blockIndex 294), mark7, mark294, template90, [
       (EN.Certificate.SharedKeys.v19855, maskMove538), (EN.Certificate.SharedKeys.v20786,
       maskMove1292)]⟩,
     ⟨(blockIndex 7), (blockIndex 295), mark7, mark295, template90, [
       (EN.Certificate.SharedKeys.v19845, maskMove538), (EN.Certificate.SharedKeys.v20780,
       maskMove1292)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1280
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12800


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 224), mark68, mark224, template314, [
      (EN.Certificate.SharedKeys.v29079, maskMove406), (EN.Certificate.SharedKeys.v31888,
      maskMove1153)]⟩,
     ⟨(blockIndex 68), (blockIndex 225), mark68, mark225, template314, [
       (EN.Certificate.SharedKeys.v29081, maskMove405), (EN.Certificate.SharedKeys.v31896,
       maskMove1153)]⟩,
     ⟨(blockIndex 68), (blockIndex 226), mark68, mark226, template315, [
       (EN.Certificate.SharedKeys.v32219, maskMove507), (EN.Certificate.SharedKeys.v33384,
       maskMove1252)]⟩,
     ⟨(blockIndex 68), (blockIndex 227), mark68, mark227, template315, [
       (EN.Certificate.SharedKeys.v32228, maskMove507), (EN.Certificate.SharedKeys.v33394,
       maskMove1252)]⟩,
     ⟨(blockIndex 68), (blockIndex 228), mark68, mark228, template315, [
       (EN.Certificate.SharedKeys.v32236, maskMove507), (EN.Certificate.SharedKeys.v33403,
       maskMove1252)]⟩,
     ⟨(blockIndex 68), (blockIndex 229), mark68, mark229, template315, [
       (EN.Certificate.SharedKeys.v32243, maskMove507), (EN.Certificate.SharedKeys.v33411,
       maskMove1252)]⟩,
     ⟨(blockIndex 68), (blockIndex 230), mark68, mark230, template315, [
       (EN.Certificate.SharedKeys.v32258, maskMove507), (EN.Certificate.SharedKeys.v33436,
       maskMove1252)]⟩,
     ⟨(blockIndex 68), (blockIndex 231), mark68, mark231, template315, [
       (EN.Certificate.SharedKeys.v32263, maskMove507), (EN.Certificate.SharedKeys.v33438,
       maskMove1252)]⟩,
     ⟨(blockIndex 68), (blockIndex 232), mark68, mark232, template315, [
       (EN.Certificate.SharedKeys.v32249, maskMove507), (EN.Certificate.SharedKeys.v33424,
       maskMove1252)]⟩,
     ⟨(blockIndex 68), (blockIndex 233), mark68, mark233, template315, [
       (EN.Certificate.SharedKeys.v32254, maskMove507), (EN.Certificate.SharedKeys.v33429,
       maskMove1252)]⟩,
     ⟨(blockIndex 68), (blockIndex 234), mark68, mark234, template316, [
       (EN.Certificate.SharedKeys.v32285, maskMove510), (EN.Certificate.SharedKeys.v33462,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 235), mark68, mark235, template316, [
       (EN.Certificate.SharedKeys.v32294, maskMove510), (EN.Certificate.SharedKeys.v33472,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 236), mark68, mark236, template316, [
       (EN.Certificate.SharedKeys.v32302, maskMove510), (EN.Certificate.SharedKeys.v33481,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 237), mark68, mark237, template316, [
       (EN.Certificate.SharedKeys.v32309, maskMove510), (EN.Certificate.SharedKeys.v33489,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 238), mark68, mark238, template316, [
       (EN.Certificate.SharedKeys.v32275, maskMove510), (EN.Certificate.SharedKeys.v33451,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 239), mark68, mark239, template316, [
       (EN.Certificate.SharedKeys.v32324, maskMove510), (EN.Certificate.SharedKeys.v33514,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 240), mark68, mark240, template316, [
       (EN.Certificate.SharedKeys.v32329, maskMove510), (EN.Certificate.SharedKeys.v33516,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 241), mark68, mark241, template316, [
       (EN.Certificate.SharedKeys.v32315, maskMove510), (EN.Certificate.SharedKeys.v33502,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 242), mark68, mark242, template316, [
       (EN.Certificate.SharedKeys.v32320, maskMove510), (EN.Certificate.SharedKeys.v33507,
       maskMove1254)]⟩,
     ⟨(blockIndex 68), (blockIndex 243), mark68, mark243, template317, [
       (EN.Certificate.SharedKeys.v32718, maskMove517), (EN.Certificate.SharedKeys.v33943,
       maskMove1260)]⟩,
     ⟨(blockIndex 68), (blockIndex 244), mark68, mark244, template317, [
       (EN.Certificate.SharedKeys.v32728, maskMove517), (EN.Certificate.SharedKeys.v33953,
       maskMove1260)]⟩,
     ⟨(blockIndex 68), (blockIndex 245), mark68, mark245, template317, [
       (EN.Certificate.SharedKeys.v32737, maskMove517), (EN.Certificate.SharedKeys.v33961,
       maskMove1260)]⟩,
     ⟨(blockIndex 68), (blockIndex 246), mark68, mark246, template317, [
       (EN.Certificate.SharedKeys.v32745, maskMove517), (EN.Certificate.SharedKeys.v33967,
       maskMove1260)]⟩,
     ⟨(blockIndex 68), (blockIndex 247), mark68, mark247, template317, [
       (EN.Certificate.SharedKeys.v32767, maskMove517), (EN.Certificate.SharedKeys.v33971,
       maskMove1261)]⟩,
     ⟨(blockIndex 68), (blockIndex 248), mark68, mark248, template317, [
       (EN.Certificate.SharedKeys.v32772, maskMove517), (EN.Certificate.SharedKeys.v33973,
       maskMove1260)]⟩,
     ⟨(blockIndex 68), (blockIndex 249), mark68, mark249, template317, [
       (EN.Certificate.SharedKeys.v32752, maskMove517), (EN.Certificate.SharedKeys.v33943,
       maskMove1261)]⟩,
     ⟨(blockIndex 68), (blockIndex 250), mark68, mark250, template317, [
       (EN.Certificate.SharedKeys.v32758, maskMove517), (EN.Certificate.SharedKeys.v33961,
       maskMove1261)]⟩,
     ⟨(blockIndex 68), (blockIndex 251), mark68, mark251, template317, [
       (EN.Certificate.SharedKeys.v32763, maskMove517), (EN.Certificate.SharedKeys.v33967,
       maskMove1261)]⟩,
     ⟨(blockIndex 68), (blockIndex 252), mark68, mark252, template318, [
       (EN.Certificate.SharedKeys.v32796, maskMove520), (EN.Certificate.SharedKeys.v33994,
       maskMove1263)]⟩,
     ⟨(blockIndex 68), (blockIndex 253), mark68, mark253, template318, [
       (EN.Certificate.SharedKeys.v32806, maskMove520), (EN.Certificate.SharedKeys.v34004,
       maskMove1263)]⟩,
     ⟨(blockIndex 68), (blockIndex 254), mark68, mark254, template318, [
       (EN.Certificate.SharedKeys.v32815, maskMove520), (EN.Certificate.SharedKeys.v34012,
       maskMove1263)]⟩,
     ⟨(blockIndex 68), (blockIndex 255), mark68, mark255, template318, [
       (EN.Certificate.SharedKeys.v32823, maskMove520), (EN.Certificate.SharedKeys.v34018,
       maskMove1263)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12800
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12832


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 256), mark68, mark256, template318, [
      (EN.Certificate.SharedKeys.v32785, maskMove520), (EN.Certificate.SharedKeys.v33982,
      maskMove1263)]⟩,
     ⟨(blockIndex 68), (blockIndex 257), mark68, mark257, template318, [
       (EN.Certificate.SharedKeys.v32845, maskMove520), (EN.Certificate.SharedKeys.v34022,
       maskMove1264)]⟩,
     ⟨(blockIndex 68), (blockIndex 258), mark68, mark258, template318, [
       (EN.Certificate.SharedKeys.v32850, maskMove520), (EN.Certificate.SharedKeys.v34024,
       maskMove1263)]⟩,
     ⟨(blockIndex 68), (blockIndex 259), mark68, mark259, template318, [
       (EN.Certificate.SharedKeys.v32830, maskMove520), (EN.Certificate.SharedKeys.v33994,
       maskMove1264)]⟩,
     ⟨(blockIndex 68), (blockIndex 260), mark68, mark260, template318, [
       (EN.Certificate.SharedKeys.v32836, maskMove520), (EN.Certificate.SharedKeys.v34012,
       maskMove1264)]⟩,
     ⟨(blockIndex 68), (blockIndex 261), mark68, mark261, template318, [
       (EN.Certificate.SharedKeys.v32841, maskMove520), (EN.Certificate.SharedKeys.v34018,
       maskMove1264)]⟩,
     ⟨(blockIndex 68), (blockIndex 262), mark68, mark262, template319, [
       (EN.Certificate.SharedKeys.v33171, maskMove556), (EN.Certificate.SharedKeys.v34075,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 263), mark68, mark263, template319, [
       (EN.Certificate.SharedKeys.v33181, maskMove556), (EN.Certificate.SharedKeys.v34082,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 264), mark68, mark264, template319, [
       (EN.Certificate.SharedKeys.v33190, maskMove556), (EN.Certificate.SharedKeys.v34088,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 265), mark68, mark265, template319, [
       (EN.Certificate.SharedKeys.v33198, maskMove556), (EN.Certificate.SharedKeys.v34093,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 266), mark68, mark266, template319, [
       (EN.Certificate.SharedKeys.v33220, maskMove556), (EN.Certificate.SharedKeys.v34097,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 267), mark68, mark267, template319, [
       (EN.Certificate.SharedKeys.v33225, maskMove556), (EN.Certificate.SharedKeys.v34102,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 268), mark68, mark268, template319, [
       (EN.Certificate.SharedKeys.v33205, maskMove556), (EN.Certificate.SharedKeys.v34037,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 269), mark68, mark269, template319, [
       (EN.Certificate.SharedKeys.v33211, maskMove556), (EN.Certificate.SharedKeys.v34058,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 270), mark68, mark270, template319, [
       (EN.Certificate.SharedKeys.v33216, maskMove556), (EN.Certificate.SharedKeys.v34067,
       maskMove1324)]⟩,
     ⟨(blockIndex 68), (blockIndex 271), mark68, mark271, template320, [
       (EN.Certificate.SharedKeys.v33249, maskMove558), (EN.Certificate.SharedKeys.v34166,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 272), mark68, mark272, template320, [
       (EN.Certificate.SharedKeys.v33259, maskMove558), (EN.Certificate.SharedKeys.v34173,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 273), mark68, mark273, template320, [
       (EN.Certificate.SharedKeys.v33268, maskMove558), (EN.Certificate.SharedKeys.v34179,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 274), mark68, mark274, template320, [
       (EN.Certificate.SharedKeys.v33276, maskMove558), (EN.Certificate.SharedKeys.v34184,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 275), mark68, mark275, template320, [
       (EN.Certificate.SharedKeys.v33238, maskMove558), (EN.Certificate.SharedKeys.v34116,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 276), mark68, mark276, template320, [
       (EN.Certificate.SharedKeys.v33298, maskMove558), (EN.Certificate.SharedKeys.v34188,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 277), mark68, mark277, template320, [
       (EN.Certificate.SharedKeys.v33303, maskMove558), (EN.Certificate.SharedKeys.v34193,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 278), mark68, mark278, template320, [
       (EN.Certificate.SharedKeys.v33283, maskMove558), (EN.Certificate.SharedKeys.v34128,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 279), mark68, mark279, template320, [
       (EN.Certificate.SharedKeys.v33289, maskMove558), (EN.Certificate.SharedKeys.v34149,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 280), mark68, mark280, template320, [
       (EN.Certificate.SharedKeys.v33294, maskMove558), (EN.Certificate.SharedKeys.v34158,
       maskMove1327)]⟩,
     ⟨(blockIndex 68), (blockIndex 281), mark68, mark281, template321, [
       (EN.Certificate.SharedKeys.v33842, maskMove566), (EN.Certificate.SharedKeys.v34257,
       maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 282), mark68, mark282, template321, [
       (EN.Certificate.SharedKeys.v33852, maskMove566), (EN.Certificate.SharedKeys.v34264,
       maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 283), mark68, mark283, template321, [
       (EN.Certificate.SharedKeys.v33860, maskMove566), (EN.Certificate.SharedKeys.v34270,
       maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 284), mark68, mark284, template321, [
       (EN.Certificate.SharedKeys.v33866, maskMove566), (EN.Certificate.SharedKeys.v34275,
       maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 285), mark68, mark285, template321, [
       (EN.Certificate.SharedKeys.v33870, maskMove566), (EN.Certificate.SharedKeys.v34279,
       maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 286), mark68, mark286, template321, [
       (EN.Certificate.SharedKeys.v33875, maskMove566), (EN.Certificate.SharedKeys.v34284,
       maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 287), mark68, mark287, template321, [
       (EN.Certificate.SharedKeys.v33842, maskMove567), (EN.Certificate.SharedKeys.v34207,
       maskMove1340)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12832
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12864


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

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
    [⟨(blockIndex 68), (blockIndex 288), mark68, mark288, template321, [
      (EN.Certificate.SharedKeys.v33852, maskMove567), (EN.Certificate.SharedKeys.v34219,
      maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 289), mark68, mark289, template321, [
       (EN.Certificate.SharedKeys.v33860, maskMove567), (EN.Certificate.SharedKeys.v34240,
       maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 290), mark68, mark290, template321, [
       (EN.Certificate.SharedKeys.v33866, maskMove567), (EN.Certificate.SharedKeys.v34249,
       maskMove1340)]⟩,
     ⟨(blockIndex 68), (blockIndex 291), mark68, mark291, template322, [
       (EN.Certificate.SharedKeys.v33897, maskMove569), (EN.Certificate.SharedKeys.v34362,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 292), mark68, mark292, template322, [
       (EN.Certificate.SharedKeys.v33907, maskMove569), (EN.Certificate.SharedKeys.v34369,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 293), mark68, mark293, template322, [
       (EN.Certificate.SharedKeys.v33915, maskMove569), (EN.Certificate.SharedKeys.v34375,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 294), mark68, mark294, template322, [
       (EN.Certificate.SharedKeys.v33921, maskMove569), (EN.Certificate.SharedKeys.v34380,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 295), mark68, mark295, template322, [
       (EN.Certificate.SharedKeys.v33885, maskMove569), (EN.Certificate.SharedKeys.v34299,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 296), mark68, mark296, template322, [
       (EN.Certificate.SharedKeys.v33925, maskMove569), (EN.Certificate.SharedKeys.v34384,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 297), mark68, mark297, template322, [
       (EN.Certificate.SharedKeys.v33930, maskMove569), (EN.Certificate.SharedKeys.v34389,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 298), mark68, mark298, template322, [
       (EN.Certificate.SharedKeys.v33897, maskMove570), (EN.Certificate.SharedKeys.v34312,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 299), mark68, mark299, template322, [
       (EN.Certificate.SharedKeys.v33907, maskMove570), (EN.Certificate.SharedKeys.v34324,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 300), mark68, mark300, template322, [
       (EN.Certificate.SharedKeys.v33915, maskMove570), (EN.Certificate.SharedKeys.v34345,
       maskMove1345)]⟩,
     ⟨(blockIndex 68), (blockIndex 301), mark68, mark301, template322, [
       (EN.Certificate.SharedKeys.v33921, maskMove570), (EN.Certificate.SharedKeys.v34354,
       maskMove1345)]⟩,
     ⟨(blockIndex 69), (blockIndex 69), mark69, mark69, template323, [
       (EN.Certificate.SharedKeys.v19844, maskMove154), (EN.Certificate.SharedKeys.v23448,
       maskMove898)]⟩,
     ⟨(blockIndex 69), (blockIndex 70), mark69, mark70, template323, [
       (EN.Certificate.SharedKeys.v19845, maskMove154), (EN.Certificate.SharedKeys.v23449,
       maskMove898)]⟩,
     ⟨(blockIndex 69), (blockIndex 71), mark69, mark71, template323, [
       (EN.Certificate.SharedKeys.v19847, maskMove154), (EN.Certificate.SharedKeys.v23450,
       maskMove898)]⟩,
     ⟨(blockIndex 69), (blockIndex 72), mark69, mark72, template323, [
       (EN.Certificate.SharedKeys.v19848, maskMove154), (EN.Certificate.SharedKeys.v23451,
       maskMove898)]⟩,
     ⟨(blockIndex 69), (blockIndex 73), mark69, mark73, template323, [
       (EN.Certificate.SharedKeys.v19846, maskMove155), (EN.Certificate.SharedKeys.v23449,
       maskMove901)]⟩,
     ⟨(blockIndex 69), (blockIndex 74), mark69, mark74, template323, [
       (EN.Certificate.SharedKeys.v19849, maskMove154), (EN.Certificate.SharedKeys.v23452,
       maskMove898)]⟩,
     ⟨(blockIndex 69), (blockIndex 75), mark69, mark75, template323, [
       (EN.Certificate.SharedKeys.v19851, maskMove154), (EN.Certificate.SharedKeys.v23453,
       maskMove898)]⟩,
     ⟨(blockIndex 69), (blockIndex 76), mark69, mark76, template323, [
       (EN.Certificate.SharedKeys.v19850, maskMove155), (EN.Certificate.SharedKeys.v23452,
       maskMove901)]⟩,
     ⟨(blockIndex 69), (blockIndex 77), mark69, mark77, template323, [
       (EN.Certificate.SharedKeys.v19852, maskMove155), (EN.Certificate.SharedKeys.v23454,
       maskMove899)]⟩,
     ⟨(blockIndex 69), (blockIndex 107), mark69, mark107, template324, [
       (EN.Certificate.SharedKeys.v24431, maskMove192), (EN.Certificate.SharedKeys.v27239,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 108), mark69, mark108, template324, [
       (EN.Certificate.SharedKeys.v24432, maskMove190), (EN.Certificate.SharedKeys.v27241,
       maskMove939)]⟩,
     ⟨(blockIndex 69), (blockIndex 109), mark69, mark109, template324, [
       (EN.Certificate.SharedKeys.v24432, maskMove192), (EN.Certificate.SharedKeys.v27241,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 110), mark69, mark110, template324, [
       (EN.Certificate.SharedKeys.v24433, maskMove192), (EN.Certificate.SharedKeys.v27242,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 111), mark69, mark111, template324, [
       (EN.Certificate.SharedKeys.v24432, maskMove193), (EN.Certificate.SharedKeys.v27240,
       maskMove939)]⟩,
     ⟨(blockIndex 69), (blockIndex 112), mark69, mark112, template324, [
       (EN.Certificate.SharedKeys.v24434, maskMove190), (EN.Certificate.SharedKeys.v27244,
       maskMove939)]⟩,
     ⟨(blockIndex 69), (blockIndex 113), mark69, mark113, template324, [
       (EN.Certificate.SharedKeys.v24434, maskMove192), (EN.Certificate.SharedKeys.v27244,
       maskMove940)]⟩,
     ⟨(blockIndex 69), (blockIndex 114), mark69, mark114, template324, [
       (EN.Certificate.SharedKeys.v24434, maskMove193), (EN.Certificate.SharedKeys.v27243,
       maskMove939)]⟩,
     ⟨(blockIndex 69), (blockIndex 115), mark69, mark115, template324, [
       (EN.Certificate.SharedKeys.v24435, maskMove192), (EN.Certificate.SharedKeys.v27246,
       maskMove939)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12864
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12896


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 69), (blockIndex 116), mark69, mark116, template325, [
      (EN.Certificate.SharedKeys.v26227, maskMove241), (EN.Certificate.SharedKeys.v30659,
      maskMove986)]⟩,
     ⟨(blockIndex 69), (blockIndex 117), mark69, mark117, template325, [
       (EN.Certificate.SharedKeys.v26217, maskMove241), (EN.Certificate.SharedKeys.v30660,
       maskMove986)]⟩,
     ⟨(blockIndex 69), (blockIndex 118), mark69, mark118, template325, [
       (EN.Certificate.SharedKeys.v26228, maskMove241), (EN.Certificate.SharedKeys.v30661,
       maskMove986)]⟩,
     ⟨(blockIndex 69), (blockIndex 119), mark69, mark119, template325, [
       (EN.Certificate.SharedKeys.v26230, maskMove241), (EN.Certificate.SharedKeys.v30662,
       maskMove986)]⟩,
     ⟨(blockIndex 69), (blockIndex 120), mark69, mark120, template325, [
       (EN.Certificate.SharedKeys.v26231, maskMove241), (EN.Certificate.SharedKeys.v30663,
       maskMove986)]⟩,
     ⟨(blockIndex 69), (blockIndex 121), mark69, mark121, template325, [
       (EN.Certificate.SharedKeys.v26234, maskMove241), (EN.Certificate.SharedKeys.v30664,
       maskMove986)]⟩,
     ⟨(blockIndex 69), (blockIndex 122), mark69, mark122, template325, [
       (EN.Certificate.SharedKeys.v26232, maskMove241), (EN.Certificate.SharedKeys.v30665,
       maskMove986)]⟩,
     ⟨(blockIndex 69), (blockIndex 123), mark69, mark123, template325, [
       (EN.Certificate.SharedKeys.v26236, maskMove241), (EN.Certificate.SharedKeys.v30666,
       maskMove986)]⟩,
     ⟨(blockIndex 69), (blockIndex 124), mark69, mark124, template326, [
       (EN.Certificate.SharedKeys.v26382, maskMove244), (EN.Certificate.SharedKeys.v30710,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 125), mark69, mark125, template326, [
       (EN.Certificate.SharedKeys.v26383, maskMove244), (EN.Certificate.SharedKeys.v30712,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 126), mark69, mark126, template326, [
       (EN.Certificate.SharedKeys.v26385, maskMove244), (EN.Certificate.SharedKeys.v30713,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 127), mark69, mark127, template326, [
       (EN.Certificate.SharedKeys.v26387, maskMove244), (EN.Certificate.SharedKeys.v30714,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 128), mark69, mark128, template326, [
       (EN.Certificate.SharedKeys.v26384, maskMove244), (EN.Certificate.SharedKeys.v30711,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 129), mark69, mark129, template326, [
       (EN.Certificate.SharedKeys.v26388, maskMove244), (EN.Certificate.SharedKeys.v30715,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 130), mark69, mark130, template326, [
       (EN.Certificate.SharedKeys.v26389, maskMove244), (EN.Certificate.SharedKeys.v30716,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 131), mark69, mark131, template326, [
       (EN.Certificate.SharedKeys.v26391, maskMove244), (EN.Certificate.SharedKeys.v30717,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 132), mark69, mark132, template326, [
       (EN.Certificate.SharedKeys.v26393, maskMove244), (EN.Certificate.SharedKeys.v30718,
       maskMove990)]⟩,
     ⟨(blockIndex 69), (blockIndex 133), mark69, mark133, template327, [
       (EN.Certificate.SharedKeys.v27118, maskMove254), (EN.Certificate.SharedKeys.v31185,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 134), mark69, mark134, template327, [
       (EN.Certificate.SharedKeys.v27119, maskMove254), (EN.Certificate.SharedKeys.v31186,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 135), mark69, mark135, template327, [
       (EN.Certificate.SharedKeys.v27120, maskMove254), (EN.Certificate.SharedKeys.v31187,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 136), mark69, mark136, template327, [
       (EN.Certificate.SharedKeys.v27122, maskMove254), (EN.Certificate.SharedKeys.v31188,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 137), mark69, mark137, template327, [
       (EN.Certificate.SharedKeys.v27123, maskMove254), (EN.Certificate.SharedKeys.v31190,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 138), mark69, mark138, template327, [
       (EN.Certificate.SharedKeys.v27125, maskMove254), (EN.Certificate.SharedKeys.v31191,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 139), mark69, mark139, template327, [
       (EN.Certificate.SharedKeys.v27124, maskMove254), (EN.Certificate.SharedKeys.v31189,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 140), mark69, mark140, template327, [
       (EN.Certificate.SharedKeys.v27127, maskMove254), (EN.Certificate.SharedKeys.v31192,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 141), mark69, mark141, template327, [
       (EN.Certificate.SharedKeys.v27129, maskMove254), (EN.Certificate.SharedKeys.v31193,
       maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 142), mark69, mark142, template328, [
       (EN.Certificate.SharedKeys.v27239, maskMove256), (EN.Certificate.SharedKeys.v31246,
       maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 143), mark69, mark143, template328, [
       (EN.Certificate.SharedKeys.v27240, maskMove256), (EN.Certificate.SharedKeys.v31248,
       maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 144), mark69, mark144, template328, [
       (EN.Certificate.SharedKeys.v27241, maskMove256), (EN.Certificate.SharedKeys.v31249,
       maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 145), mark69, mark145, template328, [
       (EN.Certificate.SharedKeys.v27242, maskMove256), (EN.Certificate.SharedKeys.v31250,
       maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 146), mark69, mark146, template328, [
       (EN.Certificate.SharedKeys.v27240, maskMove257), (EN.Certificate.SharedKeys.v31247,
       maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 147), mark69, mark147, template328, [
       (EN.Certificate.SharedKeys.v27243, maskMove256), (EN.Certificate.SharedKeys.v31252,
       maskMove1005)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12896
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12928


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 69), (blockIndex 148), mark69, mark148, template328, [
      (EN.Certificate.SharedKeys.v27244, maskMove256), (EN.Certificate.SharedKeys.v31253,
      maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 149), mark69, mark149, template328, [
       (EN.Certificate.SharedKeys.v27243, maskMove257), (EN.Certificate.SharedKeys.v31251,
       maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 150), mark69, mark150, template328, [
       (EN.Certificate.SharedKeys.v27245, maskMove256), (EN.Certificate.SharedKeys.v31254,
       maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 151), mark69, mark151, template328, [
       (EN.Certificate.SharedKeys.v27246, maskMove257), (EN.Certificate.SharedKeys.v31255,
       maskMove1005)]⟩,
     ⟨(blockIndex 69), (blockIndex 152), mark69, mark152, template329, [
       (EN.Certificate.SharedKeys.v06812, maskMove20)]⟩,
     ⟨(blockIndex 69), (blockIndex 153), mark69, mark153, template330, [
       (EN.Certificate.SharedKeys.v25086, maskMove340), (EN.Certificate.SharedKeys.v28709,
       maskMove1086)]⟩,
     ⟨(blockIndex 69), (blockIndex 154), mark69, mark154, template329, [
       (EN.Certificate.SharedKeys.v06818, maskMove20)]⟩,
     ⟨(blockIndex 69), (blockIndex 155), mark69, mark155, template330, [
       (EN.Certificate.SharedKeys.v25088, maskMove340), (EN.Certificate.SharedKeys.v28711,
       maskMove1086)]⟩,
     ⟨(blockIndex 69), (blockIndex 156), mark69, mark156, template329, [
       (EN.Certificate.SharedKeys.v06825, maskMove20)]⟩,
     ⟨(blockIndex 69), (blockIndex 157), mark69, mark157, template330, [
       (EN.Certificate.SharedKeys.v25089, maskMove340), (EN.Certificate.SharedKeys.v28713,
       maskMove1086)]⟩,
     ⟨(blockIndex 69), (blockIndex 158), mark69, mark158, template329, [
       (EN.Certificate.SharedKeys.v06831, maskMove20)]⟩,
     ⟨(blockIndex 69), (blockIndex 159), mark69, mark159, template330, [
       (EN.Certificate.SharedKeys.v25087, maskMove340), (EN.Certificate.SharedKeys.v28712,
       maskMove1086)]⟩,
     ⟨(blockIndex 69), (blockIndex 160), mark69, mark160, template329, [
       (EN.Certificate.SharedKeys.v06837, maskMove20)]⟩,
     ⟨(blockIndex 69), (blockIndex 161), mark69, mark161, template330, [
       (EN.Certificate.SharedKeys.v25090, maskMove340), (EN.Certificate.SharedKeys.v28715,
       maskMove1086)]⟩,
     ⟨(blockIndex 69), (blockIndex 162), mark69, mark162, template329, [
       (EN.Certificate.SharedKeys.v06844, maskMove20)]⟩,
     ⟨(blockIndex 69), (blockIndex 163), mark69, mark163, template330, [
       (EN.Certificate.SharedKeys.v25091, maskMove340), (EN.Certificate.SharedKeys.v28716,
       maskMove1086)]⟩,
     ⟨(blockIndex 69), (blockIndex 164), mark69, mark164, template330, [
       (EN.Certificate.SharedKeys.v25092, maskMove340), (EN.Certificate.SharedKeys.v28718,
       maskMove1086)]⟩,
     ⟨(blockIndex 69), (blockIndex 165), mark69, mark165, template331, [
       (EN.Certificate.SharedKeys.v25270, maskMove344), (EN.Certificate.SharedKeys.v28841,
       maskMove1088)]⟩,
     ⟨(blockIndex 69), (blockIndex 166), mark69, mark166, template331, [
       (EN.Certificate.SharedKeys.v25272, maskMove344), (EN.Certificate.SharedKeys.v28844,
       maskMove1088)]⟩,
     ⟨(blockIndex 69), (blockIndex 167), mark69, mark167, template331, [
       (EN.Certificate.SharedKeys.v25273, maskMove344), (EN.Certificate.SharedKeys.v28846,
       maskMove1088)]⟩,
     ⟨(blockIndex 69), (blockIndex 168), mark69, mark168, template331, [
       (EN.Certificate.SharedKeys.v25271, maskMove344), (EN.Certificate.SharedKeys.v28845,
       maskMove1088)]⟩,
     ⟨(blockIndex 69), (blockIndex 169), mark69, mark169, template331, [
       (EN.Certificate.SharedKeys.v25271, maskMove345), (EN.Certificate.SharedKeys.v28842,
       maskMove1088)]⟩,
     ⟨(blockIndex 69), (blockIndex 170), mark69, mark170, template331, [
       (EN.Certificate.SharedKeys.v25274, maskMove344), (EN.Certificate.SharedKeys.v28848,
       maskMove1088)]⟩,
     ⟨(blockIndex 69), (blockIndex 171), mark69, mark171, template331, [
       (EN.Certificate.SharedKeys.v25275, maskMove344), (EN.Certificate.SharedKeys.v28849,
       maskMove1088)]⟩,
     ⟨(blockIndex 69), (blockIndex 172), mark69, mark172, template331, [
       (EN.Certificate.SharedKeys.v25276, maskMove344), (EN.Certificate.SharedKeys.v28851,
       maskMove1088)]⟩,
     ⟨(blockIndex 69), (blockIndex 173), mark69, mark173, template332, [
       (EN.Certificate.SharedKeys.v25451, maskMove355), (EN.Certificate.SharedKeys.v29413,
       maskMove1095)]⟩,
     ⟨(blockIndex 69), (blockIndex 174), mark69, mark174, template332, [
       (EN.Certificate.SharedKeys.v25452, maskMove355), (EN.Certificate.SharedKeys.v29415,
       maskMove1095)]⟩,
     ⟨(blockIndex 69), (blockIndex 175), mark69, mark175, template332, [
       (EN.Certificate.SharedKeys.v25454, maskMove355), (EN.Certificate.SharedKeys.v29417,
       maskMove1095)]⟩,
     ⟨(blockIndex 69), (blockIndex 176), mark69, mark176, template332, [
       (EN.Certificate.SharedKeys.v25453, maskMove355), (EN.Certificate.SharedKeys.v29416,
       maskMove1095)]⟩,
     ⟨(blockIndex 69), (blockIndex 177), mark69, mark177, template332, [
       (EN.Certificate.SharedKeys.v25452, maskMove357), (EN.Certificate.SharedKeys.v29420,
       maskMove1095)]⟩,
     ⟨(blockIndex 69), (blockIndex 178), mark69, mark178, template332, [
       (EN.Certificate.SharedKeys.v25454, maskMove357), (EN.Certificate.SharedKeys.v29421,
       maskMove1095)]⟩,
     ⟨(blockIndex 69), (blockIndex 179), mark69, mark179, template332, [
       (EN.Certificate.SharedKeys.v25453, maskMove357), (EN.Certificate.SharedKeys.v29418,
       maskMove1095)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12928
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12960


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 69), (blockIndex 180), mark69, mark180, template332, [
      (EN.Certificate.SharedKeys.v25455, maskMove355), (EN.Certificate.SharedKeys.v29423,
      maskMove1095)]⟩,
     ⟨(blockIndex 69), (blockIndex 181), mark69, mark181, template333, [
       (EN.Certificate.SharedKeys.v25528, maskMove361), (EN.Certificate.SharedKeys.v29569,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 182), mark69, mark182, template333, [
       (EN.Certificate.SharedKeys.v25530, maskMove361), (EN.Certificate.SharedKeys.v29572,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 183), mark69, mark183, template333, [
       (EN.Certificate.SharedKeys.v25532, maskMove361), (EN.Certificate.SharedKeys.v29574,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 184), mark69, mark184, template333, [
       (EN.Certificate.SharedKeys.v25531, maskMove361), (EN.Certificate.SharedKeys.v29573,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 185), mark69, mark185, template333, [
       (EN.Certificate.SharedKeys.v25529, maskMove361), (EN.Certificate.SharedKeys.v29570,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 186), mark69, mark186, template333, [
       (EN.Certificate.SharedKeys.v25534, maskMove361), (EN.Certificate.SharedKeys.v29577,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 187), mark69, mark187, template333, [
       (EN.Certificate.SharedKeys.v25535, maskMove361), (EN.Certificate.SharedKeys.v29578,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 188), mark69, mark188, template333, [
       (EN.Certificate.SharedKeys.v25533, maskMove361), (EN.Certificate.SharedKeys.v29575,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 189), mark69, mark189, template333, [
       (EN.Certificate.SharedKeys.v25536, maskMove361), (EN.Certificate.SharedKeys.v29580,
       maskMove1097)]⟩,
     ⟨(blockIndex 69), (blockIndex 190), mark69, mark190, template334, [
       (EN.Certificate.SharedKeys.v28709, maskMove389), (EN.Certificate.SharedKeys.v31541,
       maskMove1135)]⟩,
     ⟨(blockIndex 69), (blockIndex 191), mark69, mark191, template334, [
       (EN.Certificate.SharedKeys.v28710, maskMove389), (EN.Certificate.SharedKeys.v31542,
       maskMove1135)]⟩,
     ⟨(blockIndex 69), (blockIndex 192), mark69, mark192, template334, [
       (EN.Certificate.SharedKeys.v28713, maskMove389), (EN.Certificate.SharedKeys.v31544,
       maskMove1135)]⟩,
     ⟨(blockIndex 69), (blockIndex 193), mark69, mark193, template334, [
       (EN.Certificate.SharedKeys.v28712, maskMove389), (EN.Certificate.SharedKeys.v31543,
       maskMove1135)]⟩,
     ⟨(blockIndex 69), (blockIndex 194), mark69, mark194, template334, [
       (EN.Certificate.SharedKeys.v28714, maskMove389), (EN.Certificate.SharedKeys.v31545,
       maskMove1135)]⟩,
     ⟨(blockIndex 69), (blockIndex 195), mark69, mark195, template334, [
       (EN.Certificate.SharedKeys.v28716, maskMove389), (EN.Certificate.SharedKeys.v31546,
       maskMove1135)]⟩,
     ⟨(blockIndex 69), (blockIndex 196), mark69, mark196, template334, [
       (EN.Certificate.SharedKeys.v28717, maskMove389), (EN.Certificate.SharedKeys.v31547,
       maskMove1135)]⟩,
     ⟨(blockIndex 69), (blockIndex 197), mark69, mark197, template334, [
       (EN.Certificate.SharedKeys.v28718, maskMove389), (EN.Certificate.SharedKeys.v31548,
       maskMove1135)]⟩,
     ⟨(blockIndex 69), (blockIndex 198), mark69, mark198, template335, [
       (EN.Certificate.SharedKeys.v28841, maskMove391), (EN.Certificate.SharedKeys.v31592,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 199), mark69, mark199, template335, [
       (EN.Certificate.SharedKeys.v28843, maskMove391), (EN.Certificate.SharedKeys.v31594,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 200), mark69, mark200, template335, [
       (EN.Certificate.SharedKeys.v28846, maskMove391), (EN.Certificate.SharedKeys.v31596,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 201), mark69, mark201, template335, [
       (EN.Certificate.SharedKeys.v28845, maskMove391), (EN.Certificate.SharedKeys.v31595,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 202), mark69, mark202, template335, [
       (EN.Certificate.SharedKeys.v28842, maskMove391), (EN.Certificate.SharedKeys.v31593,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 203), mark69, mark203, template335, [
       (EN.Certificate.SharedKeys.v28847, maskMove391), (EN.Certificate.SharedKeys.v31597,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 204), mark69, mark204, template335, [
       (EN.Certificate.SharedKeys.v28849, maskMove391), (EN.Certificate.SharedKeys.v31598,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 205), mark69, mark205, template335, [
       (EN.Certificate.SharedKeys.v28850, maskMove391), (EN.Certificate.SharedKeys.v31599,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 206), mark69, mark206, template335, [
       (EN.Certificate.SharedKeys.v28851, maskMove391), (EN.Certificate.SharedKeys.v31600,
       maskMove1139)]⟩,
     ⟨(blockIndex 69), (blockIndex 207), mark69, mark207, template336, [
       (EN.Certificate.SharedKeys.v29413, maskMove404), (EN.Certificate.SharedKeys.v31929,
       maskMove1150)]⟩,
     ⟨(blockIndex 69), (blockIndex 208), mark69, mark208, template336, [
       (EN.Certificate.SharedKeys.v29414, maskMove404), (EN.Certificate.SharedKeys.v31930,
       maskMove1150)]⟩,
     ⟨(blockIndex 69), (blockIndex 209), mark69, mark209, template336, [
       (EN.Certificate.SharedKeys.v29417, maskMove404), (EN.Certificate.SharedKeys.v31932,
       maskMove1150)]⟩,
     ⟨(blockIndex 69), (blockIndex 210), mark69, mark210, template336, [
       (EN.Certificate.SharedKeys.v29416, maskMove404), (EN.Certificate.SharedKeys.v31931,
       maskMove1150)]⟩,
     ⟨(blockIndex 69), (blockIndex 211), mark69, mark211, template336, [
       (EN.Certificate.SharedKeys.v29419, maskMove404), (EN.Certificate.SharedKeys.v31934,
       maskMove1150)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12960
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives12992


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 69), (blockIndex 212), mark69, mark212, template336, [
      (EN.Certificate.SharedKeys.v29421, maskMove404), (EN.Certificate.SharedKeys.v31935,
      maskMove1150)]⟩,
     ⟨(blockIndex 69), (blockIndex 213), mark69, mark213, template336, [
       (EN.Certificate.SharedKeys.v29418, maskMove404), (EN.Certificate.SharedKeys.v31933,
       maskMove1150)]⟩,
     ⟨(blockIndex 69), (blockIndex 214), mark69, mark214, template336, [
       (EN.Certificate.SharedKeys.v29422, maskMove404), (EN.Certificate.SharedKeys.v31936,
       maskMove1150)]⟩,
     ⟨(blockIndex 69), (blockIndex 215), mark69, mark215, template336, [
       (EN.Certificate.SharedKeys.v29423, maskMove404), (EN.Certificate.SharedKeys.v31937,
       maskMove1150)]⟩,
     ⟨(blockIndex 69), (blockIndex 216), mark69, mark216, template337, [
       (EN.Certificate.SharedKeys.v29569, maskMove407), (EN.Certificate.SharedKeys.v31990,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 217), mark69, mark217, template337, [
       (EN.Certificate.SharedKeys.v29571, maskMove407), (EN.Certificate.SharedKeys.v31992,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 218), mark69, mark218, template337, [
       (EN.Certificate.SharedKeys.v29574, maskMove407), (EN.Certificate.SharedKeys.v31994,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 219), mark69, mark219, template337, [
       (EN.Certificate.SharedKeys.v29573, maskMove407), (EN.Certificate.SharedKeys.v31993,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 220), mark69, mark220, template337, [
       (EN.Certificate.SharedKeys.v29570, maskMove407), (EN.Certificate.SharedKeys.v31991,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 221), mark69, mark221, template337, [
       (EN.Certificate.SharedKeys.v29576, maskMove407), (EN.Certificate.SharedKeys.v31996,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 222), mark69, mark222, template337, [
       (EN.Certificate.SharedKeys.v29578, maskMove407), (EN.Certificate.SharedKeys.v31997,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 223), mark69, mark223, template337, [
       (EN.Certificate.SharedKeys.v29575, maskMove407), (EN.Certificate.SharedKeys.v31995,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 224), mark69, mark224, template337, [
       (EN.Certificate.SharedKeys.v29579, maskMove407), (EN.Certificate.SharedKeys.v31998,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 225), mark69, mark225, template337, [
       (EN.Certificate.SharedKeys.v29580, maskMove407), (EN.Certificate.SharedKeys.v31999,
       maskMove1154)]⟩,
     ⟨(blockIndex 69), (blockIndex 226), mark69, mark226, template338, [
       (EN.Certificate.SharedKeys.v32418, maskMove508), (EN.Certificate.SharedKeys.v33662,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 227), mark69, mark227, template338, [
       (EN.Certificate.SharedKeys.v32419, maskMove508), (EN.Certificate.SharedKeys.v33664,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 228), mark69, mark228, template338, [
       (EN.Certificate.SharedKeys.v32420, maskMove508), (EN.Certificate.SharedKeys.v33665,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 229), mark69, mark229, template338, [
       (EN.Certificate.SharedKeys.v32421, maskMove508), (EN.Certificate.SharedKeys.v33666,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 230), mark69, mark230, template338, [
       (EN.Certificate.SharedKeys.v32424, maskMove508), (EN.Certificate.SharedKeys.v33671,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 231), mark69, mark231, template338, [
       (EN.Certificate.SharedKeys.v32425, maskMove508), (EN.Certificate.SharedKeys.v33672,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 232), mark69, mark232, template338, [
       (EN.Certificate.SharedKeys.v32422, maskMove508), (EN.Certificate.SharedKeys.v33668,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 233), mark69, mark233, template338, [
       (EN.Certificate.SharedKeys.v32423, maskMove508), (EN.Certificate.SharedKeys.v33669,
       maskMove1253)]⟩,
     ⟨(blockIndex 69), (blockIndex 234), mark69, mark234, template339, [
       (EN.Certificate.SharedKeys.v32476, maskMove511), (EN.Certificate.SharedKeys.v33753,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 235), mark69, mark235, template339, [
       (EN.Certificate.SharedKeys.v32477, maskMove511), (EN.Certificate.SharedKeys.v33755,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 236), mark69, mark236, template339, [
       (EN.Certificate.SharedKeys.v32478, maskMove511), (EN.Certificate.SharedKeys.v33756,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 237), mark69, mark237, template339, [
       (EN.Certificate.SharedKeys.v32479, maskMove511), (EN.Certificate.SharedKeys.v33757,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 238), mark69, mark238, template339, [
       (EN.Certificate.SharedKeys.v32467, maskMove511), (EN.Certificate.SharedKeys.v33741,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 239), mark69, mark239, template339, [
       (EN.Certificate.SharedKeys.v32482, maskMove511), (EN.Certificate.SharedKeys.v33762,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 240), mark69, mark240, template339, [
       (EN.Certificate.SharedKeys.v32483, maskMove511), (EN.Certificate.SharedKeys.v33763,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 241), mark69, mark241, template339, [
       (EN.Certificate.SharedKeys.v32480, maskMove511), (EN.Certificate.SharedKeys.v33759,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 242), mark69, mark242, template339, [
       (EN.Certificate.SharedKeys.v32481, maskMove511), (EN.Certificate.SharedKeys.v33760,
       maskMove1255)]⟩,
     ⟨(blockIndex 69), (blockIndex 243), mark69, mark243, template340, [
       (EN.Certificate.SharedKeys.v32958, maskMove518), (EN.Certificate.SharedKeys.v34195,
       maskMove1262)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives12992
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13024


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 69), (blockIndex 244), mark69, mark244, template340, [
      (EN.Certificate.SharedKeys.v32959, maskMove518), (EN.Certificate.SharedKeys.v34197,
      maskMove1262)]⟩,
     ⟨(blockIndex 69), (blockIndex 245), mark69, mark245, template340, [
       (EN.Certificate.SharedKeys.v32960, maskMove518), (EN.Certificate.SharedKeys.v34198,
       maskMove1262)]⟩,
     ⟨(blockIndex 69), (blockIndex 246), mark69, mark246, template340, [
       (EN.Certificate.SharedKeys.v32961, maskMove518), (EN.Certificate.SharedKeys.v34199,
       maskMove1262)]⟩,
     ⟨(blockIndex 69), (blockIndex 247), mark69, mark247, template340, [
       (EN.Certificate.SharedKeys.v32965, maskMove518), (EN.Certificate.SharedKeys.v34205,
       maskMove1262)]⟩,
     ⟨(blockIndex 69), (blockIndex 248), mark69, mark248, template340, [
       (EN.Certificate.SharedKeys.v32966, maskMove518), (EN.Certificate.SharedKeys.v34206,
       maskMove1262)]⟩,
     ⟨(blockIndex 69), (blockIndex 249), mark69, mark249, template340, [
       (EN.Certificate.SharedKeys.v32962, maskMove518), (EN.Certificate.SharedKeys.v34200,
       maskMove1262)]⟩,
     ⟨(blockIndex 69), (blockIndex 250), mark69, mark250, template340, [
       (EN.Certificate.SharedKeys.v32963, maskMove518), (EN.Certificate.SharedKeys.v34202,
       maskMove1262)]⟩,
     ⟨(blockIndex 69), (blockIndex 251), mark69, mark251, template340, [
       (EN.Certificate.SharedKeys.v32964, maskMove518), (EN.Certificate.SharedKeys.v34203,
       maskMove1262)]⟩,
     ⟨(blockIndex 69), (blockIndex 252), mark69, mark252, template341, [
       (EN.Certificate.SharedKeys.v33027, maskMove521), (EN.Certificate.SharedKeys.v34300,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 253), mark69, mark253, template341, [
       (EN.Certificate.SharedKeys.v33028, maskMove521), (EN.Certificate.SharedKeys.v34302,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 254), mark69, mark254, template341, [
       (EN.Certificate.SharedKeys.v33029, maskMove521), (EN.Certificate.SharedKeys.v34303,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 255), mark69, mark255, template341, [
       (EN.Certificate.SharedKeys.v33030, maskMove521), (EN.Certificate.SharedKeys.v34304,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 256), mark69, mark256, template341, [
       (EN.Certificate.SharedKeys.v33017, maskMove521), (EN.Certificate.SharedKeys.v34287,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 257), mark69, mark257, template341, [
       (EN.Certificate.SharedKeys.v33034, maskMove521), (EN.Certificate.SharedKeys.v34310,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 258), mark69, mark258, template341, [
       (EN.Certificate.SharedKeys.v33035, maskMove521), (EN.Certificate.SharedKeys.v34311,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 259), mark69, mark259, template341, [
       (EN.Certificate.SharedKeys.v33031, maskMove521), (EN.Certificate.SharedKeys.v34305,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 260), mark69, mark260, template341, [
       (EN.Certificate.SharedKeys.v33032, maskMove521), (EN.Certificate.SharedKeys.v34307,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 261), mark69, mark261, template341, [
       (EN.Certificate.SharedKeys.v33033, maskMove521), (EN.Certificate.SharedKeys.v34308,
       maskMove1265)]⟩,
     ⟨(blockIndex 69), (blockIndex 262), mark69, mark262, template342, [
       (EN.Certificate.SharedKeys.v33662, maskMove557), (EN.Certificate.SharedKeys.v34460,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 263), mark69, mark263, template342, [
       (EN.Certificate.SharedKeys.v33663, maskMove557), (EN.Certificate.SharedKeys.v34461,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 264), mark69, mark264, template342, [
       (EN.Certificate.SharedKeys.v33665, maskMove557), (EN.Certificate.SharedKeys.v34462,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 265), mark69, mark265, template342, [
       (EN.Certificate.SharedKeys.v33666, maskMove557), (EN.Certificate.SharedKeys.v34463,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 266), mark69, mark266, template342, [
       (EN.Certificate.SharedKeys.v33670, maskMove557), (EN.Certificate.SharedKeys.v34467,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 267), mark69, mark267, template342, [
       (EN.Certificate.SharedKeys.v33672, maskMove557), (EN.Certificate.SharedKeys.v34468,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 268), mark69, mark268, template342, [
       (EN.Certificate.SharedKeys.v33667, maskMove557), (EN.Certificate.SharedKeys.v34464,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 269), mark69, mark269, template342, [
       (EN.Certificate.SharedKeys.v33668, maskMove557), (EN.Certificate.SharedKeys.v34465,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 270), mark69, mark270, template342, [
       (EN.Certificate.SharedKeys.v33669, maskMove557), (EN.Certificate.SharedKeys.v34466,
       maskMove1325)]⟩,
     ⟨(blockIndex 69), (blockIndex 271), mark69, mark271, template343, [
       (EN.Certificate.SharedKeys.v33753, maskMove559), (EN.Certificate.SharedKeys.v34532,
       maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 272), mark69, mark272, template343, [
       (EN.Certificate.SharedKeys.v33754, maskMove559), (EN.Certificate.SharedKeys.v34533,
       maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 273), mark69, mark273, template343, [
       (EN.Certificate.SharedKeys.v33756, maskMove559), (EN.Certificate.SharedKeys.v34534,
       maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 274), mark69, mark274, template343, [
       (EN.Certificate.SharedKeys.v33757, maskMove559), (EN.Certificate.SharedKeys.v34535,
       maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 275), mark69, mark275, template343, [
       (EN.Certificate.SharedKeys.v33741, maskMove559), (EN.Certificate.SharedKeys.v34522,
       maskMove1328)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13024
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13056


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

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
    [⟨(blockIndex 69), (blockIndex 276), mark69, mark276, template343, [
      (EN.Certificate.SharedKeys.v33761, maskMove559), (EN.Certificate.SharedKeys.v34539,
      maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 277), mark69, mark277, template343, [
       (EN.Certificate.SharedKeys.v33763, maskMove559), (EN.Certificate.SharedKeys.v34540,
       maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 278), mark69, mark278, template343, [
       (EN.Certificate.SharedKeys.v33758, maskMove559), (EN.Certificate.SharedKeys.v34536,
       maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 279), mark69, mark279, template343, [
       (EN.Certificate.SharedKeys.v33759, maskMove559), (EN.Certificate.SharedKeys.v34537,
       maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 280), mark69, mark280, template343, [
       (EN.Certificate.SharedKeys.v33760, maskMove559), (EN.Certificate.SharedKeys.v34538,
       maskMove1328)]⟩,
     ⟨(blockIndex 69), (blockIndex 281), mark69, mark281, template344, [
       (EN.Certificate.SharedKeys.v34195, maskMove568), (EN.Certificate.SharedKeys.v34593,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 282), mark69, mark282, template344, [
       (EN.Certificate.SharedKeys.v34196, maskMove568), (EN.Certificate.SharedKeys.v34594,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 283), mark69, mark283, template344, [
       (EN.Certificate.SharedKeys.v34198, maskMove568), (EN.Certificate.SharedKeys.v34595,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 284), mark69, mark284, template344, [
       (EN.Certificate.SharedKeys.v34199, maskMove568), (EN.Certificate.SharedKeys.v34596,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 285), mark69, mark285, template344, [
       (EN.Certificate.SharedKeys.v34204, maskMove568), (EN.Certificate.SharedKeys.v34601,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 286), mark69, mark286, template344, [
       (EN.Certificate.SharedKeys.v34206, maskMove568), (EN.Certificate.SharedKeys.v34602,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 287), mark69, mark287, template344, [
       (EN.Certificate.SharedKeys.v34200, maskMove568), (EN.Certificate.SharedKeys.v34597,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 288), mark69, mark288, template344, [
       (EN.Certificate.SharedKeys.v34201, maskMove568), (EN.Certificate.SharedKeys.v34598,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 289), mark69, mark289, template344, [
       (EN.Certificate.SharedKeys.v34202, maskMove568), (EN.Certificate.SharedKeys.v34599,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 290), mark69, mark290, template344, [
       (EN.Certificate.SharedKeys.v34203, maskMove568), (EN.Certificate.SharedKeys.v34600,
       maskMove1341)]⟩,
     ⟨(blockIndex 69), (blockIndex 291), mark69, mark291, template345, [
       (EN.Certificate.SharedKeys.v34300, maskMove571), (EN.Certificate.SharedKeys.v34643,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 292), mark69, mark292, template345, [
       (EN.Certificate.SharedKeys.v34301, maskMove571), (EN.Certificate.SharedKeys.v34644,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 293), mark69, mark293, template345, [
       (EN.Certificate.SharedKeys.v34303, maskMove571), (EN.Certificate.SharedKeys.v34645,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 294), mark69, mark294, template345, [
       (EN.Certificate.SharedKeys.v34304, maskMove571), (EN.Certificate.SharedKeys.v34646,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 295), mark69, mark295, template345, [
       (EN.Certificate.SharedKeys.v34287, maskMove571), (EN.Certificate.SharedKeys.v34636,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 296), mark69, mark296, template345, [
       (EN.Certificate.SharedKeys.v34309, maskMove571), (EN.Certificate.SharedKeys.v34651,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 297), mark69, mark297, template345, [
       (EN.Certificate.SharedKeys.v34311, maskMove571), (EN.Certificate.SharedKeys.v34652,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 298), mark69, mark298, template345, [
       (EN.Certificate.SharedKeys.v34305, maskMove571), (EN.Certificate.SharedKeys.v34647,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 299), mark69, mark299, template345, [
       (EN.Certificate.SharedKeys.v34306, maskMove571), (EN.Certificate.SharedKeys.v34648,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 300), mark69, mark300, template345, [
       (EN.Certificate.SharedKeys.v34307, maskMove571), (EN.Certificate.SharedKeys.v34649,
       maskMove1346)]⟩,
     ⟨(blockIndex 69), (blockIndex 301), mark69, mark301, template345, [
       (EN.Certificate.SharedKeys.v34308, maskMove571), (EN.Certificate.SharedKeys.v34650,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 70), mark70, mark70, template323, [
       (EN.Certificate.SharedKeys.v19853, maskMove154), (EN.Certificate.SharedKeys.v23455,
       maskMove898)]⟩,
     ⟨(blockIndex 70), (blockIndex 71), mark70, mark71, template323, [
       (EN.Certificate.SharedKeys.v19855, maskMove154), (EN.Certificate.SharedKeys.v23457,
       maskMove898)]⟩,
     ⟨(blockIndex 70), (blockIndex 72), mark70, mark72, template323, [
       (EN.Certificate.SharedKeys.v19856, maskMove154), (EN.Certificate.SharedKeys.v23458,
       maskMove898)]⟩,
     ⟨(blockIndex 70), (blockIndex 73), mark70, mark73, template323, [
       (EN.Certificate.SharedKeys.v19854, maskMove155), (EN.Certificate.SharedKeys.v23456,
       maskMove899)]⟩,
     ⟨(blockIndex 70), (blockIndex 74), mark70, mark74, template323, [
       (EN.Certificate.SharedKeys.v19857, maskMove154), (EN.Certificate.SharedKeys.v23459,
       maskMove898)]⟩,
     ⟨(blockIndex 70), (blockIndex 75), mark70, mark75, template323, [
       (EN.Certificate.SharedKeys.v19859, maskMove154), (EN.Certificate.SharedKeys.v23461,
       maskMove898)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13056
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13088


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 76), mark70, mark76, template323, [
      (EN.Certificate.SharedKeys.v19858, maskMove155), (EN.Certificate.SharedKeys.v23460,
      maskMove899)]⟩,
     ⟨(blockIndex 70), (blockIndex 77), mark70, mark77, template323, [
       (EN.Certificate.SharedKeys.v19860, maskMove155), (EN.Certificate.SharedKeys.v23462,
       maskMove899)]⟩,
     ⟨(blockIndex 70), (blockIndex 108), mark70, mark108, template324, [
       (EN.Certificate.SharedKeys.v24436, maskMove190), (EN.Certificate.SharedKeys.v27259,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 109), mark70, mark109, template324, [
       (EN.Certificate.SharedKeys.v24437, maskMove192), (EN.Certificate.SharedKeys.v27260,
       maskMove940)]⟩,
     ⟨(blockIndex 70), (blockIndex 110), mark70, mark110, template324, [
       (EN.Certificate.SharedKeys.v24439, maskMove190), (EN.Certificate.SharedKeys.v27261,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 111), mark70, mark111, template324, [
       (EN.Certificate.SharedKeys.v24437, maskMove191), (EN.Certificate.SharedKeys.v27249,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 112), mark70, mark112, template324, [
       (EN.Certificate.SharedKeys.v24440, maskMove190), (EN.Certificate.SharedKeys.v27264,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 113), mark70, mark113, template324, [
       (EN.Certificate.SharedKeys.v24441, maskMove190), (EN.Certificate.SharedKeys.v27265,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 114), mark70, mark114, template324, [
       (EN.Certificate.SharedKeys.v24441, maskMove191), (EN.Certificate.SharedKeys.v27262,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 115), mark70, mark115, template324, [
       (EN.Certificate.SharedKeys.v24444, maskMove190), (EN.Certificate.SharedKeys.v27267,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 116), mark70, mark116, template325, [
       (EN.Certificate.SharedKeys.v26217, maskMove241), (EN.Certificate.SharedKeys.v30660,
       maskMove986)]⟩,
     ⟨(blockIndex 70), (blockIndex 117), mark70, mark117, template325, [
       (EN.Certificate.SharedKeys.v26216, maskMove241), (EN.Certificate.SharedKeys.v30668,
       maskMove986)]⟩,
     ⟨(blockIndex 70), (blockIndex 118), mark70, mark118, template325, [
       (EN.Certificate.SharedKeys.v26218, maskMove241), (EN.Certificate.SharedKeys.v30670,
       maskMove986)]⟩,
     ⟨(blockIndex 70), (blockIndex 119), mark70, mark119, template325, [
       (EN.Certificate.SharedKeys.v26220, maskMove241), (EN.Certificate.SharedKeys.v30671,
       maskMove986)]⟩,
     ⟨(blockIndex 70), (blockIndex 120), mark70, mark120, template325, [
       (EN.Certificate.SharedKeys.v26221, maskMove241), (EN.Certificate.SharedKeys.v30672,
       maskMove986)]⟩,
     ⟨(blockIndex 70), (blockIndex 121), mark70, mark121, template325, [
       (EN.Certificate.SharedKeys.v26224, maskMove241), (EN.Certificate.SharedKeys.v30674,
       maskMove986)]⟩,
     ⟨(blockIndex 70), (blockIndex 122), mark70, mark122, template325, [
       (EN.Certificate.SharedKeys.v26222, maskMove241), (EN.Certificate.SharedKeys.v30675,
       maskMove986)]⟩,
     ⟨(blockIndex 70), (blockIndex 123), mark70, mark123, template325, [
       (EN.Certificate.SharedKeys.v26226, maskMove241), (EN.Certificate.SharedKeys.v30677,
       maskMove986)]⟩,
     ⟨(blockIndex 70), (blockIndex 124), mark70, mark124, template326, [
       (EN.Certificate.SharedKeys.v26383, maskMove244), (EN.Certificate.SharedKeys.v30712,
       maskMove990)]⟩,
     ⟨(blockIndex 70), (blockIndex 125), mark70, mark125, template326, [
       (EN.Certificate.SharedKeys.v26382, maskMove245), (EN.Certificate.SharedKeys.v30720,
       maskMove990)]⟩,
     ⟨(blockIndex 70), (blockIndex 126), mark70, mark126, template326, [
       (EN.Certificate.SharedKeys.v26384, maskMove245), (EN.Certificate.SharedKeys.v30722,
       maskMove990)]⟩,
     ⟨(blockIndex 70), (blockIndex 127), mark70, mark127, template326, [
       (EN.Certificate.SharedKeys.v26387, maskMove245), (EN.Certificate.SharedKeys.v30723,
       maskMove990)]⟩,
     ⟨(blockIndex 70), (blockIndex 128), mark70, mark128, template326, [
       (EN.Certificate.SharedKeys.v26385, maskMove245), (EN.Certificate.SharedKeys.v30712,
       maskMove992)]⟩,
     ⟨(blockIndex 70), (blockIndex 129), mark70, mark129, template326, [
       (EN.Certificate.SharedKeys.v26388, maskMove245), (EN.Certificate.SharedKeys.v30724,
       maskMove990)]⟩,
     ⟨(blockIndex 70), (blockIndex 130), mark70, mark130, template326, [
       (EN.Certificate.SharedKeys.v26391, maskMove245), (EN.Certificate.SharedKeys.v30726,
       maskMove990)]⟩,
     ⟨(blockIndex 70), (blockIndex 131), mark70, mark131, template326, [
       (EN.Certificate.SharedKeys.v26389, maskMove245), (EN.Certificate.SharedKeys.v30724,
       maskMove992)]⟩,
     ⟨(blockIndex 70), (blockIndex 132), mark70, mark132, template326, [
       (EN.Certificate.SharedKeys.v26393, maskMove245), (EN.Certificate.SharedKeys.v30726,
       maskMove992)]⟩,
     ⟨(blockIndex 70), (blockIndex 133), mark70, mark133, template327, [
       (EN.Certificate.SharedKeys.v27119, maskMove254), (EN.Certificate.SharedKeys.v31186,
       maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 134), mark70, mark134, template327, [
       (EN.Certificate.SharedKeys.v27130, maskMove254), (EN.Certificate.SharedKeys.v31195,
       maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 135), mark70, mark135, template327, [
       (EN.Certificate.SharedKeys.v27131, maskMove254), (EN.Certificate.SharedKeys.v31197,
       maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 136), mark70, mark136, template327, [
       (EN.Certificate.SharedKeys.v27133, maskMove254), (EN.Certificate.SharedKeys.v31198,
       maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 137), mark70, mark137, template327, [
       (EN.Certificate.SharedKeys.v27134, maskMove254), (EN.Certificate.SharedKeys.v31200,
       maskMove1001)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13088
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1312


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
    [⟨(blockIndex 7), (blockIndex 296), mark7, mark296, template90, [
      (EN.Certificate.SharedKeys.v19860, maskMove538), (EN.Certificate.SharedKeys.v20790,
      maskMove1292)]⟩,
     ⟨(blockIndex 7), (blockIndex 298), mark7, mark298, template90, [
       (EN.Certificate.SharedKeys.v19857, maskMove538), (EN.Certificate.SharedKeys.v20787,
       maskMove1292)]⟩,
     ⟨(blockIndex 7), (blockIndex 299), mark7, mark299, template90, [
       (EN.Certificate.SharedKeys.v19858, maskMove538), (EN.Certificate.SharedKeys.v20788,
       maskMove1292)]⟩,
     ⟨(blockIndex 7), (blockIndex 301), mark7, mark301, template90, [
       (EN.Certificate.SharedKeys.v19859, maskMove538), (EN.Certificate.SharedKeys.v20789,
       maskMove1292)]⟩,
     ⟨(blockIndex 8), (blockIndex 8), mark8, mark8, template37, [
       (EN.Certificate.SharedKeys.v01540, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 9), mark8, mark9, template38, [
       (EN.Certificate.SharedKeys.v04155, maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 10), mark8, mark10, template37, [
       (EN.Certificate.SharedKeys.v01556, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 11), mark8, mark11, template38, [
       (EN.Certificate.SharedKeys.v04160, maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 12), mark8, mark12, template37, [
       (EN.Certificate.SharedKeys.v01577, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 13), mark8, mark13, template38, [
       (EN.Certificate.SharedKeys.v04167, maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 14), mark8, mark14, template38, [
       (EN.Certificate.SharedKeys.v04167, maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 15), mark8, mark15, template37, [
       (EN.Certificate.SharedKeys.v01598, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 16), mark8, mark16, template38, [
       (EN.Certificate.SharedKeys.v04173, maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 17), mark8, mark17, template37, [
       (EN.Certificate.SharedKeys.v01619, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 18), mark8, mark18, template38, [
       (EN.Certificate.SharedKeys.v04179, maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 19), mark8, mark19, template39, [
       (EN.Certificate.SharedKeys.v01481, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 20), mark8, mark20, template40, [
       (EN.Certificate.SharedKeys.v04265, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 21), mark8, mark21, template39, [
       (EN.Certificate.SharedKeys.v01539, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 22), mark8, mark22, template40, [
       (EN.Certificate.SharedKeys.v04278, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 23), mark8, mark23, template39, [
       (EN.Certificate.SharedKeys.v01555, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 24), mark8, mark24, template40, [
       (EN.Certificate.SharedKeys.v04284, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 25), mark8, mark25, template39, [
       (EN.Certificate.SharedKeys.v01576, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 26), mark8, mark26, template40, [
       (EN.Certificate.SharedKeys.v04291, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 27), mark8, mark27, template39, [
       (EN.Certificate.SharedKeys.v01597, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 28), mark8, mark28, template40, [
       (EN.Certificate.SharedKeys.v04296, maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 29), mark8, mark29, template39, [
       (EN.Certificate.SharedKeys.v01618, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 30), mark8, mark30, template40, [
       (EN.Certificate.SharedKeys.v04300, maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 31), mark8, mark31, template40, [
       (EN.Certificate.SharedKeys.v04307, maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 32), mark8, mark32, template41, [
       (EN.Certificate.SharedKeys.v04382, maskMove10)]⟩,
     ⟨(blockIndex 8), (blockIndex 33), mark8, mark33, template41, [
       (EN.Certificate.SharedKeys.v04399, maskMove10)]⟩,
     ⟨(blockIndex 8), (blockIndex 34), mark8, mark34, template41, [
       (EN.Certificate.SharedKeys.v04405, maskMove10)]⟩,
     ⟨(blockIndex 8), (blockIndex 35), mark8, mark35, template41, [
       (EN.Certificate.SharedKeys.v04411, maskMove10)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1312
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13120


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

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
    [⟨(blockIndex 70), (blockIndex 138), mark70, mark138, template327, [
      (EN.Certificate.SharedKeys.v27136, maskMove254), (EN.Certificate.SharedKeys.v31202,
      maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 139), mark70, mark139, template327, [
       (EN.Certificate.SharedKeys.v27135, maskMove254), (EN.Certificate.SharedKeys.v31199,
       maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 140), mark70, mark140, template327, [
       (EN.Certificate.SharedKeys.v27138, maskMove254), (EN.Certificate.SharedKeys.v31203,
       maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 141), mark70, mark141, template327, [
       (EN.Certificate.SharedKeys.v27140, maskMove254), (EN.Certificate.SharedKeys.v31205,
       maskMove1001)]⟩,
     ⟨(blockIndex 70), (blockIndex 142), mark70, mark142, template328, [
       (EN.Certificate.SharedKeys.v27240, maskMove256), (EN.Certificate.SharedKeys.v31248,
       maskMove1005)]⟩,
     ⟨(blockIndex 70), (blockIndex 143), mark70, mark143, template328, [
       (EN.Certificate.SharedKeys.v27247, maskMove256), (EN.Certificate.SharedKeys.v31257,
       maskMove1005)]⟩,
     ⟨(blockIndex 70), (blockIndex 144), mark70, mark144, template328, [
       (EN.Certificate.SharedKeys.v27249, maskMove256), (EN.Certificate.SharedKeys.v31259,
       maskMove1005)]⟩,
     ⟨(blockIndex 70), (blockIndex 145), mark70, mark145, template328, [
       (EN.Certificate.SharedKeys.v27251, maskMove256), (EN.Certificate.SharedKeys.v31260,
       maskMove1005)]⟩,
     ⟨(blockIndex 70), (blockIndex 146), mark70, mark146, template328, [
       (EN.Certificate.SharedKeys.v27248, maskMove256), (EN.Certificate.SharedKeys.v31248,
       maskMove1007)]⟩,
     ⟨(blockIndex 70), (blockIndex 147), mark70, mark147, template328, [
       (EN.Certificate.SharedKeys.v27252, maskMove256), (EN.Certificate.SharedKeys.v31262,
       maskMove1005)]⟩,
     ⟨(blockIndex 70), (blockIndex 148), mark70, mark148, template328, [
       (EN.Certificate.SharedKeys.v27254, maskMove256), (EN.Certificate.SharedKeys.v31264,
       maskMove1005)]⟩,
     ⟨(blockIndex 70), (blockIndex 149), mark70, mark149, template328, [
       (EN.Certificate.SharedKeys.v27253, maskMove256), (EN.Certificate.SharedKeys.v31261,
       maskMove1005)]⟩,
     ⟨(blockIndex 70), (blockIndex 150), mark70, mark150, template328, [
       (EN.Certificate.SharedKeys.v27256, maskMove256), (EN.Certificate.SharedKeys.v31262,
       maskMove1007)]⟩,
     ⟨(blockIndex 70), (blockIndex 151), mark70, mark151, template328, [
       (EN.Certificate.SharedKeys.v27258, maskMove256), (EN.Certificate.SharedKeys.v31264,
       maskMove1007)]⟩,
     ⟨(blockIndex 70), (blockIndex 152), mark70, mark152, template329, [
       (EN.Certificate.SharedKeys.v06818, maskMove20)]⟩,
     ⟨(blockIndex 70), (blockIndex 153), mark70, mark153, template330, [
       (EN.Certificate.SharedKeys.v25088, maskMove340), (EN.Certificate.SharedKeys.v28711,
       maskMove1086)]⟩,
     ⟨(blockIndex 70), (blockIndex 154), mark70, mark154, template329, [
       (EN.Certificate.SharedKeys.v06856, maskMove20)]⟩,
     ⟨(blockIndex 70), (blockIndex 155), mark70, mark155, template330, [
       (EN.Certificate.SharedKeys.v25101, maskMove340), (EN.Certificate.SharedKeys.v28730,
       maskMove1086)]⟩,
     ⟨(blockIndex 70), (blockIndex 156), mark70, mark156, template329, [
       (EN.Certificate.SharedKeys.v06869, maskMove20)]⟩,
     ⟨(blockIndex 70), (blockIndex 157), mark70, mark157, template330, [
       (EN.Certificate.SharedKeys.v25103, maskMove340), (EN.Certificate.SharedKeys.v28732,
       maskMove1086)]⟩,
     ⟨(blockIndex 70), (blockIndex 158), mark70, mark158, template329, [
       (EN.Certificate.SharedKeys.v06876, maskMove20)]⟩,
     ⟨(blockIndex 70), (blockIndex 159), mark70, mark159, template330, [
       (EN.Certificate.SharedKeys.v25095, maskMove340), (EN.Certificate.SharedKeys.v28731,
       maskMove1086)]⟩,
     ⟨(blockIndex 70), (blockIndex 160), mark70, mark160, template329, [
       (EN.Certificate.SharedKeys.v06883, maskMove20)]⟩,
     ⟨(blockIndex 70), (blockIndex 161), mark70, mark161, template330, [
       (EN.Certificate.SharedKeys.v25104, maskMove340), (EN.Certificate.SharedKeys.v28734,
       maskMove1086)]⟩,
     ⟨(blockIndex 70), (blockIndex 162), mark70, mark162, template329, [
       (EN.Certificate.SharedKeys.v06897, maskMove20)]⟩,
     ⟨(blockIndex 70), (blockIndex 163), mark70, mark163, template330, [
       (EN.Certificate.SharedKeys.v25106, maskMove340), (EN.Certificate.SharedKeys.v28735,
       maskMove1086)]⟩,
     ⟨(blockIndex 70), (blockIndex 164), mark70, mark164, template330, [
       (EN.Certificate.SharedKeys.v25107, maskMove340), (EN.Certificate.SharedKeys.v28737,
       maskMove1086)]⟩,
     ⟨(blockIndex 70), (blockIndex 165), mark70, mark165, template331, [
       (EN.Certificate.SharedKeys.v25272, maskMove344), (EN.Certificate.SharedKeys.v28844,
       maskMove1088)]⟩,
     ⟨(blockIndex 70), (blockIndex 166), mark70, mark166, template331, [
       (EN.Certificate.SharedKeys.v25286, maskMove344), (EN.Certificate.SharedKeys.v28874,
       maskMove1088)]⟩,
     ⟨(blockIndex 70), (blockIndex 167), mark70, mark167, template331, [
       (EN.Certificate.SharedKeys.v25288, maskMove344), (EN.Certificate.SharedKeys.v28876,
       maskMove1088)]⟩,
     ⟨(blockIndex 70), (blockIndex 168), mark70, mark168, template331, [
       (EN.Certificate.SharedKeys.v25279, maskMove344), (EN.Certificate.SharedKeys.v28875,
       maskMove1088)]⟩,
     ⟨(blockIndex 70), (blockIndex 169), mark70, mark169, template331, [
       (EN.Certificate.SharedKeys.v25279, maskMove345), (EN.Certificate.SharedKeys.v28855,
       maskMove1088)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13120
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13152


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 70), (blockIndex 170), mark70, mark170, template331, [
      (EN.Certificate.SharedKeys.v25289, maskMove344), (EN.Certificate.SharedKeys.v28878,
      maskMove1088)]⟩,
     ⟨(blockIndex 70), (blockIndex 171), mark70, mark171, template331, [
       (EN.Certificate.SharedKeys.v25291, maskMove344), (EN.Certificate.SharedKeys.v28879,
       maskMove1088)]⟩,
     ⟨(blockIndex 70), (blockIndex 172), mark70, mark172, template331, [
       (EN.Certificate.SharedKeys.v25292, maskMove344), (EN.Certificate.SharedKeys.v28881,
       maskMove1088)]⟩,
     ⟨(blockIndex 70), (blockIndex 173), mark70, mark173, template332, [
       (EN.Certificate.SharedKeys.v25452, maskMove355), (EN.Certificate.SharedKeys.v29415,
       maskMove1095)]⟩,
     ⟨(blockIndex 70), (blockIndex 174), mark70, mark174, template332, [
       (EN.Certificate.SharedKeys.v25457, maskMove355), (EN.Certificate.SharedKeys.v29436,
       maskMove1095)]⟩,
     ⟨(blockIndex 70), (blockIndex 175), mark70, mark175, template332, [
       (EN.Certificate.SharedKeys.v25460, maskMove355), (EN.Certificate.SharedKeys.v29438,
       maskMove1095)]⟩,
     ⟨(blockIndex 70), (blockIndex 176), mark70, mark176, template332, [
       (EN.Certificate.SharedKeys.v25459, maskMove355), (EN.Certificate.SharedKeys.v29437,
       maskMove1095)]⟩,
     ⟨(blockIndex 70), (blockIndex 177), mark70, mark177, template332, [
       (EN.Certificate.SharedKeys.v25462, maskMove355), (EN.Certificate.SharedKeys.v29441,
       maskMove1095)]⟩,
     ⟨(blockIndex 70), (blockIndex 178), mark70, mark178, template332, [
       (EN.Certificate.SharedKeys.v25464, maskMove355), (EN.Certificate.SharedKeys.v29442,
       maskMove1095)]⟩,
     ⟨(blockIndex 70), (blockIndex 179), mark70, mark179, template332, [
       (EN.Certificate.SharedKeys.v25461, maskMove355), (EN.Certificate.SharedKeys.v29439,
       maskMove1095)]⟩,
     ⟨(blockIndex 70), (blockIndex 180), mark70, mark180, template332, [
       (EN.Certificate.SharedKeys.v25465, maskMove355), (EN.Certificate.SharedKeys.v29444,
       maskMove1095)]⟩,
     ⟨(blockIndex 70), (blockIndex 181), mark70, mark181, template333, [
       (EN.Certificate.SharedKeys.v25530, maskMove361), (EN.Certificate.SharedKeys.v29572,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 182), mark70, mark182, template333, [
       (EN.Certificate.SharedKeys.v25547, maskMove361), (EN.Certificate.SharedKeys.v29605,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 183), mark70, mark183, template333, [
       (EN.Certificate.SharedKeys.v25550, maskMove361), (EN.Certificate.SharedKeys.v29607,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 184), mark70, mark184, template333, [
       (EN.Certificate.SharedKeys.v25549, maskMove361), (EN.Certificate.SharedKeys.v29606,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 185), mark70, mark185, template333, [
       (EN.Certificate.SharedKeys.v25539, maskMove361), (EN.Certificate.SharedKeys.v29584,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 186), mark70, mark186, template333, [
       (EN.Certificate.SharedKeys.v25552, maskMove361), (EN.Certificate.SharedKeys.v29610,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 187), mark70, mark187, template333, [
       (EN.Certificate.SharedKeys.v25554, maskMove361), (EN.Certificate.SharedKeys.v29611,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 188), mark70, mark188, template333, [
       (EN.Certificate.SharedKeys.v25551, maskMove361), (EN.Certificate.SharedKeys.v29608,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 189), mark70, mark189, template333, [
       (EN.Certificate.SharedKeys.v25555, maskMove361), (EN.Certificate.SharedKeys.v29613,
       maskMove1097)]⟩,
     ⟨(blockIndex 70), (blockIndex 190), mark70, mark190, template334, [
       (EN.Certificate.SharedKeys.v28710, maskMove389), (EN.Certificate.SharedKeys.v31542,
       maskMove1135)]⟩,
     ⟨(blockIndex 70), (blockIndex 191), mark70, mark191, template334, [
       (EN.Certificate.SharedKeys.v28720, maskMove389), (EN.Certificate.SharedKeys.v31550,
       maskMove1135)]⟩,
     ⟨(blockIndex 70), (blockIndex 192), mark70, mark192, template334, [
       (EN.Certificate.SharedKeys.v28723, maskMove389), (EN.Certificate.SharedKeys.v31553,
       maskMove1135)]⟩,
     ⟨(blockIndex 70), (blockIndex 193), mark70, mark193, template334, [
       (EN.Certificate.SharedKeys.v28722, maskMove389), (EN.Certificate.SharedKeys.v31552,
       maskMove1135)]⟩,
     ⟨(blockIndex 70), (blockIndex 194), mark70, mark194, template334, [
       (EN.Certificate.SharedKeys.v28724, maskMove389), (EN.Certificate.SharedKeys.v31554,
       maskMove1135)]⟩,
     ⟨(blockIndex 70), (blockIndex 195), mark70, mark195, template334, [
       (EN.Certificate.SharedKeys.v28726, maskMove389), (EN.Certificate.SharedKeys.v31556,
       maskMove1135)]⟩,
     ⟨(blockIndex 70), (blockIndex 196), mark70, mark196, template334, [
       (EN.Certificate.SharedKeys.v28727, maskMove389), (EN.Certificate.SharedKeys.v31557,
       maskMove1135)]⟩,
     ⟨(blockIndex 70), (blockIndex 197), mark70, mark197, template334, [
       (EN.Certificate.SharedKeys.v28728, maskMove389), (EN.Certificate.SharedKeys.v31559,
       maskMove1135)]⟩,
     ⟨(blockIndex 70), (blockIndex 198), mark70, mark198, template335, [
       (EN.Certificate.SharedKeys.v28843, maskMove391), (EN.Certificate.SharedKeys.v31594,
       maskMove1139)]⟩,
     ⟨(blockIndex 70), (blockIndex 199), mark70, mark199, template335, [
       (EN.Certificate.SharedKeys.v28864, maskMove391), (EN.Certificate.SharedKeys.v31602,
       maskMove1139)]⟩,
     ⟨(blockIndex 70), (blockIndex 200), mark70, mark200, template335, [
       (EN.Certificate.SharedKeys.v28867, maskMove391), (EN.Certificate.SharedKeys.v31604,
       maskMove1141)]⟩,
     ⟨(blockIndex 70), (blockIndex 201), mark70, mark201, template335, [
       (EN.Certificate.SharedKeys.v28866, maskMove391), (EN.Certificate.SharedKeys.v31604,
       maskMove1139)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13152
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13184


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
    [⟨(blockIndex 70), (blockIndex 202), mark70, mark202, template335, [
      (EN.Certificate.SharedKeys.v28854, maskMove391), (EN.Certificate.SharedKeys.v31594,
      maskMove1141)]⟩,
     ⟨(blockIndex 70), (blockIndex 203), mark70, mark203, template335, [
       (EN.Certificate.SharedKeys.v28868, maskMove391), (EN.Certificate.SharedKeys.v31605,
       maskMove1139)]⟩,
     ⟨(blockIndex 70), (blockIndex 204), mark70, mark204, template335, [
       (EN.Certificate.SharedKeys.v28870, maskMove391), (EN.Certificate.SharedKeys.v31607,
       maskMove1139)]⟩,
     ⟨(blockIndex 70), (blockIndex 205), mark70, mark205, template335, [
       (EN.Certificate.SharedKeys.v28871, maskMove391), (EN.Certificate.SharedKeys.v31605,
       maskMove1141)]⟩,
     ⟨(blockIndex 70), (blockIndex 206), mark70, mark206, template335, [
       (EN.Certificate.SharedKeys.v28872, maskMove391), (EN.Certificate.SharedKeys.v31607,
       maskMove1141)]⟩,
     ⟨(blockIndex 70), (blockIndex 207), mark70, mark207, template336, [
       (EN.Certificate.SharedKeys.v29414, maskMove404), (EN.Certificate.SharedKeys.v31930,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 208), mark70, mark208, template336, [
       (EN.Certificate.SharedKeys.v29425, maskMove404), (EN.Certificate.SharedKeys.v31939,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 209), mark70, mark209, template336, [
       (EN.Certificate.SharedKeys.v29428, maskMove404), (EN.Certificate.SharedKeys.v31942,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 210), mark70, mark210, template336, [
       (EN.Certificate.SharedKeys.v29427, maskMove404), (EN.Certificate.SharedKeys.v31941,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 211), mark70, mark211, template336, [
       (EN.Certificate.SharedKeys.v29430, maskMove404), (EN.Certificate.SharedKeys.v31944,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 212), mark70, mark212, template336, [
       (EN.Certificate.SharedKeys.v29432, maskMove404), (EN.Certificate.SharedKeys.v31946,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 213), mark70, mark213, template336, [
       (EN.Certificate.SharedKeys.v29429, maskMove404), (EN.Certificate.SharedKeys.v31943,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 214), mark70, mark214, template336, [
       (EN.Certificate.SharedKeys.v29433, maskMove404), (EN.Certificate.SharedKeys.v31947,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 215), mark70, mark215, template336, [
       (EN.Certificate.SharedKeys.v29434, maskMove404), (EN.Certificate.SharedKeys.v31949,
       maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 216), mark70, mark216, template337, [
       (EN.Certificate.SharedKeys.v29571, maskMove407), (EN.Certificate.SharedKeys.v31992,
       maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 217), mark70, mark217, template337, [
       (EN.Certificate.SharedKeys.v29594, maskMove407), (EN.Certificate.SharedKeys.v32001,
       maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 218), mark70, mark218, template337, [
       (EN.Certificate.SharedKeys.v29597, maskMove407), (EN.Certificate.SharedKeys.v32003,
       maskMove1156)]⟩,
     ⟨(blockIndex 70), (blockIndex 219), mark70, mark219, template337, [
       (EN.Certificate.SharedKeys.v29596, maskMove407), (EN.Certificate.SharedKeys.v32003,
       maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 220), mark70, mark220, template337, [
       (EN.Certificate.SharedKeys.v29583, maskMove407), (EN.Certificate.SharedKeys.v31992,
       maskMove1156)]⟩,
     ⟨(blockIndex 70), (blockIndex 221), mark70, mark221, template337, [
       (EN.Certificate.SharedKeys.v29599, maskMove407), (EN.Certificate.SharedKeys.v32005,
       maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 222), mark70, mark222, template337, [
       (EN.Certificate.SharedKeys.v29601, maskMove407), (EN.Certificate.SharedKeys.v32007,
       maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 223), mark70, mark223, template337, [
       (EN.Certificate.SharedKeys.v29598, maskMove407), (EN.Certificate.SharedKeys.v32004,
       maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 224), mark70, mark224, template337, [
       (EN.Certificate.SharedKeys.v29602, maskMove407), (EN.Certificate.SharedKeys.v32005,
       maskMove1156)]⟩,
     ⟨(blockIndex 70), (blockIndex 225), mark70, mark225, template337, [
       (EN.Certificate.SharedKeys.v29603, maskMove407), (EN.Certificate.SharedKeys.v32007,
       maskMove1156)]⟩,
     ⟨(blockIndex 70), (blockIndex 226), mark70, mark226, template338, [
       (EN.Certificate.SharedKeys.v32419, maskMove508), (EN.Certificate.SharedKeys.v33664,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 227), mark70, mark227, template338, [
       (EN.Certificate.SharedKeys.v32427, maskMove508), (EN.Certificate.SharedKeys.v33685,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 228), mark70, mark228, template338, [
       (EN.Certificate.SharedKeys.v32429, maskMove508), (EN.Certificate.SharedKeys.v33686,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 229), mark70, mark229, template338, [
       (EN.Certificate.SharedKeys.v32430, maskMove508), (EN.Certificate.SharedKeys.v33687,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 230), mark70, mark230, template338, [
       (EN.Certificate.SharedKeys.v32433, maskMove508), (EN.Certificate.SharedKeys.v33692,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 231), mark70, mark231, template338, [
       (EN.Certificate.SharedKeys.v32435, maskMove508), (EN.Certificate.SharedKeys.v33693,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 232), mark70, mark232, template338, [
       (EN.Certificate.SharedKeys.v32431, maskMove508), (EN.Certificate.SharedKeys.v33689,
       maskMove1253)]⟩,
     ⟨(blockIndex 70), (blockIndex 233), mark70, mark233, template338, [
       (EN.Certificate.SharedKeys.v32432, maskMove508), (EN.Certificate.SharedKeys.v33690,
       maskMove1253)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13184
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13216


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 234), mark70, mark234, template339, [
      (EN.Certificate.SharedKeys.v32477, maskMove511), (EN.Certificate.SharedKeys.v33755,
      maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 235), mark70, mark235, template339, [
       (EN.Certificate.SharedKeys.v32485, maskMove511), (EN.Certificate.SharedKeys.v33776,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 236), mark70, mark236, template339, [
       (EN.Certificate.SharedKeys.v32487, maskMove511), (EN.Certificate.SharedKeys.v33777,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 237), mark70, mark237, template339, [
       (EN.Certificate.SharedKeys.v32488, maskMove511), (EN.Certificate.SharedKeys.v33778,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 238), mark70, mark238, template339, [
       (EN.Certificate.SharedKeys.v32468, maskMove511), (EN.Certificate.SharedKeys.v33743,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 239), mark70, mark239, template339, [
       (EN.Certificate.SharedKeys.v32491, maskMove511), (EN.Certificate.SharedKeys.v33783,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 240), mark70, mark240, template339, [
       (EN.Certificate.SharedKeys.v32493, maskMove511), (EN.Certificate.SharedKeys.v33784,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 241), mark70, mark241, template339, [
       (EN.Certificate.SharedKeys.v32489, maskMove511), (EN.Certificate.SharedKeys.v33780,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 242), mark70, mark242, template339, [
       (EN.Certificate.SharedKeys.v32490, maskMove511), (EN.Certificate.SharedKeys.v33781,
       maskMove1255)]⟩,
     ⟨(blockIndex 70), (blockIndex 243), mark70, mark243, template340, [
       (EN.Certificate.SharedKeys.v32959, maskMove518), (EN.Certificate.SharedKeys.v34197,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 244), mark70, mark244, template340, [
       (EN.Certificate.SharedKeys.v32968, maskMove518), (EN.Certificate.SharedKeys.v34220,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 245), mark70, mark245, template340, [
       (EN.Certificate.SharedKeys.v32970, maskMove518), (EN.Certificate.SharedKeys.v34221,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 246), mark70, mark246, template340, [
       (EN.Certificate.SharedKeys.v32971, maskMove518), (EN.Certificate.SharedKeys.v34222,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 247), mark70, mark247, template340, [
       (EN.Certificate.SharedKeys.v32975, maskMove518), (EN.Certificate.SharedKeys.v34228,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 248), mark70, mark248, template340, [
       (EN.Certificate.SharedKeys.v32977, maskMove518), (EN.Certificate.SharedKeys.v34229,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 249), mark70, mark249, template340, [
       (EN.Certificate.SharedKeys.v32972, maskMove518), (EN.Certificate.SharedKeys.v34223,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 250), mark70, mark250, template340, [
       (EN.Certificate.SharedKeys.v32973, maskMove518), (EN.Certificate.SharedKeys.v34225,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 251), mark70, mark251, template340, [
       (EN.Certificate.SharedKeys.v32974, maskMove518), (EN.Certificate.SharedKeys.v34226,
       maskMove1262)]⟩,
     ⟨(blockIndex 70), (blockIndex 252), mark70, mark252, template341, [
       (EN.Certificate.SharedKeys.v33028, maskMove521), (EN.Certificate.SharedKeys.v34302,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 253), mark70, mark253, template341, [
       (EN.Certificate.SharedKeys.v33037, maskMove521), (EN.Certificate.SharedKeys.v34325,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 254), mark70, mark254, template341, [
       (EN.Certificate.SharedKeys.v33039, maskMove521), (EN.Certificate.SharedKeys.v34326,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 255), mark70, mark255, template341, [
       (EN.Certificate.SharedKeys.v33040, maskMove521), (EN.Certificate.SharedKeys.v34327,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 256), mark70, mark256, template341, [
       (EN.Certificate.SharedKeys.v33018, maskMove521), (EN.Certificate.SharedKeys.v34289,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 257), mark70, mark257, template341, [
       (EN.Certificate.SharedKeys.v33044, maskMove521), (EN.Certificate.SharedKeys.v34333,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 258), mark70, mark258, template341, [
       (EN.Certificate.SharedKeys.v33046, maskMove521), (EN.Certificate.SharedKeys.v34334,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 259), mark70, mark259, template341, [
       (EN.Certificate.SharedKeys.v33041, maskMove521), (EN.Certificate.SharedKeys.v34328,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 260), mark70, mark260, template341, [
       (EN.Certificate.SharedKeys.v33042, maskMove521), (EN.Certificate.SharedKeys.v34330,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 261), mark70, mark261, template341, [
       (EN.Certificate.SharedKeys.v33043, maskMove521), (EN.Certificate.SharedKeys.v34331,
       maskMove1265)]⟩,
     ⟨(blockIndex 70), (blockIndex 262), mark70, mark262, template342, [
       (EN.Certificate.SharedKeys.v33663, maskMove557), (EN.Certificate.SharedKeys.v34461,
       maskMove1325)]⟩,
     ⟨(blockIndex 70), (blockIndex 263), mark70, mark263, template342, [
       (EN.Certificate.SharedKeys.v33674, maskMove557), (EN.Certificate.SharedKeys.v34470,
       maskMove1325)]⟩,
     ⟨(blockIndex 70), (blockIndex 264), mark70, mark264, template342, [
       (EN.Certificate.SharedKeys.v33676, maskMove557), (EN.Certificate.SharedKeys.v34472,
       maskMove1325)]⟩,
     ⟨(blockIndex 70), (blockIndex 265), mark70, mark265, template342, [
       (EN.Certificate.SharedKeys.v33677, maskMove557), (EN.Certificate.SharedKeys.v34473,
       maskMove1325)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13216
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13248


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 266), mark70, mark266, template342, [
      (EN.Certificate.SharedKeys.v33681, maskMove557), (EN.Certificate.SharedKeys.v34478,
      maskMove1325)]⟩,
     ⟨(blockIndex 70), (blockIndex 267), mark70, mark267, template342, [
       (EN.Certificate.SharedKeys.v33683, maskMove557), (EN.Certificate.SharedKeys.v34480,
       maskMove1325)]⟩,
     ⟨(blockIndex 70), (blockIndex 268), mark70, mark268, template342, [
       (EN.Certificate.SharedKeys.v33678, maskMove557), (EN.Certificate.SharedKeys.v34474,
       maskMove1325)]⟩,
     ⟨(blockIndex 70), (blockIndex 269), mark70, mark269, template342, [
       (EN.Certificate.SharedKeys.v33679, maskMove557), (EN.Certificate.SharedKeys.v34476,
       maskMove1325)]⟩,
     ⟨(blockIndex 70), (blockIndex 270), mark70, mark270, template342, [
       (EN.Certificate.SharedKeys.v33680, maskMove557), (EN.Certificate.SharedKeys.v34477,
       maskMove1325)]⟩,
     ⟨(blockIndex 70), (blockIndex 271), mark70, mark271, template343, [
       (EN.Certificate.SharedKeys.v33754, maskMove559), (EN.Certificate.SharedKeys.v34533,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 272), mark70, mark272, template343, [
       (EN.Certificate.SharedKeys.v33765, maskMove559), (EN.Certificate.SharedKeys.v34542,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 273), mark70, mark273, template343, [
       (EN.Certificate.SharedKeys.v33767, maskMove559), (EN.Certificate.SharedKeys.v34544,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 274), mark70, mark274, template343, [
       (EN.Certificate.SharedKeys.v33768, maskMove559), (EN.Certificate.SharedKeys.v34545,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 275), mark70, mark275, template343, [
       (EN.Certificate.SharedKeys.v33742, maskMove559), (EN.Certificate.SharedKeys.v34523,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 276), mark70, mark276, template343, [
       (EN.Certificate.SharedKeys.v33772, maskMove559), (EN.Certificate.SharedKeys.v34550,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 277), mark70, mark277, template343, [
       (EN.Certificate.SharedKeys.v33774, maskMove559), (EN.Certificate.SharedKeys.v34552,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 278), mark70, mark278, template343, [
       (EN.Certificate.SharedKeys.v33769, maskMove559), (EN.Certificate.SharedKeys.v34546,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 279), mark70, mark279, template343, [
       (EN.Certificate.SharedKeys.v33770, maskMove559), (EN.Certificate.SharedKeys.v34548,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 280), mark70, mark280, template343, [
       (EN.Certificate.SharedKeys.v33771, maskMove559), (EN.Certificate.SharedKeys.v34549,
       maskMove1328)]⟩,
     ⟨(blockIndex 70), (blockIndex 281), mark70, mark281, template344, [
       (EN.Certificate.SharedKeys.v34196, maskMove568), (EN.Certificate.SharedKeys.v34594,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 282), mark70, mark282, template344, [
       (EN.Certificate.SharedKeys.v34208, maskMove568), (EN.Certificate.SharedKeys.v34604,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 283), mark70, mark283, template344, [
       (EN.Certificate.SharedKeys.v34210, maskMove568), (EN.Certificate.SharedKeys.v34606,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 284), mark70, mark284, template344, [
       (EN.Certificate.SharedKeys.v34211, maskMove568), (EN.Certificate.SharedKeys.v34607,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 285), mark70, mark285, template344, [
       (EN.Certificate.SharedKeys.v34216, maskMove568), (EN.Certificate.SharedKeys.v34612,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 286), mark70, mark286, template344, [
       (EN.Certificate.SharedKeys.v34218, maskMove568), (EN.Certificate.SharedKeys.v34614,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 287), mark70, mark287, template344, [
       (EN.Certificate.SharedKeys.v34212, maskMove568), (EN.Certificate.SharedKeys.v34598,
       maskMove1343)]⟩,
     ⟨(blockIndex 70), (blockIndex 288), mark70, mark288, template344, [
       (EN.Certificate.SharedKeys.v34213, maskMove568), (EN.Certificate.SharedKeys.v34608,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 289), mark70, mark289, template344, [
       (EN.Certificate.SharedKeys.v34214, maskMove568), (EN.Certificate.SharedKeys.v34610,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 290), mark70, mark290, template344, [
       (EN.Certificate.SharedKeys.v34215, maskMove568), (EN.Certificate.SharedKeys.v34611,
       maskMove1341)]⟩,
     ⟨(blockIndex 70), (blockIndex 291), mark70, mark291, template345, [
       (EN.Certificate.SharedKeys.v34301, maskMove571), (EN.Certificate.SharedKeys.v34644,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 292), mark70, mark292, template345, [
       (EN.Certificate.SharedKeys.v34313, maskMove571), (EN.Certificate.SharedKeys.v34654,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 293), mark70, mark293, template345, [
       (EN.Certificate.SharedKeys.v34315, maskMove571), (EN.Certificate.SharedKeys.v34656,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 294), mark70, mark294, template345, [
       (EN.Certificate.SharedKeys.v34316, maskMove571), (EN.Certificate.SharedKeys.v34657,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 295), mark70, mark295, template345, [
       (EN.Certificate.SharedKeys.v34288, maskMove571), (EN.Certificate.SharedKeys.v34637,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 296), mark70, mark296, template345, [
       (EN.Certificate.SharedKeys.v34321, maskMove571), (EN.Certificate.SharedKeys.v34662,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 297), mark70, mark297, template345, [
       (EN.Certificate.SharedKeys.v34323, maskMove571), (EN.Certificate.SharedKeys.v34664,
       maskMove1346)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13248
end
end
end
end
