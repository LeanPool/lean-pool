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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Replay.Keys.P049

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock332.B0072 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4512


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 47), mark28, mark47, template138, [
      (EN.Certificate.SharedKeys.v16885, maskMove116), (EN.Certificate.SharedKeys.v19078,
      maskMove868)]⟩,
     ⟨(blockIndex 28), (blockIndex 48), mark28, mark48, template137, [
       (EN.Certificate.SharedKeys.v04276, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 49), mark28, mark49, template138, [
       (EN.Certificate.SharedKeys.v16880, maskMove116), (EN.Certificate.SharedKeys.v19083,
       maskMove868)]⟩,
     ⟨(blockIndex 28), (blockIndex 50), mark28, mark50, template137, [
       (EN.Certificate.SharedKeys.v04282, maskMove9)]⟩,
     ⟨(blockIndex 28), (blockIndex 51), mark28, mark51, template138, [
       (EN.Certificate.SharedKeys.v16881, maskMove116), (EN.Certificate.SharedKeys.v19085,
       maskMove868)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), mark28, mark52, template138, [
       (EN.Certificate.SharedKeys.v16886, maskMove116), (EN.Certificate.SharedKeys.v19086,
       maskMove868)]⟩,
     ⟨(blockIndex 28), (blockIndex 53), mark28, mark53, template139, [
       (EN.Certificate.SharedKeys.v16974, maskMove119), (EN.Certificate.SharedKeys.v19148,
       maskMove871)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), mark28, mark54, template139, [
       (EN.Certificate.SharedKeys.v16982, maskMove119), (EN.Certificate.SharedKeys.v19165,
       maskMove871)]⟩,
     ⟨(blockIndex 28), (blockIndex 55), mark28, mark55, template139, [
       (EN.Certificate.SharedKeys.v16995, maskMove119), (EN.Certificate.SharedKeys.v19172,
       maskMove871)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), mark28, mark56, template139, [
       (EN.Certificate.SharedKeys.v17000, maskMove119), (EN.Certificate.SharedKeys.v19178,
       maskMove871)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), mark28, mark57, template139, [
       (EN.Certificate.SharedKeys.v16989, maskMove119), (EN.Certificate.SharedKeys.v19157,
       maskMove871)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), mark28, mark58, template139, [
       (EN.Certificate.SharedKeys.v17004, maskMove119), (EN.Certificate.SharedKeys.v19183,
       maskMove871)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), mark28, mark59, template139, [
       (EN.Certificate.SharedKeys.v17005, maskMove119), (EN.Certificate.SharedKeys.v19185,
       maskMove871)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), mark28, mark60, template139, [
       (EN.Certificate.SharedKeys.v17007, maskMove119), (EN.Certificate.SharedKeys.v19186,
       maskMove871)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), mark28, mark61, template140, [
       (EN.Certificate.SharedKeys.v16970, maskMove128), (EN.Certificate.SharedKeys.v19555,
       maskMove877)]⟩,
     ⟨(blockIndex 28), (blockIndex 62), mark28, mark62, template140, [
       (EN.Certificate.SharedKeys.v16982, maskMove128), (EN.Certificate.SharedKeys.v19564,
       maskMove877)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), mark28, mark63, template140, [
       (EN.Certificate.SharedKeys.v16983, maskMove128), (EN.Certificate.SharedKeys.v19572,
       maskMove877)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), mark28, mark64, template140, [
       (EN.Certificate.SharedKeys.v16984, maskMove128), (EN.Certificate.SharedKeys.v19579,
       maskMove877)]⟩,
     ⟨(blockIndex 28), (blockIndex 65), mark28, mark65, template140, [
       (EN.Certificate.SharedKeys.v16978, maskMove128), (EN.Certificate.SharedKeys.v19590,
       maskMove877)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), mark28, mark66, template140, [
       (EN.Certificate.SharedKeys.v16980, maskMove128), (EN.Certificate.SharedKeys.v19592,
       maskMove877)]⟩,
     ⟨(blockIndex 28), (blockIndex 67), mark28, mark67, template140, [
       (EN.Certificate.SharedKeys.v16979, maskMove128), (EN.Certificate.SharedKeys.v19585,
       maskMove877)]⟩,
     ⟨(blockIndex 28), (blockIndex 68), mark28, mark68, template140, [
       (EN.Certificate.SharedKeys.v16985, maskMove128), (EN.Certificate.SharedKeys.v19593,
       maskMove877)]⟩,
     ⟨(blockIndex 28), (blockIndex 69), mark28, mark69, template141, [
       (EN.Certificate.SharedKeys.v17255, maskMove133), (EN.Certificate.SharedKeys.v19666,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 70), mark28, mark70, template141, [
       (EN.Certificate.SharedKeys.v17263, maskMove131), (EN.Certificate.SharedKeys.v19685,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 71), mark28, mark71, template141, [
       (EN.Certificate.SharedKeys.v17265, maskMove133), (EN.Certificate.SharedKeys.v19693,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 72), mark28, mark72, template141, [
       (EN.Certificate.SharedKeys.v17266, maskMove133), (EN.Certificate.SharedKeys.v19700,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 73), mark28, mark73, template141, [
       (EN.Certificate.SharedKeys.v17264, maskMove132), (EN.Certificate.SharedKeys.v19676,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 74), mark28, mark74, template141, [
       (EN.Certificate.SharedKeys.v17259, maskMove133), (EN.Certificate.SharedKeys.v19711,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 75), mark28, mark75, template141, [
       (EN.Certificate.SharedKeys.v17261, maskMove133), (EN.Certificate.SharedKeys.v19713,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 76), mark28, mark76, template141, [
       (EN.Certificate.SharedKeys.v17260, maskMove133), (EN.Certificate.SharedKeys.v19706,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 77), mark28, mark77, template141, [
       (EN.Certificate.SharedKeys.v17267, maskMove133), (EN.Certificate.SharedKeys.v19714,
       maskMove880)]⟩,
     ⟨(blockIndex 28), (blockIndex 78), mark28, mark78, template168, [
       (EN.Certificate.SharedKeys.v04262, maskMove8)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4512
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4544


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 79), mark28, mark79, template169, [
      (EN.Certificate.SharedKeys.v16877, maskMove160), (EN.Certificate.SharedKeys.v19059,
      maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 80), mark28, mark80, template168, [
       (EN.Certificate.SharedKeys.v04294, maskMove6)]⟩,
     ⟨(blockIndex 28), (blockIndex 81), mark28, mark81, template169, [
       (EN.Certificate.SharedKeys.v16889, maskMove159), (EN.Certificate.SharedKeys.v19074,
       maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 82), mark28, mark82, template168, [
       (EN.Certificate.SharedKeys.v04299, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 83), mark28, mark83, template169, [
       (EN.Certificate.SharedKeys.v16884, maskMove159), (EN.Certificate.SharedKeys.v19067,
       maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 84), mark28, mark84, template168, [
       (EN.Certificate.SharedKeys.v04304, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 85), mark28, mark85, template169, [
       (EN.Certificate.SharedKeys.v16890, maskMove160), (EN.Certificate.SharedKeys.v19080,
       maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 86), mark28, mark86, template168, [
       (EN.Certificate.SharedKeys.v04275, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 87), mark28, mark87, template169, [
       (EN.Certificate.SharedKeys.v16887, maskMove160), (EN.Certificate.SharedKeys.v19092,
       maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 88), mark28, mark88, template168, [
       (EN.Certificate.SharedKeys.v04282, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 89), mark28, mark89, template169, [
       (EN.Certificate.SharedKeys.v16881, maskMove160), (EN.Certificate.SharedKeys.v19085,
       maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 90), mark28, mark90, template169, [
       (EN.Certificate.SharedKeys.v16891, maskMove160), (EN.Certificate.SharedKeys.v19093,
       maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 91), mark28, mark91, template170, [
       (EN.Certificate.SharedKeys.v16975, maskMove162), (EN.Certificate.SharedKeys.v19150,
       maskMove909)]⟩,
     ⟨(blockIndex 28), (blockIndex 92), mark28, mark92, template170, [
       (EN.Certificate.SharedKeys.v16996, maskMove162), (EN.Certificate.SharedKeys.v19174,
       maskMove909)]⟩,
     ⟨(blockIndex 28), (blockIndex 93), mark28, mark93, template170, [
       (EN.Certificate.SharedKeys.v16983, maskMove162), (EN.Certificate.SharedKeys.v19167,
       maskMove909)]⟩,
     ⟨(blockIndex 28), (blockIndex 94), mark28, mark94, template170, [
       (EN.Certificate.SharedKeys.v17001, maskMove162), (EN.Certificate.SharedKeys.v19180,
       maskMove909)]⟩,
     ⟨(blockIndex 28), (blockIndex 95), mark28, mark95, template170, [
       (EN.Certificate.SharedKeys.v16990, maskMove162), (EN.Certificate.SharedKeys.v19159,
       maskMove909)]⟩,
     ⟨(blockIndex 28), (blockIndex 96), mark28, mark96, template170, [
       (EN.Certificate.SharedKeys.v17008, maskMove162), (EN.Certificate.SharedKeys.v19192,
       maskMove909)]⟩,
     ⟨(blockIndex 28), (blockIndex 97), mark28, mark97, template170, [
       (EN.Certificate.SharedKeys.v17005, maskMove162), (EN.Certificate.SharedKeys.v19185,
       maskMove909)]⟩,
     ⟨(blockIndex 28), (blockIndex 98), mark28, mark98, template170, [
       (EN.Certificate.SharedKeys.v17010, maskMove162), (EN.Certificate.SharedKeys.v19193,
       maskMove909)]⟩,
     ⟨(blockIndex 28), (blockIndex 99), mark28, mark99, template171, [
       (EN.Certificate.SharedKeys.v16972, maskMove167), (EN.Certificate.SharedKeys.v19557,
       maskMove914)]⟩,
     ⟨(blockIndex 28), (blockIndex 100), mark28, mark100, template171, [
       (EN.Certificate.SharedKeys.v16996, maskMove167), (EN.Certificate.SharedKeys.v19574,
       maskMove914)]⟩,
     ⟨(blockIndex 28), (blockIndex 101), mark28, mark101, template171, [
       (EN.Certificate.SharedKeys.v16995, maskMove167), (EN.Certificate.SharedKeys.v19566,
       maskMove914)]⟩,
     ⟨(blockIndex 28), (blockIndex 102), mark28, mark102, template171, [
       (EN.Certificate.SharedKeys.v16997, maskMove167), (EN.Certificate.SharedKeys.v19581,
       maskMove914)]⟩,
     ⟨(blockIndex 28), (blockIndex 103), mark28, mark103, template171, [
       (EN.Certificate.SharedKeys.v16993, maskMove167), (EN.Certificate.SharedKeys.v19599,
       maskMove914)]⟩,
     ⟨(blockIndex 28), (blockIndex 104), mark28, mark104, template171, [
       (EN.Certificate.SharedKeys.v16980, maskMove167), (EN.Certificate.SharedKeys.v19592,
       maskMove914)]⟩,
     ⟨(blockIndex 28), (blockIndex 105), mark28, mark105, template171, [
       (EN.Certificate.SharedKeys.v16987, maskMove167), (EN.Certificate.SharedKeys.v19587,
       maskMove914)]⟩,
     ⟨(blockIndex 28), (blockIndex 106), mark28, mark106, template171, [
       (EN.Certificate.SharedKeys.v16998, maskMove167), (EN.Certificate.SharedKeys.v19600,
       maskMove914)]⟩,
     ⟨(blockIndex 28), (blockIndex 107), mark28, mark107, template172, [
       (EN.Certificate.SharedKeys.v17256, maskMove171), (EN.Certificate.SharedKeys.v19668,
       maskMove916)]⟩,
     ⟨(blockIndex 28), (blockIndex 108), mark28, mark108, template172, [
       (EN.Certificate.SharedKeys.v17270, maskMove169), (EN.Certificate.SharedKeys.v19695,
       maskMove916)]⟩,
     ⟨(blockIndex 28), (blockIndex 109), mark28, mark109, template172, [
       (EN.Certificate.SharedKeys.v17265, maskMove169), (EN.Certificate.SharedKeys.v19687,
       maskMove916)]⟩,
     ⟨(blockIndex 28), (blockIndex 110), mark28, mark110, template172, [
       (EN.Certificate.SharedKeys.v17271, maskMove171), (EN.Certificate.SharedKeys.v19702,
       maskMove916)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4544
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4576


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 111), mark28, mark111, template172, [
      (EN.Certificate.SharedKeys.v17265, maskMove170), (EN.Certificate.SharedKeys.v19678,
      maskMove916)]⟩,
     ⟨(blockIndex 28), (blockIndex 112), mark28, mark112, template172, [
       (EN.Certificate.SharedKeys.v17268, maskMove171), (EN.Certificate.SharedKeys.v19720,
       maskMove916)]⟩,
     ⟨(blockIndex 28), (blockIndex 113), mark28, mark113, template172, [
       (EN.Certificate.SharedKeys.v17261, maskMove171), (EN.Certificate.SharedKeys.v19713,
       maskMove916)]⟩,
     ⟨(blockIndex 28), (blockIndex 114), mark28, mark114, template172, [
       (EN.Certificate.SharedKeys.v17261, maskMove172), (EN.Certificate.SharedKeys.v19708,
       maskMove916)]⟩,
     ⟨(blockIndex 28), (blockIndex 115), mark28, mark115, template172, [
       (EN.Certificate.SharedKeys.v17272, maskMove171), (EN.Certificate.SharedKeys.v19721,
       maskMove916)]⟩,
     ⟨(blockIndex 28), (blockIndex 116), mark28, mark116, template142, [
       (EN.Certificate.SharedKeys.v18843, maskMove210), (EN.Certificate.SharedKeys.v20826,
       maskMove945)]⟩,
     ⟨(blockIndex 28), (blockIndex 117), mark28, mark117, template142, [
       (EN.Certificate.SharedKeys.v18849, maskMove208), (EN.Certificate.SharedKeys.v20833,
       maskMove945)]⟩,
     ⟨(blockIndex 28), (blockIndex 118), mark28, mark118, template142, [
       (EN.Certificate.SharedKeys.v18850, maskMove209), (EN.Certificate.SharedKeys.v20834,
       maskMove946)]⟩,
     ⟨(blockIndex 28), (blockIndex 119), mark28, mark119, template142, [
       (EN.Certificate.SharedKeys.v18851, maskMove210), (EN.Certificate.SharedKeys.v20840,
       maskMove945)]⟩,
     ⟨(blockIndex 28), (blockIndex 120), mark28, mark120, template142, [
       (EN.Certificate.SharedKeys.v18846, maskMove210), (EN.Certificate.SharedKeys.v20844,
       maskMove945)]⟩,
     ⟨(blockIndex 28), (blockIndex 121), mark28, mark121, template142, [
       (EN.Certificate.SharedKeys.v18847, maskMove210), (EN.Certificate.SharedKeys.v20845,
       maskMove945)]⟩,
     ⟨(blockIndex 28), (blockIndex 122), mark28, mark122, template142, [
       (EN.Certificate.SharedKeys.v18852, maskMove210), (EN.Certificate.SharedKeys.v20847,
       maskMove945)]⟩,
     ⟨(blockIndex 28), (blockIndex 123), mark28, mark123, template142, [
       (EN.Certificate.SharedKeys.v18853, maskMove210), (EN.Certificate.SharedKeys.v20848,
       maskMove945)]⟩,
     ⟨(blockIndex 28), (blockIndex 124), mark28, mark124, template143, [
       (EN.Certificate.SharedKeys.v18890, maskMove213), (EN.Certificate.SharedKeys.v20861,
       maskMove951)]⟩,
     ⟨(blockIndex 28), (blockIndex 125), mark28, mark125, template143, [
       (EN.Certificate.SharedKeys.v18902, maskMove213), (EN.Certificate.SharedKeys.v20868,
       maskMove951)]⟩,
     ⟨(blockIndex 28), (blockIndex 126), mark28, mark126, template143, [
       (EN.Certificate.SharedKeys.v18903, maskMove214), (EN.Certificate.SharedKeys.v20869,
       maskMove952)]⟩,
     ⟨(blockIndex 28), (blockIndex 127), mark28, mark127, template143, [
       (EN.Certificate.SharedKeys.v18908, maskMove213), (EN.Certificate.SharedKeys.v20872,
       maskMove951)]⟩,
     ⟨(blockIndex 28), (blockIndex 128), mark28, mark128, template143, [
       (EN.Certificate.SharedKeys.v18896, maskMove213), (EN.Certificate.SharedKeys.v20863,
       maskMove953)]⟩,
     ⟨(blockIndex 28), (blockIndex 129), mark28, mark129, template143, [
       (EN.Certificate.SharedKeys.v18911, maskMove213), (EN.Certificate.SharedKeys.v20874,
       maskMove951)]⟩,
     ⟨(blockIndex 28), (blockIndex 130), mark28, mark130, template143, [
       (EN.Certificate.SharedKeys.v18912, maskMove213), (EN.Certificate.SharedKeys.v20875,
       maskMove951)]⟩,
     ⟨(blockIndex 28), (blockIndex 131), mark28, mark131, template143, [
       (EN.Certificate.SharedKeys.v18914, maskMove213), (EN.Certificate.SharedKeys.v20877,
       maskMove951)]⟩,
     ⟨(blockIndex 28), (blockIndex 132), mark28, mark132, template143, [
       (EN.Certificate.SharedKeys.v18915, maskMove213), (EN.Certificate.SharedKeys.v20878,
       maskMove951)]⟩,
     ⟨(blockIndex 28), (blockIndex 133), mark28, mark133, template144, [
       (EN.Certificate.SharedKeys.v18888, maskMove225), (EN.Certificate.SharedKeys.v20957,
       maskMove964)]⟩,
     ⟨(blockIndex 28), (blockIndex 134), mark28, mark134, template144, [
       (EN.Certificate.SharedKeys.v18902, maskMove225), (EN.Certificate.SharedKeys.v20965,
       maskMove964)]⟩,
     ⟨(blockIndex 28), (blockIndex 135), mark28, mark135, template144, [
       (EN.Certificate.SharedKeys.v18903, maskMove225), (EN.Certificate.SharedKeys.v20966,
       maskMove965)]⟩,
     ⟨(blockIndex 28), (blockIndex 136), mark28, mark136, template144, [
       (EN.Certificate.SharedKeys.v18904, maskMove225), (EN.Certificate.SharedKeys.v20973,
       maskMove964)]⟩,
     ⟨(blockIndex 28), (blockIndex 137), mark28, mark137, template144, [
       (EN.Certificate.SharedKeys.v18899, maskMove225), (EN.Certificate.SharedKeys.v20982,
       maskMove964)]⟩,
     ⟨(blockIndex 28), (blockIndex 138), mark28, mark138, template144, [
       (EN.Certificate.SharedKeys.v18900, maskMove225), (EN.Certificate.SharedKeys.v20983,
       maskMove964)]⟩,
     ⟨(blockIndex 28), (blockIndex 139), mark28, mark139, template144, [
       (EN.Certificate.SharedKeys.v18894, maskMove225), (EN.Certificate.SharedKeys.v20978,
       maskMove964)]⟩,
     ⟨(blockIndex 28), (blockIndex 140), mark28, mark140, template144, [
       (EN.Certificate.SharedKeys.v18905, maskMove225), (EN.Certificate.SharedKeys.v20985,
       maskMove964)]⟩,
     ⟨(blockIndex 28), (blockIndex 141), mark28, mark141, template144, [
       (EN.Certificate.SharedKeys.v18906, maskMove225), (EN.Certificate.SharedKeys.v20986,
       maskMove964)]⟩,
     ⟨(blockIndex 28), (blockIndex 142), mark28, mark142, template145, [
       (EN.Certificate.SharedKeys.v19357, maskMove231), (EN.Certificate.SharedKeys.v21000,
       maskMove970)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4576
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4608


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 143), mark28, mark143, template145, [
      (EN.Certificate.SharedKeys.v19370, maskMove229), (EN.Certificate.SharedKeys.v21008,
      maskMove970)]⟩,
     ⟨(blockIndex 28), (blockIndex 144), mark28, mark144, template145, [
       (EN.Certificate.SharedKeys.v19371, maskMove230), (EN.Certificate.SharedKeys.v21009,
       maskMove971)]⟩,
     ⟨(blockIndex 28), (blockIndex 145), mark28, mark145, template145, [
       (EN.Certificate.SharedKeys.v19372, maskMove231), (EN.Certificate.SharedKeys.v21013,
       maskMove970)]⟩,
     ⟨(blockIndex 28), (blockIndex 146), mark28, mark146, template145, [
       (EN.Certificate.SharedKeys.v19364, maskMove229), (EN.Certificate.SharedKeys.v21002,
       maskMove972)]⟩,
     ⟨(blockIndex 28), (blockIndex 147), mark28, mark147, template145, [
       (EN.Certificate.SharedKeys.v19367, maskMove231), (EN.Certificate.SharedKeys.v21018,
       maskMove970)]⟩,
     ⟨(blockIndex 28), (blockIndex 148), mark28, mark148, template145, [
       (EN.Certificate.SharedKeys.v19368, maskMove231), (EN.Certificate.SharedKeys.v21019,
       maskMove970)]⟩,
     ⟨(blockIndex 28), (blockIndex 149), mark28, mark149, template145, [
       (EN.Certificate.SharedKeys.v19361, maskMove231), (EN.Certificate.SharedKeys.v21016,
       maskMove970)]⟩,
     ⟨(blockIndex 28), (blockIndex 150), mark28, mark150, template145, [
       (EN.Certificate.SharedKeys.v19373, maskMove231), (EN.Certificate.SharedKeys.v21021,
       maskMove970)]⟩,
     ⟨(blockIndex 28), (blockIndex 151), mark28, mark151, template145, [
       (EN.Certificate.SharedKeys.v19374, maskMove231), (EN.Certificate.SharedKeys.v21022,
       maskMove970)]⟩,
     ⟨(blockIndex 28), (blockIndex 152), mark28, mark152, template146, [
       (EN.Certificate.SharedKeys.v04261, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 153), mark28, mark153, template147, [
       (EN.Certificate.SharedKeys.v17033, maskMove296), (EN.Certificate.SharedKeys.v20119,
       maskMove1056)]⟩,
     ⟨(blockIndex 28), (blockIndex 154), mark28, mark154, template146, [
       (EN.Certificate.SharedKeys.v04293, maskMove6)]⟩,
     ⟨(blockIndex 28), (blockIndex 155), mark28, mark155, template147, [
       (EN.Certificate.SharedKeys.v17042, maskMove296), (EN.Certificate.SharedKeys.v20129,
       maskMove1054)]⟩,
     ⟨(blockIndex 28), (blockIndex 156), mark28, mark156, template146, [
       (EN.Certificate.SharedKeys.v04298, maskMove7)]⟩,
     ⟨(blockIndex 28), (blockIndex 157), mark28, mark157, template147, [
       (EN.Certificate.SharedKeys.v17043, maskMove296), (EN.Certificate.SharedKeys.v20130,
       maskMove1055)]⟩,
     ⟨(blockIndex 28), (blockIndex 158), mark28, mark158, template146, [
       (EN.Certificate.SharedKeys.v04303, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 159), mark28, mark159, template147, [
       (EN.Certificate.SharedKeys.v17041, maskMove296), (EN.Certificate.SharedKeys.v20124,
       maskMove1054)]⟩,
     ⟨(blockIndex 28), (blockIndex 160), mark28, mark160, template146, [
       (EN.Certificate.SharedKeys.v04274, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 161), mark28, mark161, template147, [
       (EN.Certificate.SharedKeys.v17038, maskMove296), (EN.Certificate.SharedKeys.v20127,
       maskMove1056)]⟩,
     ⟨(blockIndex 28), (blockIndex 162), mark28, mark162, template146, [
       (EN.Certificate.SharedKeys.v04281, maskMove8)]⟩,
     ⟨(blockIndex 28), (blockIndex 163), mark28, mark163, template147, [
       (EN.Certificate.SharedKeys.v17039, maskMove296), (EN.Certificate.SharedKeys.v20128,
       maskMove1056)]⟩,
     ⟨(blockIndex 28), (blockIndex 164), mark28, mark164, template147, [
       (EN.Certificate.SharedKeys.v17044, maskMove296), (EN.Certificate.SharedKeys.v20131,
       maskMove1056)]⟩,
     ⟨(blockIndex 28), (blockIndex 165), mark28, mark165, template148, [
       (EN.Certificate.SharedKeys.v17297, maskMove302), (EN.Certificate.SharedKeys.v20171,
       maskMove1059)]⟩,
     ⟨(blockIndex 28), (blockIndex 166), mark28, mark166, template148, [
       (EN.Certificate.SharedKeys.v17306, maskMove302), (EN.Certificate.SharedKeys.v20190,
       maskMove1059)]⟩,
     ⟨(blockIndex 28), (blockIndex 167), mark28, mark167, template148, [
       (EN.Certificate.SharedKeys.v17307, maskMove302), (EN.Certificate.SharedKeys.v20191,
       maskMove1060)]⟩,
     ⟨(blockIndex 28), (blockIndex 168), mark28, mark168, template148, [
       (EN.Certificate.SharedKeys.v17305, maskMove302), (EN.Certificate.SharedKeys.v20184,
       maskMove1059)]⟩,
     ⟨(blockIndex 28), (blockIndex 169), mark28, mark169, template148, [
       (EN.Certificate.SharedKeys.v17305, maskMove303), (EN.Certificate.SharedKeys.v20178,
       maskMove1059)]⟩,
     ⟨(blockIndex 28), (blockIndex 170), mark28, mark170, template148, [
       (EN.Certificate.SharedKeys.v17302, maskMove302), (EN.Certificate.SharedKeys.v20198,
       maskMove1059)]⟩,
     ⟨(blockIndex 28), (blockIndex 171), mark28, mark171, template148, [
       (EN.Certificate.SharedKeys.v17303, maskMove302), (EN.Certificate.SharedKeys.v20199,
       maskMove1059)]⟩,
     ⟨(blockIndex 28), (blockIndex 172), mark28, mark172, template148, [
       (EN.Certificate.SharedKeys.v17308, maskMove302), (EN.Certificate.SharedKeys.v20201,
       maskMove1059)]⟩,
     ⟨(blockIndex 28), (blockIndex 173), mark28, mark173, template149, [
       (EN.Certificate.SharedKeys.v17137, maskMove315), (EN.Certificate.SharedKeys.v20169,
       maskMove1071)]⟩,
     ⟨(blockIndex 28), (blockIndex 174), mark28, mark174, template149, [
       (EN.Certificate.SharedKeys.v17152, maskMove315), (EN.Certificate.SharedKeys.v20190,
       maskMove1071)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4608
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4640


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 175), mark28, mark175, template149, [
      (EN.Certificate.SharedKeys.v17153, maskMove315), (EN.Certificate.SharedKeys.v20191,
      maskMove1071)]⟩,
     ⟨(blockIndex 28), (blockIndex 176), mark28, mark176, template149, [
       (EN.Certificate.SharedKeys.v17151, maskMove315), (EN.Certificate.SharedKeys.v20189,
       maskMove1071)]⟩,
     ⟨(blockIndex 28), (blockIndex 177), mark28, mark177, template149, [
       (EN.Certificate.SharedKeys.v17148, maskMove315), (EN.Certificate.SharedKeys.v20187,
       maskMove1071)]⟩,
     ⟨(blockIndex 28), (blockIndex 178), mark28, mark178, template149, [
       (EN.Certificate.SharedKeys.v17149, maskMove315), (EN.Certificate.SharedKeys.v20188,
       maskMove1071)]⟩,
     ⟨(blockIndex 28), (blockIndex 179), mark28, mark179, template149, [
       (EN.Certificate.SharedKeys.v17143, maskMove315), (EN.Certificate.SharedKeys.v20176,
       maskMove1071)]⟩,
     ⟨(blockIndex 28), (blockIndex 180), mark28, mark180, template149, [
       (EN.Certificate.SharedKeys.v17154, maskMove315), (EN.Certificate.SharedKeys.v20192,
       maskMove1071)]⟩,
     ⟨(blockIndex 28), (blockIndex 181), mark28, mark181, template150, [
       (EN.Certificate.SharedKeys.v17354, maskMove324), (EN.Certificate.SharedKeys.v20439,
       maskMove1077)]⟩,
     ⟨(blockIndex 28), (blockIndex 182), mark28, mark182, template150, [
       (EN.Certificate.SharedKeys.v17372, maskMove324), (EN.Certificate.SharedKeys.v20457,
       maskMove1075)]⟩,
     ⟨(blockIndex 28), (blockIndex 183), mark28, mark183, template150, [
       (EN.Certificate.SharedKeys.v17373, maskMove324), (EN.Certificate.SharedKeys.v20458,
       maskMove1076)]⟩,
     ⟨(blockIndex 28), (blockIndex 184), mark28, mark184, template150, [
       (EN.Certificate.SharedKeys.v17371, maskMove324), (EN.Certificate.SharedKeys.v20452,
       maskMove1075)]⟩,
     ⟨(blockIndex 28), (blockIndex 185), mark28, mark185, template150, [
       (EN.Certificate.SharedKeys.v17370, maskMove324), (EN.Certificate.SharedKeys.v20446,
       maskMove1075)]⟩,
     ⟨(blockIndex 28), (blockIndex 186), mark28, mark186, template150, [
       (EN.Certificate.SharedKeys.v17367, maskMove324), (EN.Certificate.SharedKeys.v20455,
       maskMove1077)]⟩,
     ⟨(blockIndex 28), (blockIndex 187), mark28, mark187, template150, [
       (EN.Certificate.SharedKeys.v17368, maskMove324), (EN.Certificate.SharedKeys.v20456,
       maskMove1077)]⟩,
     ⟨(blockIndex 28), (blockIndex 188), mark28, mark188, template150, [
       (EN.Certificate.SharedKeys.v17361, maskMove324), (EN.Certificate.SharedKeys.v20443,
       maskMove1077)]⟩,
     ⟨(blockIndex 28), (blockIndex 189), mark28, mark189, template150, [
       (EN.Certificate.SharedKeys.v17374, maskMove324), (EN.Certificate.SharedKeys.v20459,
       maskMove1077)]⟩,
     ⟨(blockIndex 28), (blockIndex 190), mark28, mark190, template151, [
       (EN.Certificate.SharedKeys.v19054, maskMove366), (EN.Certificate.SharedKeys.v21101,
       maskMove1103)]⟩,
     ⟨(blockIndex 28), (blockIndex 191), mark28, mark191, template151, [
       (EN.Certificate.SharedKeys.v19065, maskMove366), (EN.Certificate.SharedKeys.v21109,
       maskMove1102)]⟩,
     ⟨(blockIndex 28), (blockIndex 192), mark28, mark192, template151, [
       (EN.Certificate.SharedKeys.v19067, maskMove366), (EN.Certificate.SharedKeys.v21111,
       maskMove1103)]⟩,
     ⟨(blockIndex 28), (blockIndex 193), mark28, mark193, template151, [
       (EN.Certificate.SharedKeys.v19066, maskMove366), (EN.Certificate.SharedKeys.v21110,
       maskMove1103)]⟩,
     ⟨(blockIndex 28), (blockIndex 194), mark28, mark194, template151, [
       (EN.Certificate.SharedKeys.v19062, maskMove366), (EN.Certificate.SharedKeys.v21106,
       maskMove1103)]⟩,
     ⟨(blockIndex 28), (blockIndex 195), mark28, mark195, template151, [
       (EN.Certificate.SharedKeys.v19063, maskMove366), (EN.Certificate.SharedKeys.v21108,
       maskMove1103)]⟩,
     ⟨(blockIndex 28), (blockIndex 196), mark28, mark196, template151, [
       (EN.Certificate.SharedKeys.v19068, maskMove366), (EN.Certificate.SharedKeys.v21112,
       maskMove1103)]⟩,
     ⟨(blockIndex 28), (blockIndex 197), mark28, mark197, template151, [
       (EN.Certificate.SharedKeys.v19069, maskMove366), (EN.Certificate.SharedKeys.v21113,
       maskMove1103)]⟩,
     ⟨(blockIndex 28), (blockIndex 198), mark28, mark198, template152, [
       (EN.Certificate.SharedKeys.v19551, maskMove369), (EN.Certificate.SharedKeys.v21136,
       maskMove1106)]⟩,
     ⟨(blockIndex 28), (blockIndex 199), mark28, mark199, template152, [
       (EN.Certificate.SharedKeys.v19564, maskMove369), (EN.Certificate.SharedKeys.v21144,
       maskMove1106)]⟩,
     ⟨(blockIndex 28), (blockIndex 200), mark28, mark200, template152, [
       (EN.Certificate.SharedKeys.v19566, maskMove369), (EN.Certificate.SharedKeys.v21152,
       maskMove1107)]⟩,
     ⟨(blockIndex 28), (blockIndex 201), mark28, mark201, template152, [
       (EN.Certificate.SharedKeys.v19565, maskMove369), (EN.Certificate.SharedKeys.v21149,
       maskMove1106)]⟩,
     ⟨(blockIndex 28), (blockIndex 202), mark28, mark202, template152, [
       (EN.Certificate.SharedKeys.v19563, maskMove369), (EN.Certificate.SharedKeys.v21139,
       maskMove1107)]⟩,
     ⟨(blockIndex 28), (blockIndex 203), mark28, mark203, template152, [
       (EN.Certificate.SharedKeys.v19560, maskMove369), (EN.Certificate.SharedKeys.v21155,
       maskMove1106)]⟩,
     ⟨(blockIndex 28), (blockIndex 204), mark28, mark204, template152, [
       (EN.Certificate.SharedKeys.v19561, maskMove369), (EN.Certificate.SharedKeys.v21157,
       maskMove1106)]⟩,
     ⟨(blockIndex 28), (blockIndex 205), mark28, mark205, template152, [
       (EN.Certificate.SharedKeys.v19567, maskMove369), (EN.Certificate.SharedKeys.v21158,
       maskMove1106)]⟩,
     ⟨(blockIndex 28), (blockIndex 206), mark28, mark206, template152, [
       (EN.Certificate.SharedKeys.v19568, maskMove369), (EN.Certificate.SharedKeys.v21160,
       maskMove1106)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4640
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4672


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 207), mark28, mark207, template153, [
      (EN.Certificate.SharedKeys.v19145, maskMove375), (EN.Certificate.SharedKeys.v21133,
      maskMove1116)]⟩,
     ⟨(blockIndex 28), (blockIndex 208), mark28, mark208, template153, [
       (EN.Certificate.SharedKeys.v19165, maskMove375), (EN.Certificate.SharedKeys.v21144,
       maskMove1116)]⟩,
     ⟨(blockIndex 28), (blockIndex 209), mark28, mark209, template153, [
       (EN.Certificate.SharedKeys.v19167, maskMove375), (EN.Certificate.SharedKeys.v21146,
       maskMove1116)]⟩,
     ⟨(blockIndex 28), (blockIndex 210), mark28, mark210, template153, [
       (EN.Certificate.SharedKeys.v19166, maskMove375), (EN.Certificate.SharedKeys.v21145,
       maskMove1116)]⟩,
     ⟨(blockIndex 28), (blockIndex 211), mark28, mark211, template153, [
       (EN.Certificate.SharedKeys.v19162, maskMove375), (EN.Certificate.SharedKeys.v21142,
       maskMove1116)]⟩,
     ⟨(blockIndex 28), (blockIndex 212), mark28, mark212, template153, [
       (EN.Certificate.SharedKeys.v19163, maskMove375), (EN.Certificate.SharedKeys.v21143,
       maskMove1117)]⟩,
     ⟨(blockIndex 28), (blockIndex 213), mark28, mark213, template153, [
       (EN.Certificate.SharedKeys.v19154, maskMove375), (EN.Certificate.SharedKeys.v21133,
       maskMove1117)]⟩,
     ⟨(blockIndex 28), (blockIndex 214), mark28, mark214, template153, [
       (EN.Certificate.SharedKeys.v19168, maskMove375), (EN.Certificate.SharedKeys.v21144,
       maskMove1117)]⟩,
     ⟨(blockIndex 28), (blockIndex 215), mark28, mark215, template153, [
       (EN.Certificate.SharedKeys.v19169, maskMove375), (EN.Certificate.SharedKeys.v21145,
       maskMove1117)]⟩,
     ⟨(blockIndex 28), (blockIndex 216), mark28, mark216, template154, [
       (EN.Certificate.SharedKeys.v19662, maskMove378), (EN.Certificate.SharedKeys.v21260,
       maskMove1122)]⟩,
     ⟨(blockIndex 28), (blockIndex 217), mark28, mark217, template154, [
       (EN.Certificate.SharedKeys.v19685, maskMove378), (EN.Certificate.SharedKeys.v21267,
       maskMove1120)]⟩,
     ⟨(blockIndex 28), (blockIndex 218), mark28, mark218, template154, [
       (EN.Certificate.SharedKeys.v19687, maskMove378), (EN.Certificate.SharedKeys.v21269,
       maskMove1122)]⟩,
     ⟨(blockIndex 28), (blockIndex 219), mark28, mark219, template154, [
       (EN.Certificate.SharedKeys.v19686, maskMove378), (EN.Certificate.SharedKeys.v21268,
       maskMove1122)]⟩,
     ⟨(blockIndex 28), (blockIndex 220), mark28, mark220, template154, [
       (EN.Certificate.SharedKeys.v19684, maskMove378), (EN.Certificate.SharedKeys.v21263,
       maskMove1121)]⟩,
     ⟨(blockIndex 28), (blockIndex 221), mark28, mark221, template154, [
       (EN.Certificate.SharedKeys.v19681, maskMove378), (EN.Certificate.SharedKeys.v21265,
       maskMove1122)]⟩,
     ⟨(blockIndex 28), (blockIndex 222), mark28, mark222, template154, [
       (EN.Certificate.SharedKeys.v19682, maskMove378), (EN.Certificate.SharedKeys.v21266,
       maskMove1124)]⟩,
     ⟨(blockIndex 28), (blockIndex 223), mark28, mark223, template154, [
       (EN.Certificate.SharedKeys.v19672, maskMove378), (EN.Certificate.SharedKeys.v21260,
       maskMove1124)]⟩,
     ⟨(blockIndex 28), (blockIndex 224), mark28, mark224, template154, [
       (EN.Certificate.SharedKeys.v19688, maskMove378), (EN.Certificate.SharedKeys.v21267,
       maskMove1125)]⟩,
     ⟨(blockIndex 28), (blockIndex 225), mark28, mark225, template154, [
       (EN.Certificate.SharedKeys.v19689, maskMove378), (EN.Certificate.SharedKeys.v21268,
       maskMove1124)]⟩,
     ⟨(blockIndex 28), (blockIndex 226), mark28, mark226, template173, [
       (EN.Certificate.SharedKeys.v19055, maskMove491), (EN.Certificate.SharedKeys.v21103,
       maskMove1227)]⟩,
     ⟨(blockIndex 28), (blockIndex 227), mark28, mark227, template173, [
       (EN.Certificate.SharedKeys.v19074, maskMove491), (EN.Certificate.SharedKeys.v21123,
       maskMove1226)]⟩,
     ⟨(blockIndex 28), (blockIndex 228), mark28, mark228, template173, [
       (EN.Certificate.SharedKeys.v19072, maskMove491), (EN.Certificate.SharedKeys.v21111,
       maskMove1226)]⟩,
     ⟨(blockIndex 28), (blockIndex 229), mark28, mark229, template173, [
       (EN.Certificate.SharedKeys.v19073, maskMove491), (EN.Certificate.SharedKeys.v21118,
       maskMove1226)]⟩,
     ⟨(blockIndex 28), (blockIndex 230), mark28, mark230, template173, [
       (EN.Certificate.SharedKeys.v19070, maskMove491), (EN.Certificate.SharedKeys.v21122,
       maskMove1227)]⟩,
     ⟨(blockIndex 28), (blockIndex 231), mark28, mark231, template173, [
       (EN.Certificate.SharedKeys.v19063, maskMove491), (EN.Certificate.SharedKeys.v21108,
       maskMove1227)]⟩,
     ⟨(blockIndex 28), (blockIndex 232), mark28, mark232, template173, [
       (EN.Certificate.SharedKeys.v19075, maskMove491), (EN.Certificate.SharedKeys.v21124,
       maskMove1227)]⟩,
     ⟨(blockIndex 28), (blockIndex 233), mark28, mark233, template173, [
       (EN.Certificate.SharedKeys.v19076, maskMove491), (EN.Certificate.SharedKeys.v21125,
       maskMove1227)]⟩,
     ⟨(blockIndex 28), (blockIndex 234), mark28, mark234, template174, [
       (EN.Certificate.SharedKeys.v19552, maskMove493), (EN.Certificate.SharedKeys.v21138,
       maskMove1229)]⟩,
     ⟨(blockIndex 28), (blockIndex 235), mark28, mark235, template174, [
       (EN.Certificate.SharedKeys.v19574, maskMove493), (EN.Certificate.SharedKeys.v21154,
       maskMove1230)]⟩,
     ⟨(blockIndex 28), (blockIndex 236), mark28, mark236, template174, [
       (EN.Certificate.SharedKeys.v19572, maskMove493), (EN.Certificate.SharedKeys.v21146,
       maskMove1229)]⟩,
     ⟨(blockIndex 28), (blockIndex 237), mark28, mark237, template174, [
       (EN.Certificate.SharedKeys.v19573, maskMove493), (EN.Certificate.SharedKeys.v21151,
       maskMove1229)]⟩,
     ⟨(blockIndex 28), (blockIndex 238), mark28, mark238, template174, [
       (EN.Certificate.SharedKeys.v19571, maskMove493), (EN.Certificate.SharedKeys.v21141,
       maskMove1230)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4672
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4704


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 239), mark28, mark239, template174, [
      (EN.Certificate.SharedKeys.v19569, maskMove493), (EN.Certificate.SharedKeys.v21165,
      maskMove1229)]⟩,
     ⟨(blockIndex 28), (blockIndex 240), mark28, mark240, template174, [
       (EN.Certificate.SharedKeys.v19561, maskMove493), (EN.Certificate.SharedKeys.v21157,
       maskMove1229)]⟩,
     ⟨(blockIndex 28), (blockIndex 241), mark28, mark241, template174, [
       (EN.Certificate.SharedKeys.v19575, maskMove493), (EN.Certificate.SharedKeys.v21160,
       maskMove1230)]⟩,
     ⟨(blockIndex 28), (blockIndex 242), mark28, mark242, template174, [
       (EN.Certificate.SharedKeys.v19576, maskMove493), (EN.Certificate.SharedKeys.v21166,
       maskMove1229)]⟩,
     ⟨(blockIndex 28), (blockIndex 243), mark28, mark243, template175, [
       (EN.Certificate.SharedKeys.v19146, maskMove498), (EN.Certificate.SharedKeys.v21135,
       maskMove1235)]⟩,
     ⟨(blockIndex 28), (blockIndex 244), mark28, mark244, template175, [
       (EN.Certificate.SharedKeys.v19174, maskMove498), (EN.Certificate.SharedKeys.v21154,
       maskMove1236)]⟩,
     ⟨(blockIndex 28), (blockIndex 245), mark28, mark245, template175, [
       (EN.Certificate.SharedKeys.v19172, maskMove498), (EN.Certificate.SharedKeys.v21152,
       maskMove1236)]⟩,
     ⟨(blockIndex 28), (blockIndex 246), mark28, mark246, template175, [
       (EN.Certificate.SharedKeys.v19173, maskMove498), (EN.Certificate.SharedKeys.v21153,
       maskMove1236)]⟩,
     ⟨(blockIndex 28), (blockIndex 247), mark28, mark247, template175, [
       (EN.Certificate.SharedKeys.v19170, maskMove498), (EN.Certificate.SharedKeys.v21147,
       maskMove1236)]⟩,
     ⟨(blockIndex 28), (blockIndex 248), mark28, mark248, template175, [
       (EN.Certificate.SharedKeys.v19163, maskMove498), (EN.Certificate.SharedKeys.v21143,
       maskMove1236)]⟩,
     ⟨(blockIndex 28), (blockIndex 249), mark28, mark249, template175, [
       (EN.Certificate.SharedKeys.v19155, maskMove498), (EN.Certificate.SharedKeys.v21134,
       maskMove1236)]⟩,
     ⟨(blockIndex 28), (blockIndex 250), mark28, mark250, template175, [
       (EN.Certificate.SharedKeys.v19175, maskMove498), (EN.Certificate.SharedKeys.v21149,
       maskMove1236)]⟩,
     ⟨(blockIndex 28), (blockIndex 251), mark28, mark251, template175, [
       (EN.Certificate.SharedKeys.v19176, maskMove498), (EN.Certificate.SharedKeys.v21150,
       maskMove1236)]⟩,
     ⟨(blockIndex 28), (blockIndex 252), mark28, mark252, template176, [
       (EN.Certificate.SharedKeys.v19663, maskMove500), (EN.Certificate.SharedKeys.v21262,
       maskMove1240)]⟩,
     ⟨(blockIndex 28), (blockIndex 253), mark28, mark253, template176, [
       (EN.Certificate.SharedKeys.v19695, maskMove500), (EN.Certificate.SharedKeys.v21274,
       maskMove1239)]⟩,
     ⟨(blockIndex 28), (blockIndex 254), mark28, mark254, template176, [
       (EN.Certificate.SharedKeys.v19693, maskMove500), (EN.Certificate.SharedKeys.v21269,
       maskMove1238)]⟩,
     ⟨(blockIndex 28), (blockIndex 255), mark28, mark255, template176, [
       (EN.Certificate.SharedKeys.v19694, maskMove500), (EN.Certificate.SharedKeys.v21273,
       maskMove1238)]⟩,
     ⟨(blockIndex 28), (blockIndex 256), mark28, mark256, template176, [
       (EN.Certificate.SharedKeys.v19692, maskMove500), (EN.Certificate.SharedKeys.v21264,
       maskMove1241)]⟩,
     ⟨(blockIndex 28), (blockIndex 257), mark28, mark257, template176, [
       (EN.Certificate.SharedKeys.v19690, maskMove500), (EN.Certificate.SharedKeys.v21270,
       maskMove1242)]⟩,
     ⟨(blockIndex 28), (blockIndex 258), mark28, mark258, template176, [
       (EN.Certificate.SharedKeys.v19682, maskMove500), (EN.Certificate.SharedKeys.v21266,
       maskMove1242)]⟩,
     ⟨(blockIndex 28), (blockIndex 259), mark28, mark259, template176, [
       (EN.Certificate.SharedKeys.v19673, maskMove500), (EN.Certificate.SharedKeys.v21261,
       maskMove1242)]⟩,
     ⟨(blockIndex 28), (blockIndex 260), mark28, mark260, template176, [
       (EN.Certificate.SharedKeys.v19696, maskMove500), (EN.Certificate.SharedKeys.v21268,
       maskMove1243)]⟩,
     ⟨(blockIndex 28), (blockIndex 261), mark28, mark261, template176, [
       (EN.Certificate.SharedKeys.v19697, maskMove500), (EN.Certificate.SharedKeys.v21272,
       maskMove1243)]⟩,
     ⟨(blockIndex 28), (blockIndex 262), mark28, mark262, template155, [
       (EN.Certificate.SharedKeys.v20824, maskMove527), (EN.Certificate.SharedKeys.v21290,
       maskMove1274)]⟩,
     ⟨(blockIndex 28), (blockIndex 263), mark28, mark263, template155, [
       (EN.Certificate.SharedKeys.v20833, maskMove527), (EN.Certificate.SharedKeys.v21295,
       maskMove1272)]⟩,
     ⟨(blockIndex 28), (blockIndex 264), mark28, mark264, template155, [
       (EN.Certificate.SharedKeys.v20834, maskMove527), (EN.Certificate.SharedKeys.v21296,
       maskMove1273)]⟩,
     ⟨(blockIndex 28), (blockIndex 265), mark28, mark265, template155, [
       (EN.Certificate.SharedKeys.v20835, maskMove527), (EN.Certificate.SharedKeys.v21297,
       maskMove1274)]⟩,
     ⟨(blockIndex 28), (blockIndex 266), mark28, mark266, template155, [
       (EN.Certificate.SharedKeys.v20830, maskMove527), (EN.Certificate.SharedKeys.v21292,
       maskMove1274)]⟩,
     ⟨(blockIndex 28), (blockIndex 267), mark28, mark267, template155, [
       (EN.Certificate.SharedKeys.v20831, maskMove527), (EN.Certificate.SharedKeys.v21293,
       maskMove1274)]⟩,
     ⟨(blockIndex 28), (blockIndex 268), mark28, mark268, template155, [
       (EN.Certificate.SharedKeys.v20836, maskMove527), (EN.Certificate.SharedKeys.v21279,
       maskMove1274)]⟩,
     ⟨(blockIndex 28), (blockIndex 269), mark28, mark269, template155, [
       (EN.Certificate.SharedKeys.v20837, maskMove527), (EN.Certificate.SharedKeys.v21280,
       maskMove1275)]⟩,
     ⟨(blockIndex 28), (blockIndex 270), mark28, mark270, template155, [
       (EN.Certificate.SharedKeys.v20838, maskMove527), (EN.Certificate.SharedKeys.v21285,
       maskMove1274)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4704
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4736


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 271), mark28, mark271, template156, [
      (EN.Certificate.SharedKeys.v20954, maskMove531), (EN.Certificate.SharedKeys.v21336,
      maskMove1280)]⟩,
     ⟨(blockIndex 28), (blockIndex 272), mark28, mark272, template156, [
       (EN.Certificate.SharedKeys.v20965, maskMove531), (EN.Certificate.SharedKeys.v21341,
       maskMove1280)]⟩,
     ⟨(blockIndex 28), (blockIndex 273), mark28, mark273, template156, [
       (EN.Certificate.SharedKeys.v20966, maskMove531), (EN.Certificate.SharedKeys.v21342,
       maskMove1281)]⟩,
     ⟨(blockIndex 28), (blockIndex 274), mark28, mark274, template156, [
       (EN.Certificate.SharedKeys.v20967, maskMove531), (EN.Certificate.SharedKeys.v21345,
       maskMove1280)]⟩,
     ⟨(blockIndex 28), (blockIndex 275), mark28, mark275, template156, [
       (EN.Certificate.SharedKeys.v20964, maskMove531), (EN.Certificate.SharedKeys.v21307,
       maskMove1280)]⟩,
     ⟨(blockIndex 28), (blockIndex 276), mark28, mark276, template156, [
       (EN.Certificate.SharedKeys.v20961, maskMove531), (EN.Certificate.SharedKeys.v21347,
       maskMove1280)]⟩,
     ⟨(blockIndex 28), (blockIndex 277), mark28, mark277, template156, [
       (EN.Certificate.SharedKeys.v20962, maskMove531), (EN.Certificate.SharedKeys.v21348,
       maskMove1280)]⟩,
     ⟨(blockIndex 28), (blockIndex 278), mark28, mark278, template156, [
       (EN.Certificate.SharedKeys.v20968, maskMove531), (EN.Certificate.SharedKeys.v21317,
       maskMove1280)]⟩,
     ⟨(blockIndex 28), (blockIndex 279), mark28, mark279, template156, [
       (EN.Certificate.SharedKeys.v20969, maskMove531), (EN.Certificate.SharedKeys.v21318,
       maskMove1281)]⟩,
     ⟨(blockIndex 28), (blockIndex 280), mark28, mark280, template156, [
       (EN.Certificate.SharedKeys.v20970, maskMove531), (EN.Certificate.SharedKeys.v21331,
       maskMove1280)]⟩,
     ⟨(blockIndex 28), (blockIndex 281), mark28, mark281, template157, [
       (EN.Certificate.SharedKeys.v20859, maskMove540), (EN.Certificate.SharedKeys.v21334,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 282), mark28, mark282, template157, [
       (EN.Certificate.SharedKeys.v20868, maskMove540), (EN.Certificate.SharedKeys.v21341,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 283), mark28, mark283, template157, [
       (EN.Certificate.SharedKeys.v20869, maskMove540), (EN.Certificate.SharedKeys.v21342,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 284), mark28, mark284, template157, [
       (EN.Certificate.SharedKeys.v20870, maskMove540), (EN.Certificate.SharedKeys.v21343,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 285), mark28, mark285, template157, [
       (EN.Certificate.SharedKeys.v20865, maskMove540), (EN.Certificate.SharedKeys.v21338,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 286), mark28, mark286, template157, [
       (EN.Certificate.SharedKeys.v20866, maskMove540), (EN.Certificate.SharedKeys.v21339,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 287), mark28, mark287, template157, [
       (EN.Certificate.SharedKeys.v20859, maskMove542), (EN.Certificate.SharedKeys.v21305,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 288), mark28, mark288, template157, [
       (EN.Certificate.SharedKeys.v20868, maskMove542), (EN.Certificate.SharedKeys.v21314,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 289), mark28, mark289, template157, [
       (EN.Certificate.SharedKeys.v20869, maskMove542), (EN.Certificate.SharedKeys.v21315,
       maskMove1299)]⟩,
     ⟨(blockIndex 28), (blockIndex 290), mark28, mark290, template157, [
       (EN.Certificate.SharedKeys.v20870, maskMove542), (EN.Certificate.SharedKeys.v21323,
       maskMove1298)]⟩,
     ⟨(blockIndex 28), (blockIndex 291), mark28, mark291, template158, [
       (EN.Certificate.SharedKeys.v20997, maskMove545), (EN.Certificate.SharedKeys.v21376,
       maskMove1310)]⟩,
     ⟨(blockIndex 28), (blockIndex 292), mark28, mark292, template158, [
       (EN.Certificate.SharedKeys.v21008, maskMove545), (EN.Certificate.SharedKeys.v21381,
       maskMove1308)]⟩,
     ⟨(blockIndex 28), (blockIndex 293), mark28, mark293, template158, [
       (EN.Certificate.SharedKeys.v21009, maskMove545), (EN.Certificate.SharedKeys.v21382,
       maskMove1309)]⟩,
     ⟨(blockIndex 28), (blockIndex 294), mark28, mark294, template158, [
       (EN.Certificate.SharedKeys.v21010, maskMove545), (EN.Certificate.SharedKeys.v21383,
       maskMove1310)]⟩,
     ⟨(blockIndex 28), (blockIndex 295), mark28, mark295, template158, [
       (EN.Certificate.SharedKeys.v21007, maskMove545), (EN.Certificate.SharedKeys.v21359,
       maskMove1308)]⟩,
     ⟨(blockIndex 28), (blockIndex 296), mark28, mark296, template158, [
       (EN.Certificate.SharedKeys.v21004, maskMove545), (EN.Certificate.SharedKeys.v21378,
       maskMove1310)]⟩,
     ⟨(blockIndex 28), (blockIndex 297), mark28, mark297, template158, [
       (EN.Certificate.SharedKeys.v21005, maskMove545), (EN.Certificate.SharedKeys.v21379,
       maskMove1310)]⟩,
     ⟨(blockIndex 28), (blockIndex 298), mark28, mark298, template158, [
       (EN.Certificate.SharedKeys.v20997, maskMove547), (EN.Certificate.SharedKeys.v21357,
       maskMove1310)]⟩,
     ⟨(blockIndex 28), (blockIndex 299), mark28, mark299, template158, [
       (EN.Certificate.SharedKeys.v21008, maskMove547), (EN.Certificate.SharedKeys.v21365,
       maskMove1310)]⟩,
     ⟨(blockIndex 28), (blockIndex 300), mark28, mark300, template158, [
       (EN.Certificate.SharedKeys.v21009, maskMove547), (EN.Certificate.SharedKeys.v21366,
       maskMove1311)]⟩,
     ⟨(blockIndex 28), (blockIndex 301), mark28, mark301, template158, [
       (EN.Certificate.SharedKeys.v21010, maskMove547), (EN.Certificate.SharedKeys.v21371,
       maskMove1310)]⟩,
     ⟨(blockIndex 31), (blockIndex 31), mark31, mark31, template134, [
       (EN.Certificate.SharedKeys.v16058, maskMove94), (EN.Certificate.SharedKeys.v17314,
       maskMove859)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4736
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4768


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 32), mark31, mark32, template136, [
      (EN.Certificate.SharedKeys.v16099, maskMove101), (EN.Certificate.SharedKeys.v17357,
      maskMove861)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), mark31, mark33, template136, [
       (EN.Certificate.SharedKeys.v16105, maskMove97), (EN.Certificate.SharedKeys.v17371,
       maskMove861)]⟩,
     ⟨(blockIndex 31), (blockIndex 35), mark31, mark35, template136, [
       (EN.Certificate.SharedKeys.v16107, maskMove97), (EN.Certificate.SharedKeys.v17377,
       maskMove861)]⟩,
     ⟨(blockIndex 31), (blockIndex 36), mark31, mark36, template136, [
       (EN.Certificate.SharedKeys.v16105, maskMove100), (EN.Certificate.SharedKeys.v17364,
       maskMove861)]⟩,
     ⟨(blockIndex 31), (blockIndex 37), mark31, mark37, template136, [
       (EN.Certificate.SharedKeys.v16102, maskMove101), (EN.Certificate.SharedKeys.v17385,
       maskMove861)]⟩,
     ⟨(blockIndex 31), (blockIndex 39), mark31, mark39, template136, [
       (EN.Certificate.SharedKeys.v16102, maskMove103), (EN.Certificate.SharedKeys.v17381,
       maskMove861)]⟩,
     ⟨(blockIndex 31), (blockIndex 40), mark31, mark40, template137, [
       (EN.Certificate.SharedKeys.v04269, maskMove9)]⟩,
     ⟨(blockIndex 31), (blockIndex 41), mark31, mark41, template138, [
       (EN.Certificate.SharedKeys.v16878, maskMove116), (EN.Certificate.SharedKeys.v19058,
       maskMove868)]⟩,
     ⟨(blockIndex 31), (blockIndex 42), mark31, mark42, template137, [
       (EN.Certificate.SharedKeys.v04305, maskMove6)]⟩,
     ⟨(blockIndex 31), (blockIndex 43), mark31, mark43, template138, [
       (EN.Certificate.SharedKeys.v16885, maskMove115), (EN.Certificate.SharedKeys.v19066,
       maskMove868)]⟩,
     ⟨(blockIndex 31), (blockIndex 44), mark31, mark44, template137, [
       (EN.Certificate.SharedKeys.v04304, maskMove7)]⟩,
     ⟨(blockIndex 31), (blockIndex 45), mark31, mark45, template138, [
       (EN.Certificate.SharedKeys.v16890, maskMove115), (EN.Certificate.SharedKeys.v19073,
       maskMove868)]⟩,
     ⟨(blockIndex 31), (blockIndex 46), mark31, mark46, template137, [
       (EN.Certificate.SharedKeys.v04316, maskMove7)]⟩,
     ⟨(blockIndex 31), (blockIndex 47), mark31, mark47, template138, [
       (EN.Certificate.SharedKeys.v16893, maskMove115), (EN.Certificate.SharedKeys.v19079,
       maskMove868)]⟩,
     ⟨(blockIndex 31), (blockIndex 48), mark31, mark48, template137, [
       (EN.Certificate.SharedKeys.v04289, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 49), mark31, mark49, template138, [
       (EN.Certificate.SharedKeys.v16882, maskMove116), (EN.Certificate.SharedKeys.v19084,
       maskMove868)]⟩,
     ⟨(blockIndex 31), (blockIndex 50), mark31, mark50, template137, [
       (EN.Certificate.SharedKeys.v04288, maskMove9)]⟩,
     ⟨(blockIndex 31), (blockIndex 51), mark31, mark51, template138, [
       (EN.Certificate.SharedKeys.v16888, maskMove116), (EN.Certificate.SharedKeys.v19089,
       maskMove868)]⟩,
     ⟨(blockIndex 31), (blockIndex 52), mark31, mark52, template138, [
       (EN.Certificate.SharedKeys.v16894, maskMove116), (EN.Certificate.SharedKeys.v19090,
       maskMove868)]⟩,
     ⟨(blockIndex 31), (blockIndex 53), mark31, mark53, template139, [
       (EN.Certificate.SharedKeys.v16976, maskMove119), (EN.Certificate.SharedKeys.v19149,
       maskMove871)]⟩,
     ⟨(blockIndex 31), (blockIndex 54), mark31, mark54, template139, [
       (EN.Certificate.SharedKeys.v16984, maskMove119), (EN.Certificate.SharedKeys.v19166,
       maskMove871)]⟩,
     ⟨(blockIndex 31), (blockIndex 55), mark31, mark55, template139, [
       (EN.Certificate.SharedKeys.v16997, maskMove119), (EN.Certificate.SharedKeys.v19173,
       maskMove871)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), mark31, mark56, template139, [
       (EN.Certificate.SharedKeys.v17002, maskMove119), (EN.Certificate.SharedKeys.v19179,
       maskMove871)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), mark31, mark57, template139, [
       (EN.Certificate.SharedKeys.v16991, maskMove119), (EN.Certificate.SharedKeys.v19158,
       maskMove871)]⟩,
     ⟨(blockIndex 31), (blockIndex 58), mark31, mark58, template139, [
       (EN.Certificate.SharedKeys.v17006, maskMove119), (EN.Certificate.SharedKeys.v19184,
       maskMove871)]⟩,
     ⟨(blockIndex 31), (blockIndex 59), mark31, mark59, template139, [
       (EN.Certificate.SharedKeys.v17009, maskMove119), (EN.Certificate.SharedKeys.v19189,
       maskMove871)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), mark31, mark60, template139, [
       (EN.Certificate.SharedKeys.v17012, maskMove119), (EN.Certificate.SharedKeys.v19190,
       maskMove871)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), mark31, mark61, template140, [
       (EN.Certificate.SharedKeys.v16973, maskMove128), (EN.Certificate.SharedKeys.v19556,
       maskMove877)]⟩,
     ⟨(blockIndex 31), (blockIndex 62), mark31, mark62, template140, [
       (EN.Certificate.SharedKeys.v17000, maskMove128), (EN.Certificate.SharedKeys.v19565,
       maskMove877)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), mark31, mark63, template140, [
       (EN.Certificate.SharedKeys.v17001, maskMove128), (EN.Certificate.SharedKeys.v19573,
       maskMove877)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), mark31, mark64, template140, [
       (EN.Certificate.SharedKeys.v17002, maskMove128), (EN.Certificate.SharedKeys.v19580,
       maskMove877)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), mark31, mark65, template140, [
       (EN.Certificate.SharedKeys.v16981, maskMove128), (EN.Certificate.SharedKeys.v19591,
       maskMove877)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4768
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4800


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 66), mark31, mark66, template140, [
      (EN.Certificate.SharedKeys.v16994, maskMove128), (EN.Certificate.SharedKeys.v19596,
      maskMove877)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), mark31, mark67, template140, [
       (EN.Certificate.SharedKeys.v16988, maskMove128), (EN.Certificate.SharedKeys.v19586,
       maskMove877)]⟩,
     ⟨(blockIndex 31), (blockIndex 68), mark31, mark68, template140, [
       (EN.Certificate.SharedKeys.v17003, maskMove128), (EN.Certificate.SharedKeys.v19597,
       maskMove877)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), mark31, mark69, template141, [
       (EN.Certificate.SharedKeys.v17257, maskMove133), (EN.Certificate.SharedKeys.v19667,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), mark31, mark70, template141, [
       (EN.Certificate.SharedKeys.v17266, maskMove131), (EN.Certificate.SharedKeys.v19686,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 71), mark31, mark71, template141, [
       (EN.Certificate.SharedKeys.v17271, maskMove131), (EN.Certificate.SharedKeys.v19694,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), mark31, mark72, template141, [
       (EN.Certificate.SharedKeys.v17274, maskMove131), (EN.Certificate.SharedKeys.v19701,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), mark31, mark73, template141, [
       (EN.Certificate.SharedKeys.v17266, maskMove132), (EN.Certificate.SharedKeys.v19677,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 74), mark31, mark74, template141, [
       (EN.Certificate.SharedKeys.v17262, maskMove133), (EN.Certificate.SharedKeys.v19712,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), mark31, mark75, template141, [
       (EN.Certificate.SharedKeys.v17269, maskMove133), (EN.Certificate.SharedKeys.v19717,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 76), mark31, mark76, template141, [
       (EN.Certificate.SharedKeys.v17262, maskMove134), (EN.Certificate.SharedKeys.v19707,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), mark31, mark77, template141, [
       (EN.Certificate.SharedKeys.v17275, maskMove133), (EN.Certificate.SharedKeys.v19718,
       maskMove880)]⟩,
     ⟨(blockIndex 31), (blockIndex 116), mark31, mark116, template142, [
       (EN.Certificate.SharedKeys.v18844, maskMove210), (EN.Certificate.SharedKeys.v20827,
       maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 117), mark31, mark117, template142, [
       (EN.Certificate.SharedKeys.v18851, maskMove208), (EN.Certificate.SharedKeys.v20835,
       maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 119), mark31, mark119, template142, [
       (EN.Certificate.SharedKeys.v18855, maskMove208), (EN.Certificate.SharedKeys.v20841,
       maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 120), mark31, mark120, template142, [
       (EN.Certificate.SharedKeys.v18848, maskMove210), (EN.Certificate.SharedKeys.v20846,
       maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 122), mark31, mark122, template142, [
       (EN.Certificate.SharedKeys.v18856, maskMove210), (EN.Certificate.SharedKeys.v20851,
       maskMove945)]⟩,
     ⟨(blockIndex 31), (blockIndex 124), mark31, mark124, template143, [
       (EN.Certificate.SharedKeys.v18891, maskMove213), (EN.Certificate.SharedKeys.v20862,
       maskMove951)]⟩,
     ⟨(blockIndex 31), (blockIndex 125), mark31, mark125, template143, [
       (EN.Certificate.SharedKeys.v18904, maskMove213), (EN.Certificate.SharedKeys.v20870,
       maskMove951)]⟩,
     ⟨(blockIndex 31), (blockIndex 127), mark31, mark127, template143, [
       (EN.Certificate.SharedKeys.v18909, maskMove213), (EN.Certificate.SharedKeys.v20873,
       maskMove951)]⟩,
     ⟨(blockIndex 31), (blockIndex 128), mark31, mark128, template143, [
       (EN.Certificate.SharedKeys.v18897, maskMove213), (EN.Certificate.SharedKeys.v20864,
       maskMove953)]⟩,
     ⟨(blockIndex 31), (blockIndex 129), mark31, mark129, template143, [
       (EN.Certificate.SharedKeys.v18913, maskMove213), (EN.Certificate.SharedKeys.v20876,
       maskMove951)]⟩,
     ⟨(blockIndex 31), (blockIndex 131), mark31, mark131, template143, [
       (EN.Certificate.SharedKeys.v18917, maskMove213), (EN.Certificate.SharedKeys.v20879,
       maskMove953)]⟩,
     ⟨(blockIndex 31), (blockIndex 133), mark31, mark133, template144, [
       (EN.Certificate.SharedKeys.v18889, maskMove225), (EN.Certificate.SharedKeys.v20958,
       maskMove964)]⟩,
     ⟨(blockIndex 31), (blockIndex 134), mark31, mark134, template144, [
       (EN.Certificate.SharedKeys.v18908, maskMove225), (EN.Certificate.SharedKeys.v20967,
       maskMove964)]⟩,
     ⟨(blockIndex 31), (blockIndex 136), mark31, mark136, template144, [
       (EN.Certificate.SharedKeys.v18909, maskMove225), (EN.Certificate.SharedKeys.v20974,
       maskMove964)]⟩,
     ⟨(blockIndex 31), (blockIndex 137), mark31, mark137, template144, [
       (EN.Certificate.SharedKeys.v18901, maskMove225), (EN.Certificate.SharedKeys.v20984,
       maskMove964)]⟩,
     ⟨(blockIndex 31), (blockIndex 139), mark31, mark139, template144, [
       (EN.Certificate.SharedKeys.v18895, maskMove225), (EN.Certificate.SharedKeys.v20979,
       maskMove964)]⟩,
     ⟨(blockIndex 31), (blockIndex 140), mark31, mark140, template144, [
       (EN.Certificate.SharedKeys.v18910, maskMove225), (EN.Certificate.SharedKeys.v20989,
       maskMove964)]⟩,
     ⟨(blockIndex 31), (blockIndex 142), mark31, mark142, template145, [
       (EN.Certificate.SharedKeys.v19358, maskMove231), (EN.Certificate.SharedKeys.v21001,
       maskMove970)]⟩,
     ⟨(blockIndex 31), (blockIndex 143), mark31, mark143, template145, [
       (EN.Certificate.SharedKeys.v19372, maskMove229), (EN.Certificate.SharedKeys.v21010,
       maskMove970)]⟩,
     ⟨(blockIndex 31), (blockIndex 145), mark31, mark145, template145, [
       (EN.Certificate.SharedKeys.v19376, maskMove229), (EN.Certificate.SharedKeys.v21014,
       maskMove970)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4800
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4832


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 146), mark31, mark146, template145, [
      (EN.Certificate.SharedKeys.v19365, maskMove229), (EN.Certificate.SharedKeys.v21003,
      maskMove972)]⟩,
     ⟨(blockIndex 31), (blockIndex 147), mark31, mark147, template145, [
       (EN.Certificate.SharedKeys.v19369, maskMove231), (EN.Certificate.SharedKeys.v21020,
       maskMove970)]⟩,
     ⟨(blockIndex 31), (blockIndex 149), mark31, mark149, template145, [
       (EN.Certificate.SharedKeys.v19362, maskMove231), (EN.Certificate.SharedKeys.v21017,
       maskMove970)]⟩,
     ⟨(blockIndex 31), (blockIndex 150), mark31, mark150, template145, [
       (EN.Certificate.SharedKeys.v19377, maskMove231), (EN.Certificate.SharedKeys.v21023,
       maskMove972)]⟩,
     ⟨(blockIndex 31), (blockIndex 152), mark31, mark152, template146, [
       (EN.Certificate.SharedKeys.v04268, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 153), mark31, mark153, template147, [
       (EN.Certificate.SharedKeys.v17034, maskMove296), (EN.Certificate.SharedKeys.v20118,
       maskMove1056)]⟩,
     ⟨(blockIndex 31), (blockIndex 154), mark31, mark154, template146, [
       (EN.Certificate.SharedKeys.v04302, maskMove6)]⟩,
     ⟨(blockIndex 31), (blockIndex 155), mark31, mark155, template147, [
       (EN.Certificate.SharedKeys.v17047, maskMove296), (EN.Certificate.SharedKeys.v20124,
       maskMove1056)]⟩,
     ⟨(blockIndex 31), (blockIndex 158), mark31, mark158, template146, [
       (EN.Certificate.SharedKeys.v04315, maskMove6)]⟩,
     ⟨(blockIndex 31), (blockIndex 159), mark31, mark159, template147, [
       (EN.Certificate.SharedKeys.v17046, maskMove296), (EN.Certificate.SharedKeys.v20123,
       maskMove1054)]⟩,
     ⟨(blockIndex 31), (blockIndex 160), mark31, mark160, template146, [
       (EN.Certificate.SharedKeys.v04287, maskMove8)]⟩,
     ⟨(blockIndex 31), (blockIndex 161), mark31, mark161, template147, [
       (EN.Certificate.SharedKeys.v17040, maskMove296), (EN.Certificate.SharedKeys.v20122,
       maskMove1056)]⟩,
     ⟨(blockIndex 31), (blockIndex 164), mark31, mark164, template147, [
       (EN.Certificate.SharedKeys.v17048, maskMove296), (EN.Certificate.SharedKeys.v20125,
       maskMove1056)]⟩,
     ⟨(blockIndex 31), (blockIndex 165), mark31, mark165, template148, [
       (EN.Certificate.SharedKeys.v17298, maskMove302), (EN.Certificate.SharedKeys.v20170,
       maskMove1059)]⟩,
     ⟨(blockIndex 31), (blockIndex 166), mark31, mark166, template148, [
       (EN.Certificate.SharedKeys.v17311, maskMove302), (EN.Certificate.SharedKeys.v20189,
       maskMove1059)]⟩,
     ⟨(blockIndex 31), (blockIndex 168), mark31, mark168, template148, [
       (EN.Certificate.SharedKeys.v17310, maskMove302), (EN.Certificate.SharedKeys.v20183,
       maskMove1059)]⟩,
     ⟨(blockIndex 31), (blockIndex 169), mark31, mark169, template148, [
       (EN.Certificate.SharedKeys.v17310, maskMove303), (EN.Certificate.SharedKeys.v20177,
       maskMove1059)]⟩,
     ⟨(blockIndex 31), (blockIndex 170), mark31, mark170, template148, [
       (EN.Certificate.SharedKeys.v17304, maskMove302), (EN.Certificate.SharedKeys.v20195,
       maskMove1059)]⟩,
     ⟨(blockIndex 31), (blockIndex 172), mark31, mark172, template148, [
       (EN.Certificate.SharedKeys.v17312, maskMove302), (EN.Certificate.SharedKeys.v20197,
       maskMove1059)]⟩,
     ⟨(blockIndex 31), (blockIndex 173), mark31, mark173, template149, [
       (EN.Certificate.SharedKeys.v17138, maskMove315), (EN.Certificate.SharedKeys.v20168,
       maskMove1071)]⟩,
     ⟨(blockIndex 31), (blockIndex 174), mark31, mark174, template149, [
       (EN.Certificate.SharedKeys.v17157, maskMove315), (EN.Certificate.SharedKeys.v20184,
       maskMove1071)]⟩,
     ⟨(blockIndex 31), (blockIndex 176), mark31, mark176, template149, [
       (EN.Certificate.SharedKeys.v17156, maskMove315), (EN.Certificate.SharedKeys.v20183,
       maskMove1071)]⟩,
     ⟨(blockIndex 31), (blockIndex 177), mark31, mark177, template149, [
       (EN.Certificate.SharedKeys.v17150, maskMove315), (EN.Certificate.SharedKeys.v20182,
       maskMove1071)]⟩,
     ⟨(blockIndex 31), (blockIndex 179), mark31, mark179, template149, [
       (EN.Certificate.SharedKeys.v17144, maskMove315), (EN.Certificate.SharedKeys.v20175,
       maskMove1071)]⟩,
     ⟨(blockIndex 31), (blockIndex 180), mark31, mark180, template149, [
       (EN.Certificate.SharedKeys.v17158, maskMove315), (EN.Certificate.SharedKeys.v20185,
       maskMove1071)]⟩,
     ⟨(blockIndex 31), (blockIndex 181), mark31, mark181, template150, [
       (EN.Certificate.SharedKeys.v17355, maskMove324), (EN.Certificate.SharedKeys.v20438,
       maskMove1077)]⟩,
     ⟨(blockIndex 31), (blockIndex 182), mark31, mark182, template150, [
       (EN.Certificate.SharedKeys.v17378, maskMove324), (EN.Certificate.SharedKeys.v20452,
       maskMove1077)]⟩,
     ⟨(blockIndex 31), (blockIndex 184), mark31, mark184, template150, [
       (EN.Certificate.SharedKeys.v17377, maskMove324), (EN.Certificate.SharedKeys.v20451,
       maskMove1075)]⟩,
     ⟨(blockIndex 31), (blockIndex 185), mark31, mark185, template150, [
       (EN.Certificate.SharedKeys.v17376, maskMove324), (EN.Certificate.SharedKeys.v20445,
       maskMove1075)]⟩,
     ⟨(blockIndex 31), (blockIndex 186), mark31, mark186, template150, [
       (EN.Certificate.SharedKeys.v17369, maskMove324), (EN.Certificate.SharedKeys.v20450,
       maskMove1077)]⟩,
     ⟨(blockIndex 31), (blockIndex 188), mark31, mark188, template150, [
       (EN.Certificate.SharedKeys.v17362, maskMove324), (EN.Certificate.SharedKeys.v20442,
       maskMove1077)]⟩,
     ⟨(blockIndex 31), (blockIndex 189), mark31, mark189, template150, [
       (EN.Certificate.SharedKeys.v17379, maskMove324), (EN.Certificate.SharedKeys.v20453,
       maskMove1077)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4832
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4864


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 190), mark31, mark190, template151, [
      (EN.Certificate.SharedKeys.v19056, maskMove366), (EN.Certificate.SharedKeys.v21102,
      maskMove1103)]⟩,
     ⟨(blockIndex 31), (blockIndex 191), mark31, mark191, template151, [
       (EN.Certificate.SharedKeys.v19078, maskMove366), (EN.Certificate.SharedKeys.v21110,
       maskMove1102)]⟩,
     ⟨(blockIndex 31), (blockIndex 192), mark31, mark192, template151, [
       (EN.Certificate.SharedKeys.v19080, maskMove366), (EN.Certificate.SharedKeys.v21118,
       maskMove1103)]⟩,
     ⟨(blockIndex 31), (blockIndex 193), mark31, mark193, template151, [
       (EN.Certificate.SharedKeys.v19079, maskMove366), (EN.Certificate.SharedKeys.v21117,
       maskMove1102)]⟩,
     ⟨(blockIndex 31), (blockIndex 194), mark31, mark194, template151, [
       (EN.Certificate.SharedKeys.v19064, maskMove366), (EN.Certificate.SharedKeys.v21107,
       maskMove1103)]⟩,
     ⟨(blockIndex 31), (blockIndex 195), mark31, mark195, template151, [
       (EN.Certificate.SharedKeys.v19071, maskMove366), (EN.Certificate.SharedKeys.v21116,
       maskMove1103)]⟩,
     ⟨(blockIndex 31), (blockIndex 196), mark31, mark196, template151, [
       (EN.Certificate.SharedKeys.v19081, maskMove366), (EN.Certificate.SharedKeys.v21119,
       maskMove1103)]⟩,
     ⟨(blockIndex 31), (blockIndex 197), mark31, mark197, template151, [
       (EN.Certificate.SharedKeys.v19082, maskMove366), (EN.Certificate.SharedKeys.v21120,
       maskMove1103)]⟩,
     ⟨(blockIndex 31), (blockIndex 198), mark31, mark198, template152, [
       (EN.Certificate.SharedKeys.v19553, maskMove369), (EN.Certificate.SharedKeys.v21137,
       maskMove1106)]⟩,
     ⟨(blockIndex 31), (blockIndex 199), mark31, mark199, template152, [
       (EN.Certificate.SharedKeys.v19579, maskMove369), (EN.Certificate.SharedKeys.v21145,
       maskMove1106)]⟩,
     ⟨(blockIndex 31), (blockIndex 200), mark31, mark200, template152, [
       (EN.Certificate.SharedKeys.v19581, maskMove369), (EN.Certificate.SharedKeys.v21153,
       maskMove1107)]⟩,
     ⟨(blockIndex 31), (blockIndex 201), mark31, mark201, template152, [
       (EN.Certificate.SharedKeys.v19580, maskMove369), (EN.Certificate.SharedKeys.v21150,
       maskMove1106)]⟩,
     ⟨(blockIndex 31), (blockIndex 202), mark31, mark202, template152, [
       (EN.Certificate.SharedKeys.v19578, maskMove369), (EN.Certificate.SharedKeys.v21140,
       maskMove1107)]⟩,
     ⟨(blockIndex 31), (blockIndex 203), mark31, mark203, template152, [
       (EN.Certificate.SharedKeys.v19562, maskMove369), (EN.Certificate.SharedKeys.v21156,
       maskMove1106)]⟩,
     ⟨(blockIndex 31), (blockIndex 204), mark31, mark204, template152, [
       (EN.Certificate.SharedKeys.v19570, maskMove369), (EN.Certificate.SharedKeys.v21162,
       maskMove1106)]⟩,
     ⟨(blockIndex 31), (blockIndex 205), mark31, mark205, template152, [
       (EN.Certificate.SharedKeys.v19582, maskMove369), (EN.Certificate.SharedKeys.v21159,
       maskMove1107)]⟩,
     ⟨(blockIndex 31), (blockIndex 206), mark31, mark206, template152, [
       (EN.Certificate.SharedKeys.v19583, maskMove369), (EN.Certificate.SharedKeys.v21164,
       maskMove1106)]⟩,
     ⟨(blockIndex 31), (blockIndex 207), mark31, mark207, template153, [
       (EN.Certificate.SharedKeys.v19147, maskMove375), (EN.Certificate.SharedKeys.v21134,
       maskMove1116)]⟩,
     ⟨(blockIndex 31), (blockIndex 208), mark31, mark208, template153, [
       (EN.Certificate.SharedKeys.v19178, maskMove375), (EN.Certificate.SharedKeys.v21149,
       maskMove1116)]⟩,
     ⟨(blockIndex 31), (blockIndex 209), mark31, mark209, template153, [
       (EN.Certificate.SharedKeys.v19180, maskMove375), (EN.Certificate.SharedKeys.v21151,
       maskMove1116)]⟩,
     ⟨(blockIndex 31), (blockIndex 210), mark31, mark210, template153, [
       (EN.Certificate.SharedKeys.v19179, maskMove375), (EN.Certificate.SharedKeys.v21150,
       maskMove1116)]⟩,
     ⟨(blockIndex 31), (blockIndex 211), mark31, mark211, template153, [
       (EN.Certificate.SharedKeys.v19164, maskMove375), (EN.Certificate.SharedKeys.v21143,
       maskMove1116)]⟩,
     ⟨(blockIndex 31), (blockIndex 212), mark31, mark212, template153, [
       (EN.Certificate.SharedKeys.v19171, maskMove375), (EN.Certificate.SharedKeys.v21148,
       maskMove1116)]⟩,
     ⟨(blockIndex 31), (blockIndex 213), mark31, mark213, template153, [
       (EN.Certificate.SharedKeys.v19156, maskMove375), (EN.Certificate.SharedKeys.v21135,
       maskMove1117)]⟩,
     ⟨(blockIndex 31), (blockIndex 214), mark31, mark214, template153, [
       (EN.Certificate.SharedKeys.v19181, maskMove375), (EN.Certificate.SharedKeys.v21152,
       maskMove1116)]⟩,
     ⟨(blockIndex 31), (blockIndex 215), mark31, mark215, template153, [
       (EN.Certificate.SharedKeys.v19182, maskMove375), (EN.Certificate.SharedKeys.v21153,
       maskMove1116)]⟩,
     ⟨(blockIndex 31), (blockIndex 216), mark31, mark216, template154, [
       (EN.Certificate.SharedKeys.v19664, maskMove378), (EN.Certificate.SharedKeys.v21261,
       maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 217), mark31, mark217, template154, [
       (EN.Certificate.SharedKeys.v19700, maskMove378), (EN.Certificate.SharedKeys.v21268,
       maskMove1120)]⟩,
     ⟨(blockIndex 31), (blockIndex 218), mark31, mark218, template154, [
       (EN.Certificate.SharedKeys.v19702, maskMove378), (EN.Certificate.SharedKeys.v21273,
       maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 219), mark31, mark219, template154, [
       (EN.Certificate.SharedKeys.v19701, maskMove378), (EN.Certificate.SharedKeys.v21272,
       maskMove1120)]⟩,
     ⟨(blockIndex 31), (blockIndex 220), mark31, mark220, template154, [
       (EN.Certificate.SharedKeys.v19699, maskMove378), (EN.Certificate.SharedKeys.v21264,
       maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 221), mark31, mark221, template154, [
       (EN.Certificate.SharedKeys.v19683, maskMove378), (EN.Certificate.SharedKeys.v21266,
       maskMove1122)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4864
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4896


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 222), mark31, mark222, template154, [
      (EN.Certificate.SharedKeys.v19691, maskMove378), (EN.Certificate.SharedKeys.v21271,
      maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 223), mark31, mark223, template154, [
       (EN.Certificate.SharedKeys.v19674, maskMove378), (EN.Certificate.SharedKeys.v21262,
       maskMove1124)]⟩,
     ⟨(blockIndex 31), (blockIndex 224), mark31, mark224, template154, [
       (EN.Certificate.SharedKeys.v19703, maskMove378), (EN.Certificate.SharedKeys.v21269,
       maskMove1125)]⟩,
     ⟨(blockIndex 31), (blockIndex 225), mark31, mark225, template154, [
       (EN.Certificate.SharedKeys.v19704, maskMove378), (EN.Certificate.SharedKeys.v21273,
       maskMove1125)]⟩,
     ⟨(blockIndex 31), (blockIndex 262), mark31, mark262, template155, [
       (EN.Certificate.SharedKeys.v20825, maskMove527), (EN.Certificate.SharedKeys.v21291,
       maskMove1274)]⟩,
     ⟨(blockIndex 31), (blockIndex 263), mark31, mark263, template155, [
       (EN.Certificate.SharedKeys.v20840, maskMove527), (EN.Certificate.SharedKeys.v21297,
       maskMove1272)]⟩,
     ⟨(blockIndex 31), (blockIndex 265), mark31, mark265, template155, [
       (EN.Certificate.SharedKeys.v20841, maskMove527), (EN.Certificate.SharedKeys.v21299,
       maskMove1272)]⟩,
     ⟨(blockIndex 31), (blockIndex 266), mark31, mark266, template155, [
       (EN.Certificate.SharedKeys.v20832, maskMove527), (EN.Certificate.SharedKeys.v21294,
       maskMove1274)]⟩,
     ⟨(blockIndex 31), (blockIndex 268), mark31, mark268, template155, [
       (EN.Certificate.SharedKeys.v20842, maskMove527), (EN.Certificate.SharedKeys.v21281,
       maskMove1274)]⟩,
     ⟨(blockIndex 31), (blockIndex 270), mark31, mark270, template155, [
       (EN.Certificate.SharedKeys.v20843, maskMove527), (EN.Certificate.SharedKeys.v21286,
       maskMove1274)]⟩,
     ⟨(blockIndex 31), (blockIndex 271), mark31, mark271, template156, [
       (EN.Certificate.SharedKeys.v20955, maskMove531), (EN.Certificate.SharedKeys.v21337,
       maskMove1280)]⟩,
     ⟨(blockIndex 31), (blockIndex 272), mark31, mark272, template156, [
       (EN.Certificate.SharedKeys.v20973, maskMove531), (EN.Certificate.SharedKeys.v21343,
       maskMove1280)]⟩,
     ⟨(blockIndex 31), (blockIndex 274), mark31, mark274, template156, [
       (EN.Certificate.SharedKeys.v20974, maskMove531), (EN.Certificate.SharedKeys.v21346,
       maskMove1280)]⟩,
     ⟨(blockIndex 31), (blockIndex 275), mark31, mark275, template156, [
       (EN.Certificate.SharedKeys.v20972, maskMove531), (EN.Certificate.SharedKeys.v21308,
       maskMove1280)]⟩,
     ⟨(blockIndex 31), (blockIndex 276), mark31, mark276, template156, [
       (EN.Certificate.SharedKeys.v20963, maskMove531), (EN.Certificate.SharedKeys.v21349,
       maskMove1280)]⟩,
     ⟨(blockIndex 31), (blockIndex 278), mark31, mark278, template156, [
       (EN.Certificate.SharedKeys.v20975, maskMove531), (EN.Certificate.SharedKeys.v21319,
       maskMove1280)]⟩,
     ⟨(blockIndex 31), (blockIndex 280), mark31, mark280, template156, [
       (EN.Certificate.SharedKeys.v20976, maskMove531), (EN.Certificate.SharedKeys.v21332,
       maskMove1280)]⟩,
     ⟨(blockIndex 31), (blockIndex 281), mark31, mark281, template157, [
       (EN.Certificate.SharedKeys.v20860, maskMove540), (EN.Certificate.SharedKeys.v21335,
       maskMove1298)]⟩,
     ⟨(blockIndex 31), (blockIndex 282), mark31, mark282, template157, [
       (EN.Certificate.SharedKeys.v20872, maskMove540), (EN.Certificate.SharedKeys.v21345,
       maskMove1298)]⟩,
     ⟨(blockIndex 31), (blockIndex 284), mark31, mark284, template157, [
       (EN.Certificate.SharedKeys.v20873, maskMove540), (EN.Certificate.SharedKeys.v21346,
       maskMove1298)]⟩,
     ⟨(blockIndex 31), (blockIndex 285), mark31, mark285, template157, [
       (EN.Certificate.SharedKeys.v20867, maskMove540), (EN.Certificate.SharedKeys.v21340,
       maskMove1298)]⟩,
     ⟨(blockIndex 31), (blockIndex 287), mark31, mark287, template157, [
       (EN.Certificate.SharedKeys.v20860, maskMove542), (EN.Certificate.SharedKeys.v21306,
       maskMove1298)]⟩,
     ⟨(blockIndex 31), (blockIndex 288), mark31, mark288, template157, [
       (EN.Certificate.SharedKeys.v20872, maskMove542), (EN.Certificate.SharedKeys.v21316,
       maskMove1298)]⟩,
     ⟨(blockIndex 31), (blockIndex 290), mark31, mark290, template157, [
       (EN.Certificate.SharedKeys.v20873, maskMove542), (EN.Certificate.SharedKeys.v21324,
       maskMove1298)]⟩,
     ⟨(blockIndex 31), (blockIndex 291), mark31, mark291, template158, [
       (EN.Certificate.SharedKeys.v20998, maskMove545), (EN.Certificate.SharedKeys.v21377,
       maskMove1310)]⟩,
     ⟨(blockIndex 31), (blockIndex 292), mark31, mark292, template158, [
       (EN.Certificate.SharedKeys.v21013, maskMove545), (EN.Certificate.SharedKeys.v21383,
       maskMove1308)]⟩,
     ⟨(blockIndex 31), (blockIndex 294), mark31, mark294, template158, [
       (EN.Certificate.SharedKeys.v21014, maskMove545), (EN.Certificate.SharedKeys.v21385,
       maskMove1308)]⟩,
     ⟨(blockIndex 31), (blockIndex 295), mark31, mark295, template158, [
       (EN.Certificate.SharedKeys.v21012, maskMove545), (EN.Certificate.SharedKeys.v21360,
       maskMove1308)]⟩,
     ⟨(blockIndex 31), (blockIndex 296), mark31, mark296, template158, [
       (EN.Certificate.SharedKeys.v21006, maskMove545), (EN.Certificate.SharedKeys.v21380,
       maskMove1310)]⟩,
     ⟨(blockIndex 31), (blockIndex 298), mark31, mark298, template158, [
       (EN.Certificate.SharedKeys.v20998, maskMove547), (EN.Certificate.SharedKeys.v21358,
       maskMove1310)]⟩,
     ⟨(blockIndex 31), (blockIndex 299), mark31, mark299, template158, [
       (EN.Certificate.SharedKeys.v21013, maskMove547), (EN.Certificate.SharedKeys.v21367,
       maskMove1310)]⟩,
     ⟨(blockIndex 31), (blockIndex 301), mark31, mark301, template158, [
       (EN.Certificate.SharedKeys.v21014, maskMove547), (EN.Certificate.SharedKeys.v21372,
       maskMove1310)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4896
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4928


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 32), mark32, mark32, template177, [
      (EN.Certificate.SharedKeys.v16117, maskMove104), (EN.Certificate.SharedKeys.v17418,
      maskMove863)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), mark32, mark33, template177, [
       (EN.Certificate.SharedKeys.v16118, maskMove104), (EN.Certificate.SharedKeys.v17420,
       maskMove863)]⟩,
     ⟨(blockIndex 32), (blockIndex 35), mark32, mark35, template177, [
       (EN.Certificate.SharedKeys.v16119, maskMove104), (EN.Certificate.SharedKeys.v17421,
       maskMove863)]⟩,
     ⟨(blockIndex 32), (blockIndex 36), mark32, mark36, template177, [
       (EN.Certificate.SharedKeys.v16118, maskMove107), (EN.Certificate.SharedKeys.v17419,
       maskMove864)]⟩,
     ⟨(blockIndex 32), (blockIndex 37), mark32, mark37, template177, [
       (EN.Certificate.SharedKeys.v16120, maskMove104), (EN.Certificate.SharedKeys.v17423,
       maskMove863)]⟩,
     ⟨(blockIndex 32), (blockIndex 39), mark32, mark39, template177, [
       (EN.Certificate.SharedKeys.v16120, maskMove107), (EN.Certificate.SharedKeys.v17422,
       maskMove864)]⟩,
     ⟨(blockIndex 32), (blockIndex 40), mark32, mark40, template178, [
       (EN.Certificate.SharedKeys.v04374, maskMove15)]⟩,
     ⟨(blockIndex 32), (blockIndex 41), mark32, mark41, template179, [
       (EN.Certificate.SharedKeys.v17080, maskMove117), (EN.Certificate.SharedKeys.v19225,
       maskMove869)]⟩,
     ⟨(blockIndex 32), (blockIndex 42), mark32, mark42, template178, [
       (EN.Certificate.SharedKeys.v04380, maskMove10)]⟩,
     ⟨(blockIndex 32), (blockIndex 43), mark32, mark43, template179, [
       (EN.Certificate.SharedKeys.v17081, maskMove117), (EN.Certificate.SharedKeys.v19226,
       maskMove869)]⟩,
     ⟨(blockIndex 32), (blockIndex 44), mark32, mark44, template178, [
       (EN.Certificate.SharedKeys.v04379, maskMove14)]⟩,
     ⟨(blockIndex 32), (blockIndex 45), mark32, mark45, template179, [
       (EN.Certificate.SharedKeys.v17082, maskMove117), (EN.Certificate.SharedKeys.v19227,
       maskMove869)]⟩,
     ⟨(blockIndex 32), (blockIndex 46), mark32, mark46, template178, [
       (EN.Certificate.SharedKeys.v04385, maskMove15)]⟩,
     ⟨(blockIndex 32), (blockIndex 47), mark32, mark47, template179, [
       (EN.Certificate.SharedKeys.v17083, maskMove117), (EN.Certificate.SharedKeys.v19228,
       maskMove869)]⟩,
     ⟨(blockIndex 32), (blockIndex 48), mark32, mark48, template178, [
       (EN.Certificate.SharedKeys.v04391, maskMove10)]⟩,
     ⟨(blockIndex 32), (blockIndex 49), mark32, mark49, template179, [
       (EN.Certificate.SharedKeys.v17084, maskMove117), (EN.Certificate.SharedKeys.v19229,
       maskMove869)]⟩,
     ⟨(blockIndex 32), (blockIndex 50), mark32, mark50, template178, [
       (EN.Certificate.SharedKeys.v04390, maskMove14)]⟩,
     ⟨(blockIndex 32), (blockIndex 51), mark32, mark51, template179, [
       (EN.Certificate.SharedKeys.v17085, maskMove117), (EN.Certificate.SharedKeys.v19230,
       maskMove869)]⟩,
     ⟨(blockIndex 32), (blockIndex 52), mark32, mark52, template179, [
       (EN.Certificate.SharedKeys.v17086, maskMove117), (EN.Certificate.SharedKeys.v19231,
       maskMove869)]⟩,
     ⟨(blockIndex 32), (blockIndex 53), mark32, mark53, template180, [
       (EN.Certificate.SharedKeys.v17197, maskMove120), (EN.Certificate.SharedKeys.v19293,
       maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 54), mark32, mark54, template180, [
       (EN.Certificate.SharedKeys.v17198, maskMove120), (EN.Certificate.SharedKeys.v19295,
       maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 55), mark32, mark55, template180, [
       (EN.Certificate.SharedKeys.v17200, maskMove120), (EN.Certificate.SharedKeys.v19296,
       maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), mark32, mark56, template180, [
       (EN.Certificate.SharedKeys.v17201, maskMove120), (EN.Certificate.SharedKeys.v19297,
       maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), mark32, mark57, template180, [
       (EN.Certificate.SharedKeys.v17199, maskMove120), (EN.Certificate.SharedKeys.v19294,
       maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), mark32, mark58, template180, [
       (EN.Certificate.SharedKeys.v17202, maskMove120), (EN.Certificate.SharedKeys.v19298,
       maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 59), mark32, mark59, template180, [
       (EN.Certificate.SharedKeys.v17203, maskMove120), (EN.Certificate.SharedKeys.v19299,
       maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), mark32, mark60, template180, [
       (EN.Certificate.SharedKeys.v17204, maskMove120), (EN.Certificate.SharedKeys.v19300,
       maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), mark32, mark61, template181, [
       (EN.Certificate.SharedKeys.v17352, maskMove129), (EN.Certificate.SharedKeys.v19760,
       maskMove878)]⟩,
     ⟨(blockIndex 32), (blockIndex 62), mark32, mark62, template181, [
       (EN.Certificate.SharedKeys.v17353, maskMove129), (EN.Certificate.SharedKeys.v19761,
       maskMove878)]⟩,
     ⟨(blockIndex 32), (blockIndex 63), mark32, mark63, template181, [
       (EN.Certificate.SharedKeys.v17354, maskMove129), (EN.Certificate.SharedKeys.v19762,
       maskMove878)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), mark32, mark64, template181, [
       (EN.Certificate.SharedKeys.v17355, maskMove129), (EN.Certificate.SharedKeys.v19763,
       maskMove878)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), mark32, mark65, template181, [
       (EN.Certificate.SharedKeys.v17356, maskMove129), (EN.Certificate.SharedKeys.v19765,
       maskMove878)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4928
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4960


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 66), mark32, mark66, template181, [
      (EN.Certificate.SharedKeys.v17358, maskMove129), (EN.Certificate.SharedKeys.v19766,
      maskMove878)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), mark32, mark67, template181, [
       (EN.Certificate.SharedKeys.v17357, maskMove129), (EN.Certificate.SharedKeys.v19764,
       maskMove878)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), mark32, mark68, template181, [
       (EN.Certificate.SharedKeys.v17359, maskMove129), (EN.Certificate.SharedKeys.v19767,
       maskMove878)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), mark32, mark69, template182, [
       (EN.Certificate.SharedKeys.v17418, maskMove135), (EN.Certificate.SharedKeys.v19844,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), mark32, mark70, template182, [
       (EN.Certificate.SharedKeys.v17419, maskMove135), (EN.Certificate.SharedKeys.v19846,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 71), mark32, mark71, template182, [
       (EN.Certificate.SharedKeys.v17420, maskMove135), (EN.Certificate.SharedKeys.v19847,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), mark32, mark72, template182, [
       (EN.Certificate.SharedKeys.v17421, maskMove135), (EN.Certificate.SharedKeys.v19848,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), mark32, mark73, template182, [
       (EN.Certificate.SharedKeys.v17419, maskMove137), (EN.Certificate.SharedKeys.v19845,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), mark32, mark74, template182, [
       (EN.Certificate.SharedKeys.v17422, maskMove135), (EN.Certificate.SharedKeys.v19850,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 75), mark32, mark75, template182, [
       (EN.Certificate.SharedKeys.v17423, maskMove135), (EN.Certificate.SharedKeys.v19851,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 76), mark32, mark76, template182, [
       (EN.Certificate.SharedKeys.v17422, maskMove137), (EN.Certificate.SharedKeys.v19849,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), mark32, mark77, template182, [
       (EN.Certificate.SharedKeys.v17424, maskMove135), (EN.Certificate.SharedKeys.v19852,
       maskMove881)]⟩,
     ⟨(blockIndex 32), (blockIndex 116), mark32, mark116, template183, [
       (EN.Certificate.SharedKeys.v19225, maskMove211), (EN.Certificate.SharedKeys.v20893,
       maskMove947)]⟩,
     ⟨(blockIndex 32), (blockIndex 117), mark32, mark117, template183, [
       (EN.Certificate.SharedKeys.v19226, maskMove211), (EN.Certificate.SharedKeys.v20894,
       maskMove947)]⟩,
     ⟨(blockIndex 32), (blockIndex 119), mark32, mark119, template183, [
       (EN.Certificate.SharedKeys.v19228, maskMove211), (EN.Certificate.SharedKeys.v20895,
       maskMove947)]⟩,
     ⟨(blockIndex 32), (blockIndex 120), mark32, mark120, template183, [
       (EN.Certificate.SharedKeys.v19229, maskMove211), (EN.Certificate.SharedKeys.v20896,
       maskMove947)]⟩,
     ⟨(blockIndex 32), (blockIndex 122), mark32, mark122, template183, [
       (EN.Certificate.SharedKeys.v19231, maskMove211), (EN.Certificate.SharedKeys.v20897,
       maskMove947)]⟩,
     ⟨(blockIndex 32), (blockIndex 124), mark32, mark124, template184, [
       (EN.Certificate.SharedKeys.v19293, maskMove215), (EN.Certificate.SharedKeys.v20914,
       maskMove954)]⟩,
     ⟨(blockIndex 32), (blockIndex 125), mark32, mark125, template184, [
       (EN.Certificate.SharedKeys.v19295, maskMove215), (EN.Certificate.SharedKeys.v20916,
       maskMove954)]⟩,
     ⟨(blockIndex 32), (blockIndex 127), mark32, mark127, template184, [
       (EN.Certificate.SharedKeys.v19297, maskMove215), (EN.Certificate.SharedKeys.v20917,
       maskMove954)]⟩,
     ⟨(blockIndex 32), (blockIndex 128), mark32, mark128, template184, [
       (EN.Certificate.SharedKeys.v19294, maskMove215), (EN.Certificate.SharedKeys.v20915,
       maskMove954)]⟩,
     ⟨(blockIndex 32), (blockIndex 129), mark32, mark129, template184, [
       (EN.Certificate.SharedKeys.v19298, maskMove215), (EN.Certificate.SharedKeys.v20918,
       maskMove954)]⟩,
     ⟨(blockIndex 32), (blockIndex 131), mark32, mark131, template184, [
       (EN.Certificate.SharedKeys.v19300, maskMove215), (EN.Certificate.SharedKeys.v20919,
       maskMove954)]⟩,
     ⟨(blockIndex 32), (blockIndex 133), mark32, mark133, template185, [
       (EN.Certificate.SharedKeys.v19760, maskMove227), (EN.Certificate.SharedKeys.v21041,
       maskMove966)]⟩,
     ⟨(blockIndex 32), (blockIndex 134), mark32, mark134, template185, [
       (EN.Certificate.SharedKeys.v19761, maskMove227), (EN.Certificate.SharedKeys.v21042,
       maskMove966)]⟩,
     ⟨(blockIndex 32), (blockIndex 136), mark32, mark136, template185, [
       (EN.Certificate.SharedKeys.v19763, maskMove227), (EN.Certificate.SharedKeys.v21043,
       maskMove966)]⟩,
     ⟨(blockIndex 32), (blockIndex 137), mark32, mark137, template185, [
       (EN.Certificate.SharedKeys.v19765, maskMove227), (EN.Certificate.SharedKeys.v21045,
       maskMove966)]⟩,
     ⟨(blockIndex 32), (blockIndex 139), mark32, mark139, template185, [
       (EN.Certificate.SharedKeys.v19764, maskMove227), (EN.Certificate.SharedKeys.v21044,
       maskMove966)]⟩,
     ⟨(blockIndex 32), (blockIndex 140), mark32, mark140, template185, [
       (EN.Certificate.SharedKeys.v19767, maskMove227), (EN.Certificate.SharedKeys.v21046,
       maskMove966)]⟩,
     ⟨(blockIndex 32), (blockIndex 142), mark32, mark142, template186, [
       (EN.Certificate.SharedKeys.v19844, maskMove232), (EN.Certificate.SharedKeys.v21068,
       maskMove973)]⟩,
     ⟨(blockIndex 32), (blockIndex 143), mark32, mark143, template186, [
       (EN.Certificate.SharedKeys.v19846, maskMove232), (EN.Certificate.SharedKeys.v21070,
       maskMove973)]⟩,
     ⟨(blockIndex 32), (blockIndex 145), mark32, mark145, template186, [
       (EN.Certificate.SharedKeys.v19848, maskMove232), (EN.Certificate.SharedKeys.v21071,
       maskMove973)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4960
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives4992


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 146), mark32, mark146, template186, [
      (EN.Certificate.SharedKeys.v19845, maskMove232), (EN.Certificate.SharedKeys.v21069,
      maskMove973)]⟩,
     ⟨(blockIndex 32), (blockIndex 147), mark32, mark147, template186, [
       (EN.Certificate.SharedKeys.v19850, maskMove232), (EN.Certificate.SharedKeys.v21073,
       maskMove973)]⟩,
     ⟨(blockIndex 32), (blockIndex 149), mark32, mark149, template186, [
       (EN.Certificate.SharedKeys.v19849, maskMove232), (EN.Certificate.SharedKeys.v21072,
       maskMove973)]⟩,
     ⟨(blockIndex 32), (blockIndex 150), mark32, mark150, template186, [
       (EN.Certificate.SharedKeys.v19852, maskMove232), (EN.Certificate.SharedKeys.v21074,
       maskMove973)]⟩,
     ⟨(blockIndex 32), (blockIndex 152), mark32, mark152, template187, [
       (EN.Certificate.SharedKeys.v04373, maskMove10)]⟩,
     ⟨(blockIndex 32), (blockIndex 153), mark32, mark153, template188, [
       (EN.Certificate.SharedKeys.v17465, maskMove298), (EN.Certificate.SharedKeys.v20236,
       maskMove1057)]⟩,
     ⟨(blockIndex 32), (blockIndex 154), mark32, mark154, template187, [
       (EN.Certificate.SharedKeys.v04378, maskMove10)]⟩,
     ⟨(blockIndex 32), (blockIndex 155), mark32, mark155, template188, [
       (EN.Certificate.SharedKeys.v17467, maskMove298), (EN.Certificate.SharedKeys.v20239,
       maskMove1057)]⟩,
     ⟨(blockIndex 32), (blockIndex 158), mark32, mark158, template187, [
       (EN.Certificate.SharedKeys.v04384, maskMove10)]⟩,
     ⟨(blockIndex 32), (blockIndex 159), mark32, mark159, template188, [
       (EN.Certificate.SharedKeys.v17466, maskMove298), (EN.Certificate.SharedKeys.v20238,
       maskMove1057)]⟩,
     ⟨(blockIndex 32), (blockIndex 160), mark32, mark160, template187, [
       (EN.Certificate.SharedKeys.v04389, maskMove10)]⟩,
     ⟨(blockIndex 32), (blockIndex 161), mark32, mark161, template188, [
       (EN.Certificate.SharedKeys.v17468, maskMove298), (EN.Certificate.SharedKeys.v20241,
       maskMove1057)]⟩,
     ⟨(blockIndex 32), (blockIndex 164), mark32, mark164, template188, [
       (EN.Certificate.SharedKeys.v17469, maskMove298), (EN.Certificate.SharedKeys.v20243,
       maskMove1057)]⟩,
     ⟨(blockIndex 32), (blockIndex 165), mark32, mark165, template189, [
       (EN.Certificate.SharedKeys.v17497, maskMove305), (EN.Certificate.SharedKeys.v20314,
       maskMove1061)]⟩,
     ⟨(blockIndex 32), (blockIndex 166), mark32, mark166, template189, [
       (EN.Certificate.SharedKeys.v17499, maskMove305), (EN.Certificate.SharedKeys.v20318,
       maskMove1061)]⟩,
     ⟨(blockIndex 32), (blockIndex 168), mark32, mark168, template189, [
       (EN.Certificate.SharedKeys.v17498, maskMove305), (EN.Certificate.SharedKeys.v20317,
       maskMove1061)]⟩,
     ⟨(blockIndex 32), (blockIndex 169), mark32, mark169, template189, [
       (EN.Certificate.SharedKeys.v17498, maskMove306), (EN.Certificate.SharedKeys.v20315,
       maskMove1061)]⟩,
     ⟨(blockIndex 32), (blockIndex 170), mark32, mark170, template189, [
       (EN.Certificate.SharedKeys.v17500, maskMove305), (EN.Certificate.SharedKeys.v20320,
       maskMove1061)]⟩,
     ⟨(blockIndex 32), (blockIndex 172), mark32, mark172, template189, [
       (EN.Certificate.SharedKeys.v17501, maskMove305), (EN.Certificate.SharedKeys.v20322,
       maskMove1061)]⟩,
     ⟨(blockIndex 32), (blockIndex 173), mark32, mark173, template190, [
       (EN.Certificate.SharedKeys.v17553, maskMove317), (EN.Certificate.SharedKeys.v20502,
       maskMove1073)]⟩,
     ⟨(blockIndex 32), (blockIndex 174), mark32, mark174, template190, [
       (EN.Certificate.SharedKeys.v17555, maskMove317), (EN.Certificate.SharedKeys.v20505,
       maskMove1073)]⟩,
     ⟨(blockIndex 32), (blockIndex 176), mark32, mark176, template190, [
       (EN.Certificate.SharedKeys.v17554, maskMove317), (EN.Certificate.SharedKeys.v20504,
       maskMove1073)]⟩,
     ⟨(blockIndex 32), (blockIndex 177), mark32, mark177, template190, [
       (EN.Certificate.SharedKeys.v17555, maskMove321), (EN.Certificate.SharedKeys.v20508,
       maskMove1073)]⟩,
     ⟨(blockIndex 32), (blockIndex 179), mark32, mark179, template190, [
       (EN.Certificate.SharedKeys.v17554, maskMove321), (EN.Certificate.SharedKeys.v20506,
       maskMove1073)]⟩,
     ⟨(blockIndex 32), (blockIndex 180), mark32, mark180, template190, [
       (EN.Certificate.SharedKeys.v17556, maskMove317), (EN.Certificate.SharedKeys.v20510,
       maskMove1073)]⟩,
     ⟨(blockIndex 32), (blockIndex 181), mark32, mark181, template191, [
       (EN.Certificate.SharedKeys.v17592, maskMove326), (EN.Certificate.SharedKeys.v20598,
       maskMove1078)]⟩,
     ⟨(blockIndex 32), (blockIndex 182), mark32, mark182, template191, [
       (EN.Certificate.SharedKeys.v17595, maskMove326), (EN.Certificate.SharedKeys.v20602,
       maskMove1078)]⟩,
     ⟨(blockIndex 32), (blockIndex 184), mark32, mark184, template191, [
       (EN.Certificate.SharedKeys.v17594, maskMove326), (EN.Certificate.SharedKeys.v20601,
       maskMove1078)]⟩,
     ⟨(blockIndex 32), (blockIndex 185), mark32, mark185, template191, [
       (EN.Certificate.SharedKeys.v17593, maskMove326), (EN.Certificate.SharedKeys.v20599,
       maskMove1078)]⟩,
     ⟨(blockIndex 32), (blockIndex 186), mark32, mark186, template191, [
       (EN.Certificate.SharedKeys.v17597, maskMove326), (EN.Certificate.SharedKeys.v20605,
       maskMove1078)]⟩,
     ⟨(blockIndex 32), (blockIndex 188), mark32, mark188, template191, [
       (EN.Certificate.SharedKeys.v17596, maskMove326), (EN.Certificate.SharedKeys.v20603,
       maskMove1078)]⟩,
     ⟨(blockIndex 32), (blockIndex 189), mark32, mark189, template191, [
       (EN.Certificate.SharedKeys.v17598, maskMove326), (EN.Certificate.SharedKeys.v20607,
       maskMove1078)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives4992
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5024


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 190), mark32, mark190, template192, [
      (EN.Certificate.SharedKeys.v20236, maskMove367), (EN.Certificate.SharedKeys.v21187,
      maskMove1104)]⟩,
     ⟨(blockIndex 32), (blockIndex 191), mark32, mark191, template192, [
       (EN.Certificate.SharedKeys.v20237, maskMove367), (EN.Certificate.SharedKeys.v21188,
       maskMove1104)]⟩,
     ⟨(blockIndex 32), (blockIndex 192), mark32, mark192, template192, [
       (EN.Certificate.SharedKeys.v20239, maskMove367), (EN.Certificate.SharedKeys.v21190,
       maskMove1104)]⟩,
     ⟨(blockIndex 32), (blockIndex 193), mark32, mark193, template192, [
       (EN.Certificate.SharedKeys.v20238, maskMove367), (EN.Certificate.SharedKeys.v21189,
       maskMove1104)]⟩,
     ⟨(blockIndex 32), (blockIndex 194), mark32, mark194, template192, [
       (EN.Certificate.SharedKeys.v20240, maskMove367), (EN.Certificate.SharedKeys.v21191,
       maskMove1104)]⟩,
     ⟨(blockIndex 32), (blockIndex 195), mark32, mark195, template192, [
       (EN.Certificate.SharedKeys.v20241, maskMove367), (EN.Certificate.SharedKeys.v21192,
       maskMove1104)]⟩,
     ⟨(blockIndex 32), (blockIndex 196), mark32, mark196, template192, [
       (EN.Certificate.SharedKeys.v20242, maskMove367), (EN.Certificate.SharedKeys.v21193,
       maskMove1104)]⟩,
     ⟨(blockIndex 32), (blockIndex 197), mark32, mark197, template192, [
       (EN.Certificate.SharedKeys.v20243, maskMove367), (EN.Certificate.SharedKeys.v21194,
       maskMove1104)]⟩,
     ⟨(blockIndex 32), (blockIndex 198), mark32, mark198, template193, [
       (EN.Certificate.SharedKeys.v20314, maskMove370), (EN.Certificate.SharedKeys.v21229,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 199), mark32, mark199, template193, [
       (EN.Certificate.SharedKeys.v20316, maskMove370), (EN.Certificate.SharedKeys.v21231,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 200), mark32, mark200, template193, [
       (EN.Certificate.SharedKeys.v20318, maskMove370), (EN.Certificate.SharedKeys.v21233,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 201), mark32, mark201, template193, [
       (EN.Certificate.SharedKeys.v20317, maskMove370), (EN.Certificate.SharedKeys.v21232,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 202), mark32, mark202, template193, [
       (EN.Certificate.SharedKeys.v20315, maskMove370), (EN.Certificate.SharedKeys.v21230,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 203), mark32, mark203, template193, [
       (EN.Certificate.SharedKeys.v20319, maskMove370), (EN.Certificate.SharedKeys.v21234,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 204), mark32, mark204, template193, [
       (EN.Certificate.SharedKeys.v20320, maskMove370), (EN.Certificate.SharedKeys.v21235,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 205), mark32, mark205, template193, [
       (EN.Certificate.SharedKeys.v20321, maskMove370), (EN.Certificate.SharedKeys.v21236,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 206), mark32, mark206, template193, [
       (EN.Certificate.SharedKeys.v20322, maskMove370), (EN.Certificate.SharedKeys.v21237,
       maskMove1108)]⟩,
     ⟨(blockIndex 32), (blockIndex 207), mark32, mark207, template194, [
       (EN.Certificate.SharedKeys.v20502, maskMove376), (EN.Certificate.SharedKeys.v21300,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 208), mark32, mark208, template194, [
       (EN.Certificate.SharedKeys.v20503, maskMove376), (EN.Certificate.SharedKeys.v21301,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 209), mark32, mark209, template194, [
       (EN.Certificate.SharedKeys.v20505, maskMove376), (EN.Certificate.SharedKeys.v21303,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 210), mark32, mark210, template194, [
       (EN.Certificate.SharedKeys.v20504, maskMove376), (EN.Certificate.SharedKeys.v21302,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 211), mark32, mark211, template194, [
       (EN.Certificate.SharedKeys.v20507, maskMove376), (EN.Certificate.SharedKeys.v21305,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 212), mark32, mark212, template194, [
       (EN.Certificate.SharedKeys.v20508, maskMove376), (EN.Certificate.SharedKeys.v21306,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 213), mark32, mark213, template194, [
       (EN.Certificate.SharedKeys.v20506, maskMove376), (EN.Certificate.SharedKeys.v21304,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 214), mark32, mark214, template194, [
       (EN.Certificate.SharedKeys.v20509, maskMove376), (EN.Certificate.SharedKeys.v21307,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 215), mark32, mark215, template194, [
       (EN.Certificate.SharedKeys.v20510, maskMove376), (EN.Certificate.SharedKeys.v21308,
       maskMove1118)]⟩,
     ⟨(blockIndex 32), (blockIndex 216), mark32, mark216, template195, [
       (EN.Certificate.SharedKeys.v20598, maskMove379), (EN.Certificate.SharedKeys.v21351,
       maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 217), mark32, mark217, template195, [
       (EN.Certificate.SharedKeys.v20600, maskMove379), (EN.Certificate.SharedKeys.v21353,
       maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 218), mark32, mark218, template195, [
       (EN.Certificate.SharedKeys.v20602, maskMove379), (EN.Certificate.SharedKeys.v21355,
       maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 219), mark32, mark219, template195, [
       (EN.Certificate.SharedKeys.v20601, maskMove379), (EN.Certificate.SharedKeys.v21354,
       maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 220), mark32, mark220, template195, [
       (EN.Certificate.SharedKeys.v20599, maskMove379), (EN.Certificate.SharedKeys.v21352,
       maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 221), mark32, mark221, template195, [
       (EN.Certificate.SharedKeys.v20604, maskMove379), (EN.Certificate.SharedKeys.v21357,
       maskMove1126)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5024
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5056


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 222), mark32, mark222, template195, [
      (EN.Certificate.SharedKeys.v20605, maskMove379), (EN.Certificate.SharedKeys.v21358,
      maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 223), mark32, mark223, template195, [
       (EN.Certificate.SharedKeys.v20603, maskMove379), (EN.Certificate.SharedKeys.v21356,
       maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 224), mark32, mark224, template195, [
       (EN.Certificate.SharedKeys.v20606, maskMove379), (EN.Certificate.SharedKeys.v21359,
       maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 225), mark32, mark225, template195, [
       (EN.Certificate.SharedKeys.v20607, maskMove379), (EN.Certificate.SharedKeys.v21360,
       maskMove1126)]⟩,
     ⟨(blockIndex 32), (blockIndex 262), mark32, mark262, template196, [
       (EN.Certificate.SharedKeys.v21187, maskMove529), (EN.Certificate.SharedKeys.v21416,
       maskMove1276)]⟩,
     ⟨(blockIndex 32), (blockIndex 263), mark32, mark263, template196, [
       (EN.Certificate.SharedKeys.v21188, maskMove529), (EN.Certificate.SharedKeys.v21417,
       maskMove1276)]⟩,
     ⟨(blockIndex 32), (blockIndex 265), mark32, mark265, template196, [
       (EN.Certificate.SharedKeys.v21189, maskMove529), (EN.Certificate.SharedKeys.v21418,
       maskMove1276)]⟩,
     ⟨(blockIndex 32), (blockIndex 266), mark32, mark266, template196, [
       (EN.Certificate.SharedKeys.v21191, maskMove529), (EN.Certificate.SharedKeys.v21421,
       maskMove1276)]⟩,
     ⟨(blockIndex 32), (blockIndex 268), mark32, mark268, template196, [
       (EN.Certificate.SharedKeys.v21193, maskMove529), (EN.Certificate.SharedKeys.v21419,
       maskMove1276)]⟩,
     ⟨(blockIndex 32), (blockIndex 270), mark32, mark270, template196, [
       (EN.Certificate.SharedKeys.v21194, maskMove529), (EN.Certificate.SharedKeys.v21420,
       maskMove1276)]⟩,
     ⟨(blockIndex 32), (blockIndex 271), mark32, mark271, template197, [
       (EN.Certificate.SharedKeys.v21229, maskMove533), (EN.Certificate.SharedKeys.v21450,
       maskMove1282)]⟩,
     ⟨(blockIndex 32), (blockIndex 272), mark32, mark272, template197, [
       (EN.Certificate.SharedKeys.v21231, maskMove533), (EN.Certificate.SharedKeys.v21451,
       maskMove1282)]⟩,
     ⟨(blockIndex 32), (blockIndex 274), mark32, mark274, template197, [
       (EN.Certificate.SharedKeys.v21232, maskMove533), (EN.Certificate.SharedKeys.v21452,
       maskMove1282)]⟩,
     ⟨(blockIndex 32), (blockIndex 275), mark32, mark275, template197, [
       (EN.Certificate.SharedKeys.v21230, maskMove533), (EN.Certificate.SharedKeys.v21444,
       maskMove1282)]⟩,
     ⟨(blockIndex 32), (blockIndex 276), mark32, mark276, template197, [
       (EN.Certificate.SharedKeys.v21234, maskMove533), (EN.Certificate.SharedKeys.v21455,
       maskMove1282)]⟩,
     ⟨(blockIndex 32), (blockIndex 278), mark32, mark278, template197, [
       (EN.Certificate.SharedKeys.v21236, maskMove533), (EN.Certificate.SharedKeys.v21453,
       maskMove1282)]⟩,
     ⟨(blockIndex 32), (blockIndex 280), mark32, mark280, template197, [
       (EN.Certificate.SharedKeys.v21237, maskMove533), (EN.Certificate.SharedKeys.v21454,
       maskMove1282)]⟩,
     ⟨(blockIndex 32), (blockIndex 281), mark32, mark281, template198, [
       (EN.Certificate.SharedKeys.v21300, maskMove543), (EN.Certificate.SharedKeys.v21477,
       maskMove1300)]⟩,
     ⟨(blockIndex 32), (blockIndex 282), mark32, mark282, template198, [
       (EN.Certificate.SharedKeys.v21301, maskMove543), (EN.Certificate.SharedKeys.v21478,
       maskMove1300)]⟩,
     ⟨(blockIndex 32), (blockIndex 284), mark32, mark284, template198, [
       (EN.Certificate.SharedKeys.v21302, maskMove543), (EN.Certificate.SharedKeys.v21479,
       maskMove1300)]⟩,
     ⟨(blockIndex 32), (blockIndex 285), mark32, mark285, template198, [
       (EN.Certificate.SharedKeys.v21305, maskMove543), (EN.Certificate.SharedKeys.v21483,
       maskMove1300)]⟩,
     ⟨(blockIndex 32), (blockIndex 287), mark32, mark287, template198, [
       (EN.Certificate.SharedKeys.v21304, maskMove543), (EN.Certificate.SharedKeys.v21480,
       maskMove1300)]⟩,
     ⟨(blockIndex 32), (blockIndex 288), mark32, mark288, template198, [
       (EN.Certificate.SharedKeys.v21307, maskMove543), (EN.Certificate.SharedKeys.v21481,
       maskMove1300)]⟩,
     ⟨(blockIndex 32), (blockIndex 290), mark32, mark290, template198, [
       (EN.Certificate.SharedKeys.v21308, maskMove543), (EN.Certificate.SharedKeys.v21482,
       maskMove1300)]⟩,
     ⟨(blockIndex 32), (blockIndex 291), mark32, mark291, template199, [
       (EN.Certificate.SharedKeys.v21351, maskMove548), (EN.Certificate.SharedKeys.v21502,
       maskMove1312)]⟩,
     ⟨(blockIndex 32), (blockIndex 292), mark32, mark292, template199, [
       (EN.Certificate.SharedKeys.v21353, maskMove548), (EN.Certificate.SharedKeys.v21503,
       maskMove1312)]⟩,
     ⟨(blockIndex 32), (blockIndex 294), mark32, mark294, template199, [
       (EN.Certificate.SharedKeys.v21354, maskMove548), (EN.Certificate.SharedKeys.v21504,
       maskMove1312)]⟩,
     ⟨(blockIndex 32), (blockIndex 295), mark32, mark295, template199, [
       (EN.Certificate.SharedKeys.v21352, maskMove548), (EN.Certificate.SharedKeys.v21498,
       maskMove1312)]⟩,
     ⟨(blockIndex 32), (blockIndex 296), mark32, mark296, template199, [
       (EN.Certificate.SharedKeys.v21357, maskMove548), (EN.Certificate.SharedKeys.v21508,
       maskMove1312)]⟩,
     ⟨(blockIndex 32), (blockIndex 298), mark32, mark298, template199, [
       (EN.Certificate.SharedKeys.v21356, maskMove548), (EN.Certificate.SharedKeys.v21505,
       maskMove1312)]⟩,
     ⟨(blockIndex 32), (blockIndex 299), mark32, mark299, template199, [
       (EN.Certificate.SharedKeys.v21359, maskMove548), (EN.Certificate.SharedKeys.v21506,
       maskMove1312)]⟩,
     ⟨(blockIndex 32), (blockIndex 301), mark32, mark301, template199, [
       (EN.Certificate.SharedKeys.v21360, maskMove548), (EN.Certificate.SharedKeys.v21507,
       maskMove1312)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5056
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5088


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 33), mark33, mark33, template177, [
      (EN.Certificate.SharedKeys.v16121, maskMove104), (EN.Certificate.SharedKeys.v17433,
      maskMove863)]⟩,
     ⟨(blockIndex 33), (blockIndex 34), mark33, mark34, template177, [
       (EN.Certificate.SharedKeys.v16122, maskMove104), (EN.Certificate.SharedKeys.v17434,
       maskMove863)]⟩,
     ⟨(blockIndex 33), (blockIndex 35), mark33, mark35, template177, [
       (EN.Certificate.SharedKeys.v16123, maskMove104), (EN.Certificate.SharedKeys.v17435,
       maskMove863)]⟩,
     ⟨(blockIndex 33), (blockIndex 36), mark33, mark36, template177, [
       (EN.Certificate.SharedKeys.v16122, maskMove105), (EN.Certificate.SharedKeys.v17427,
       maskMove864)]⟩,
     ⟨(blockIndex 33), (blockIndex 37), mark33, mark37, template177, [
       (EN.Certificate.SharedKeys.v16124, maskMove104), (EN.Certificate.SharedKeys.v17437,
       maskMove863)]⟩,
     ⟨(blockIndex 33), (blockIndex 38), mark33, mark38, template177, [
       (EN.Certificate.SharedKeys.v16125, maskMove104), (EN.Certificate.SharedKeys.v17438,
       maskMove863)]⟩,
     ⟨(blockIndex 33), (blockIndex 39), mark33, mark39, template177, [
       (EN.Certificate.SharedKeys.v16125, maskMove105), (EN.Certificate.SharedKeys.v17436,
       maskMove864)]⟩,
     ⟨(blockIndex 33), (blockIndex 40), mark33, mark40, template178, [
       (EN.Certificate.SharedKeys.v04380, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 41), mark33, mark41, template179, [
       (EN.Certificate.SharedKeys.v17081, maskMove117), (EN.Certificate.SharedKeys.v19226,
       maskMove869)]⟩,
     ⟨(blockIndex 33), (blockIndex 42), mark33, mark42, template178, [
       (EN.Certificate.SharedKeys.v04397, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 43), mark33, mark43, template179, [
       (EN.Certificate.SharedKeys.v17087, maskMove117), (EN.Certificate.SharedKeys.v19232,
       maskMove869)]⟩,
     ⟨(blockIndex 33), (blockIndex 44), mark33, mark44, template178, [
       (EN.Certificate.SharedKeys.v04403, maskMove12)]⟩,
     ⟨(blockIndex 33), (blockIndex 45), mark33, mark45, template179, [
       (EN.Certificate.SharedKeys.v17088, maskMove117), (EN.Certificate.SharedKeys.v19234,
       maskMove869)]⟩,
     ⟨(blockIndex 33), (blockIndex 46), mark33, mark46, template178, [
       (EN.Certificate.SharedKeys.v04409, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 47), mark33, mark47, template179, [
       (EN.Certificate.SharedKeys.v17089, maskMove117), (EN.Certificate.SharedKeys.v19235,
       maskMove869)]⟩,
     ⟨(blockIndex 33), (blockIndex 48), mark33, mark48, template178, [
       (EN.Certificate.SharedKeys.v04415, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 49), mark33, mark49, template179, [
       (EN.Certificate.SharedKeys.v17090, maskMove117), (EN.Certificate.SharedKeys.v19236,
       maskMove869)]⟩,
     ⟨(blockIndex 33), (blockIndex 50), mark33, mark50, template178, [
       (EN.Certificate.SharedKeys.v04422, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 51), mark33, mark51, template179, [
       (EN.Certificate.SharedKeys.v17091, maskMove117), (EN.Certificate.SharedKeys.v19238,
       maskMove869)]⟩,
     ⟨(blockIndex 33), (blockIndex 52), mark33, mark52, template179, [
       (EN.Certificate.SharedKeys.v17092, maskMove117), (EN.Certificate.SharedKeys.v19239,
       maskMove869)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), mark33, mark53, template180, [
       (EN.Certificate.SharedKeys.v17198, maskMove120), (EN.Certificate.SharedKeys.v19295,
       maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 54), mark33, mark54, template180, [
       (EN.Certificate.SharedKeys.v17205, maskMove120), (EN.Certificate.SharedKeys.v19308,
       maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 55), mark33, mark55, template180, [
       (EN.Certificate.SharedKeys.v17207, maskMove120), (EN.Certificate.SharedKeys.v19310,
       maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), mark33, mark56, template180, [
       (EN.Certificate.SharedKeys.v17208, maskMove120), (EN.Certificate.SharedKeys.v19311,
       maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), mark33, mark57, template180, [
       (EN.Certificate.SharedKeys.v17206, maskMove120), (EN.Certificate.SharedKeys.v19302,
       maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), mark33, mark58, template180, [
       (EN.Certificate.SharedKeys.v17209, maskMove120), (EN.Certificate.SharedKeys.v19312,
       maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), mark33, mark59, template180, [
       (EN.Certificate.SharedKeys.v17210, maskMove120), (EN.Certificate.SharedKeys.v19314,
       maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), mark33, mark60, template180, [
       (EN.Certificate.SharedKeys.v17211, maskMove120), (EN.Certificate.SharedKeys.v19315,
       maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 61), mark33, mark61, template181, [
       (EN.Certificate.SharedKeys.v17353, maskMove129), (EN.Certificate.SharedKeys.v19761,
       maskMove878)]⟩,
     ⟨(blockIndex 33), (blockIndex 62), mark33, mark62, template181, [
       (EN.Certificate.SharedKeys.v17360, maskMove129), (EN.Certificate.SharedKeys.v19768,
       maskMove878)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), mark33, mark63, template181, [
       (EN.Certificate.SharedKeys.v17361, maskMove129), (EN.Certificate.SharedKeys.v19770,
       maskMove878)]⟩,
     ⟨(blockIndex 33), (blockIndex 64), mark33, mark64, template181, [
       (EN.Certificate.SharedKeys.v17362, maskMove129), (EN.Certificate.SharedKeys.v19771,
       maskMove878)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5088
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5120


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 65), mark33, mark65, template181, [
      (EN.Certificate.SharedKeys.v17363, maskMove129), (EN.Certificate.SharedKeys.v19773,
      maskMove878)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), mark33, mark66, template181, [
       (EN.Certificate.SharedKeys.v17365, maskMove129), (EN.Certificate.SharedKeys.v19775,
       maskMove878)]⟩,
     ⟨(blockIndex 33), (blockIndex 67), mark33, mark67, template181, [
       (EN.Certificate.SharedKeys.v17364, maskMove129), (EN.Certificate.SharedKeys.v19772,
       maskMove878)]⟩,
     ⟨(blockIndex 33), (blockIndex 68), mark33, mark68, template181, [
       (EN.Certificate.SharedKeys.v17366, maskMove129), (EN.Certificate.SharedKeys.v19776,
       maskMove878)]⟩,
     ⟨(blockIndex 33), (blockIndex 69), mark33, mark69, template182, [
       (EN.Certificate.SharedKeys.v17419, maskMove135), (EN.Certificate.SharedKeys.v19846,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 70), mark33, mark70, template182, [
       (EN.Certificate.SharedKeys.v17425, maskMove135), (EN.Certificate.SharedKeys.v19861,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 71), mark33, mark71, template182, [
       (EN.Certificate.SharedKeys.v17427, maskMove135), (EN.Certificate.SharedKeys.v19863,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 72), mark33, mark72, template182, [
       (EN.Certificate.SharedKeys.v17428, maskMove135), (EN.Certificate.SharedKeys.v19864,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 73), mark33, mark73, template182, [
       (EN.Certificate.SharedKeys.v17426, maskMove135), (EN.Certificate.SharedKeys.v19854,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 74), mark33, mark74, template182, [
       (EN.Certificate.SharedKeys.v17429, maskMove135), (EN.Certificate.SharedKeys.v19866,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 75), mark33, mark75, template182, [
       (EN.Certificate.SharedKeys.v17431, maskMove135), (EN.Certificate.SharedKeys.v19868,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 76), mark33, mark76, template182, [
       (EN.Certificate.SharedKeys.v17430, maskMove135), (EN.Certificate.SharedKeys.v19865,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 77), mark33, mark77, template182, [
       (EN.Certificate.SharedKeys.v17432, maskMove135), (EN.Certificate.SharedKeys.v19869,
       maskMove881)]⟩,
     ⟨(blockIndex 33), (blockIndex 78), mark33, mark78, template200, [
       (EN.Certificate.SharedKeys.v04379, maskMove11)]⟩,
     ⟨(blockIndex 33), (blockIndex 79), mark33, mark79, template201, [
       (EN.Certificate.SharedKeys.v17082, maskMove161), (EN.Certificate.SharedKeys.v19227,
       maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 80), mark33, mark80, template200, [
       (EN.Certificate.SharedKeys.v04396, maskMove11)]⟩,
     ⟨(blockIndex 33), (blockIndex 81), mark33, mark81, template201, [
       (EN.Certificate.SharedKeys.v17093, maskMove161), (EN.Certificate.SharedKeys.v19241,
       maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 82), mark33, mark82, template200, [
       (EN.Certificate.SharedKeys.v04403, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 83), mark33, mark83, template201, [
       (EN.Certificate.SharedKeys.v17088, maskMove161), (EN.Certificate.SharedKeys.v19234,
       maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 84), mark33, mark84, template200, [
       (EN.Certificate.SharedKeys.v04408, maskMove11)]⟩,
     ⟨(blockIndex 33), (blockIndex 85), mark33, mark85, template201, [
       (EN.Certificate.SharedKeys.v17095, maskMove161), (EN.Certificate.SharedKeys.v19242,
       maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 86), mark33, mark86, template200, [
       (EN.Certificate.SharedKeys.v04414, maskMove11)]⟩,
     ⟨(blockIndex 33), (blockIndex 87), mark33, mark87, template201, [
       (EN.Certificate.SharedKeys.v17097, maskMove161), (EN.Certificate.SharedKeys.v19244,
       maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 88), mark33, mark88, template200, [
       (EN.Certificate.SharedKeys.v04421, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 89), mark33, mark89, template201, [
       (EN.Certificate.SharedKeys.v17096, maskMove161), (EN.Certificate.SharedKeys.v19243,
       maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 90), mark33, mark90, template201, [
       (EN.Certificate.SharedKeys.v17099, maskMove161), (EN.Certificate.SharedKeys.v19245,
       maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 91), mark33, mark91, template202, [
       (EN.Certificate.SharedKeys.v17200, maskMove163), (EN.Certificate.SharedKeys.v19296,
       maskMove910)]⟩,
     ⟨(blockIndex 33), (blockIndex 92), mark33, mark92, template202, [
       (EN.Certificate.SharedKeys.v17218, maskMove163), (EN.Certificate.SharedKeys.v19317,
       maskMove910)]⟩,
     ⟨(blockIndex 33), (blockIndex 93), mark33, mark93, template202, [
       (EN.Certificate.SharedKeys.v17207, maskMove163), (EN.Certificate.SharedKeys.v19310,
       maskMove910)]⟩,
     ⟨(blockIndex 33), (blockIndex 94), mark33, mark94, template202, [
       (EN.Certificate.SharedKeys.v17220, maskMove163), (EN.Certificate.SharedKeys.v19318,
       maskMove910)]⟩,
     ⟨(blockIndex 33), (blockIndex 95), mark33, mark95, template202, [
       (EN.Certificate.SharedKeys.v17213, maskMove163), (EN.Certificate.SharedKeys.v19303,
       maskMove910)]⟩,
     ⟨(blockIndex 33), (blockIndex 96), mark33, mark96, template202, [
       (EN.Certificate.SharedKeys.v17222, maskMove163), (EN.Certificate.SharedKeys.v19320,
       maskMove910)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5120
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5152


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 97), mark33, mark97, template202, [
      (EN.Certificate.SharedKeys.v17221, maskMove163), (EN.Certificate.SharedKeys.v19319,
      maskMove910)]⟩,
     ⟨(blockIndex 33), (blockIndex 98), mark33, mark98, template202, [
       (EN.Certificate.SharedKeys.v17224, maskMove163), (EN.Certificate.SharedKeys.v19321,
       maskMove910)]⟩,
     ⟨(blockIndex 33), (blockIndex 99), mark33, mark99, template203, [
       (EN.Certificate.SharedKeys.v17354, maskMove168), (EN.Certificate.SharedKeys.v19762,
       maskMove915)]⟩,
     ⟨(blockIndex 33), (blockIndex 100), mark33, mark100, template203, [
       (EN.Certificate.SharedKeys.v17367, maskMove168), (EN.Certificate.SharedKeys.v19778,
       maskMove915)]⟩,
     ⟨(blockIndex 33), (blockIndex 101), mark33, mark101, template203, [
       (EN.Certificate.SharedKeys.v17361, maskMove168), (EN.Certificate.SharedKeys.v19770,
       maskMove915)]⟩,
     ⟨(blockIndex 33), (blockIndex 102), mark33, mark102, template203, [
       (EN.Certificate.SharedKeys.v17369, maskMove168), (EN.Certificate.SharedKeys.v19779,
       maskMove915)]⟩,
     ⟨(blockIndex 33), (blockIndex 103), mark33, mark103, template203, [
       (EN.Certificate.SharedKeys.v17372, maskMove168), (EN.Certificate.SharedKeys.v19782,
       maskMove915)]⟩,
     ⟨(blockIndex 33), (blockIndex 104), mark33, mark104, template203, [
       (EN.Certificate.SharedKeys.v17370, maskMove168), (EN.Certificate.SharedKeys.v19781,
       maskMove915)]⟩,
     ⟨(blockIndex 33), (blockIndex 105), mark33, mark105, template203, [
       (EN.Certificate.SharedKeys.v17371, maskMove168), (EN.Certificate.SharedKeys.v19780,
       maskMove915)]⟩,
     ⟨(blockIndex 33), (blockIndex 106), mark33, mark106, template203, [
       (EN.Certificate.SharedKeys.v17374, maskMove168), (EN.Certificate.SharedKeys.v19783,
       maskMove915)]⟩,
     ⟨(blockIndex 33), (blockIndex 107), mark33, mark107, template204, [
       (EN.Certificate.SharedKeys.v17420, maskMove173), (EN.Certificate.SharedKeys.v19847,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 108), mark33, mark108, template204, [
       (EN.Certificate.SharedKeys.v17433, maskMove173), (EN.Certificate.SharedKeys.v19871,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 109), mark33, mark109, template204, [
       (EN.Certificate.SharedKeys.v17427, maskMove173), (EN.Certificate.SharedKeys.v19863,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 110), mark33, mark110, template204, [
       (EN.Certificate.SharedKeys.v17435, maskMove173), (EN.Certificate.SharedKeys.v19872,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 111), mark33, mark111, template204, [
       (EN.Certificate.SharedKeys.v17427, maskMove174), (EN.Certificate.SharedKeys.v19855,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 112), mark33, mark112, template204, [
       (EN.Certificate.SharedKeys.v17437, maskMove173), (EN.Certificate.SharedKeys.v19875,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 113), mark33, mark113, template204, [
       (EN.Certificate.SharedKeys.v17436, maskMove173), (EN.Certificate.SharedKeys.v19874,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 114), mark33, mark114, template204, [
       (EN.Certificate.SharedKeys.v17436, maskMove174), (EN.Certificate.SharedKeys.v19873,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 115), mark33, mark115, template204, [
       (EN.Certificate.SharedKeys.v17439, maskMove173), (EN.Certificate.SharedKeys.v19876,
       maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 116), mark33, mark116, template183, [
       (EN.Certificate.SharedKeys.v19226, maskMove211), (EN.Certificate.SharedKeys.v20894,
       maskMove947)]⟩,
     ⟨(blockIndex 33), (blockIndex 117), mark33, mark117, template183, [
       (EN.Certificate.SharedKeys.v19232, maskMove211), (EN.Certificate.SharedKeys.v20898,
       maskMove947)]⟩,
     ⟨(blockIndex 33), (blockIndex 118), mark33, mark118, template183, [
       (EN.Certificate.SharedKeys.v19233, maskMove211), (EN.Certificate.SharedKeys.v20899,
       maskMove947)]⟩,
     ⟨(blockIndex 33), (blockIndex 119), mark33, mark119, template183, [
       (EN.Certificate.SharedKeys.v19235, maskMove211), (EN.Certificate.SharedKeys.v20900,
       maskMove947)]⟩,
     ⟨(blockIndex 33), (blockIndex 120), mark33, mark120, template183, [
       (EN.Certificate.SharedKeys.v19236, maskMove211), (EN.Certificate.SharedKeys.v20901,
       maskMove947)]⟩,
     ⟨(blockIndex 33), (blockIndex 121), mark33, mark121, template183, [
       (EN.Certificate.SharedKeys.v19237, maskMove211), (EN.Certificate.SharedKeys.v20902,
       maskMove947)]⟩,
     ⟨(blockIndex 33), (blockIndex 122), mark33, mark122, template183, [
       (EN.Certificate.SharedKeys.v19239, maskMove211), (EN.Certificate.SharedKeys.v20903,
       maskMove947)]⟩,
     ⟨(blockIndex 33), (blockIndex 123), mark33, mark123, template183, [
       (EN.Certificate.SharedKeys.v19240, maskMove211), (EN.Certificate.SharedKeys.v20904,
       maskMove947)]⟩,
     ⟨(blockIndex 33), (blockIndex 124), mark33, mark124, template184, [
       (EN.Certificate.SharedKeys.v19295, maskMove215), (EN.Certificate.SharedKeys.v20916,
       maskMove954)]⟩,
     ⟨(blockIndex 33), (blockIndex 125), mark33, mark125, template184, [
       (EN.Certificate.SharedKeys.v19308, maskMove215), (EN.Certificate.SharedKeys.v20920,
       maskMove954)]⟩,
     ⟨(blockIndex 33), (blockIndex 126), mark33, mark126, template184, [
       (EN.Certificate.SharedKeys.v19309, maskMove215), (EN.Certificate.SharedKeys.v20921,
       maskMove954)]⟩,
     ⟨(blockIndex 33), (blockIndex 127), mark33, mark127, template184, [
       (EN.Certificate.SharedKeys.v19311, maskMove215), (EN.Certificate.SharedKeys.v20922,
       maskMove954)]⟩,
     ⟨(blockIndex 33), (blockIndex 128), mark33, mark128, template184, [
       (EN.Certificate.SharedKeys.v19302, maskMove215), (EN.Certificate.SharedKeys.v20916,
       maskMove958)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5152
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5184


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 129), mark33, mark129, template184, [
      (EN.Certificate.SharedKeys.v19312, maskMove215), (EN.Certificate.SharedKeys.v20923,
      maskMove954)]⟩,
     ⟨(blockIndex 33), (blockIndex 130), mark33, mark130, template184, [
       (EN.Certificate.SharedKeys.v19313, maskMove215), (EN.Certificate.SharedKeys.v20924,
       maskMove954)]⟩,
     ⟨(blockIndex 33), (blockIndex 131), mark33, mark131, template184, [
       (EN.Certificate.SharedKeys.v19315, maskMove215), (EN.Certificate.SharedKeys.v20923,
       maskMove958)]⟩,
     ⟨(blockIndex 33), (blockIndex 132), mark33, mark132, template184, [
       (EN.Certificate.SharedKeys.v19316, maskMove215), (EN.Certificate.SharedKeys.v20924,
       maskMove958)]⟩,
     ⟨(blockIndex 33), (blockIndex 133), mark33, mark133, template185, [
       (EN.Certificate.SharedKeys.v19761, maskMove227), (EN.Certificate.SharedKeys.v21042,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 134), mark33, mark134, template185, [
       (EN.Certificate.SharedKeys.v19768, maskMove227), (EN.Certificate.SharedKeys.v21047,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 135), mark33, mark135, template185, [
       (EN.Certificate.SharedKeys.v19769, maskMove227), (EN.Certificate.SharedKeys.v21048,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 136), mark33, mark136, template185, [
       (EN.Certificate.SharedKeys.v19771, maskMove227), (EN.Certificate.SharedKeys.v21049,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 137), mark33, mark137, template185, [
       (EN.Certificate.SharedKeys.v19773, maskMove227), (EN.Certificate.SharedKeys.v21051,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 138), mark33, mark138, template185, [
       (EN.Certificate.SharedKeys.v19774, maskMove227), (EN.Certificate.SharedKeys.v21052,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 139), mark33, mark139, template185, [
       (EN.Certificate.SharedKeys.v19772, maskMove227), (EN.Certificate.SharedKeys.v21050,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 140), mark33, mark140, template185, [
       (EN.Certificate.SharedKeys.v19776, maskMove227), (EN.Certificate.SharedKeys.v21053,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 141), mark33, mark141, template185, [
       (EN.Certificate.SharedKeys.v19777, maskMove227), (EN.Certificate.SharedKeys.v21054,
       maskMove966)]⟩,
     ⟨(blockIndex 33), (blockIndex 142), mark33, mark142, template186, [
       (EN.Certificate.SharedKeys.v19846, maskMove232), (EN.Certificate.SharedKeys.v21070,
       maskMove973)]⟩,
     ⟨(blockIndex 33), (blockIndex 143), mark33, mark143, template186, [
       (EN.Certificate.SharedKeys.v19861, maskMove232), (EN.Certificate.SharedKeys.v21075,
       maskMove973)]⟩,
     ⟨(blockIndex 33), (blockIndex 144), mark33, mark144, template186, [
       (EN.Certificate.SharedKeys.v19862, maskMove232), (EN.Certificate.SharedKeys.v21076,
       maskMove973)]⟩,
     ⟨(blockIndex 33), (blockIndex 145), mark33, mark145, template186, [
       (EN.Certificate.SharedKeys.v19864, maskMove232), (EN.Certificate.SharedKeys.v21077,
       maskMove973)]⟩,
     ⟨(blockIndex 33), (blockIndex 146), mark33, mark146, template186, [
       (EN.Certificate.SharedKeys.v19854, maskMove232), (EN.Certificate.SharedKeys.v21070,
       maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 147), mark33, mark147, template186, [
       (EN.Certificate.SharedKeys.v19866, maskMove232), (EN.Certificate.SharedKeys.v21079,
       maskMove973)]⟩,
     ⟨(blockIndex 33), (blockIndex 148), mark33, mark148, template186, [
       (EN.Certificate.SharedKeys.v19867, maskMove232), (EN.Certificate.SharedKeys.v21080,
       maskMove973)]⟩,
     ⟨(blockIndex 33), (blockIndex 149), mark33, mark149, template186, [
       (EN.Certificate.SharedKeys.v19865, maskMove232), (EN.Certificate.SharedKeys.v21078,
       maskMove973)]⟩,
     ⟨(blockIndex 33), (blockIndex 150), mark33, mark150, template186, [
       (EN.Certificate.SharedKeys.v19869, maskMove232), (EN.Certificate.SharedKeys.v21079,
       maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 151), mark33, mark151, template186, [
       (EN.Certificate.SharedKeys.v19870, maskMove232), (EN.Certificate.SharedKeys.v21080,
       maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 152), mark33, mark152, template187, [
       (EN.Certificate.SharedKeys.v04378, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 153), mark33, mark153, template188, [
       (EN.Certificate.SharedKeys.v17467, maskMove298), (EN.Certificate.SharedKeys.v20239,
       maskMove1057)]⟩,
     ⟨(blockIndex 33), (blockIndex 154), mark33, mark154, template187, [
       (EN.Certificate.SharedKeys.v04395, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 155), mark33, mark155, template188, [
       (EN.Certificate.SharedKeys.v17474, maskMove298), (EN.Certificate.SharedKeys.v20257,
       maskMove1057)]⟩,
     ⟨(blockIndex 33), (blockIndex 156), mark33, mark156, template187, [
       (EN.Certificate.SharedKeys.v04401, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 157), mark33, mark157, template188, [
       (EN.Certificate.SharedKeys.v17475, maskMove298), (EN.Certificate.SharedKeys.v20258,
       maskMove1057)]⟩,
     ⟨(blockIndex 33), (blockIndex 158), mark33, mark158, template187, [
       (EN.Certificate.SharedKeys.v04407, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 159), mark33, mark159, template188, [
       (EN.Certificate.SharedKeys.v17471, maskMove298), (EN.Certificate.SharedKeys.v20252,
       maskMove1057)]⟩,
     ⟨(blockIndex 33), (blockIndex 160), mark33, mark160, template187, [
       (EN.Certificate.SharedKeys.v04413, maskMove10)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5184
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5216


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 161), mark33, mark161, template188, [
      (EN.Certificate.SharedKeys.v17476, maskMove298), (EN.Certificate.SharedKeys.v20260,
      maskMove1057)]⟩,
     ⟨(blockIndex 33), (blockIndex 162), mark33, mark162, template187, [
       (EN.Certificate.SharedKeys.v04419, maskMove10)]⟩,
     ⟨(blockIndex 33), (blockIndex 163), mark33, mark163, template188, [
       (EN.Certificate.SharedKeys.v17477, maskMove298), (EN.Certificate.SharedKeys.v20261,
       maskMove1057)]⟩,
     ⟨(blockIndex 33), (blockIndex 164), mark33, mark164, template188, [
       (EN.Certificate.SharedKeys.v17478, maskMove298), (EN.Certificate.SharedKeys.v20263,
       maskMove1057)]⟩,
     ⟨(blockIndex 33), (blockIndex 165), mark33, mark165, template189, [
       (EN.Certificate.SharedKeys.v17499, maskMove305), (EN.Certificate.SharedKeys.v20318,
       maskMove1061)]⟩,
     ⟨(blockIndex 33), (blockIndex 166), mark33, mark166, template189, [
       (EN.Certificate.SharedKeys.v17507, maskMove305), (EN.Certificate.SharedKeys.v20344,
       maskMove1061)]⟩,
     ⟨(blockIndex 33), (blockIndex 167), mark33, mark167, template189, [
       (EN.Certificate.SharedKeys.v17508, maskMove305), (EN.Certificate.SharedKeys.v20345,
       maskMove1061)]⟩,
     ⟨(blockIndex 33), (blockIndex 168), mark33, mark168, template189, [
       (EN.Certificate.SharedKeys.v17504, maskMove305), (EN.Certificate.SharedKeys.v20339,
       maskMove1061)]⟩,
     ⟨(blockIndex 33), (blockIndex 169), mark33, mark169, template189, [
       (EN.Certificate.SharedKeys.v17504, maskMove306), (EN.Certificate.SharedKeys.v20326,
       maskMove1061)]⟩,
     ⟨(blockIndex 33), (blockIndex 170), mark33, mark170, template189, [
       (EN.Certificate.SharedKeys.v17509, maskMove305), (EN.Certificate.SharedKeys.v20347,
       maskMove1061)]⟩,
     ⟨(blockIndex 33), (blockIndex 171), mark33, mark171, template189, [
       (EN.Certificate.SharedKeys.v17510, maskMove305), (EN.Certificate.SharedKeys.v20348,
       maskMove1061)]⟩,
     ⟨(blockIndex 33), (blockIndex 172), mark33, mark172, template189, [
       (EN.Certificate.SharedKeys.v17511, maskMove305), (EN.Certificate.SharedKeys.v20350,
       maskMove1061)]⟩,
     ⟨(blockIndex 33), (blockIndex 173), mark33, mark173, template190, [
       (EN.Certificate.SharedKeys.v17555, maskMove317), (EN.Certificate.SharedKeys.v20505,
       maskMove1073)]⟩,
     ⟨(blockIndex 33), (blockIndex 174), mark33, mark174, template190, [
       (EN.Certificate.SharedKeys.v17562, maskMove317), (EN.Certificate.SharedKeys.v20526,
       maskMove1073)]⟩,
     ⟨(blockIndex 33), (blockIndex 175), mark33, mark175, template190, [
       (EN.Certificate.SharedKeys.v17563, maskMove317), (EN.Certificate.SharedKeys.v20527,
       maskMove1073)]⟩,
     ⟨(blockIndex 33), (blockIndex 176), mark33, mark176, template190, [
       (EN.Certificate.SharedKeys.v17558, maskMove317), (EN.Certificate.SharedKeys.v20520,
       maskMove1073)]⟩,
     ⟨(blockIndex 33), (blockIndex 177), mark33, mark177, template190, [
       (EN.Certificate.SharedKeys.v17564, maskMove317), (EN.Certificate.SharedKeys.v20530,
       maskMove1073)]⟩,
     ⟨(blockIndex 33), (blockIndex 178), mark33, mark178, template190, [
       (EN.Certificate.SharedKeys.v17565, maskMove317), (EN.Certificate.SharedKeys.v20531,
       maskMove1073)]⟩,
     ⟨(blockIndex 33), (blockIndex 179), mark33, mark179, template190, [
       (EN.Certificate.SharedKeys.v17560, maskMove321), (EN.Certificate.SharedKeys.v20528,
       maskMove1073)]⟩,
     ⟨(blockIndex 33), (blockIndex 180), mark33, mark180, template190, [
       (EN.Certificate.SharedKeys.v17566, maskMove317), (EN.Certificate.SharedKeys.v20533,
       maskMove1073)]⟩,
     ⟨(blockIndex 33), (blockIndex 181), mark33, mark181, template191, [
       (EN.Certificate.SharedKeys.v17595, maskMove326), (EN.Certificate.SharedKeys.v20602,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 182), mark33, mark182, template191, [
       (EN.Certificate.SharedKeys.v17610, maskMove326), (EN.Certificate.SharedKeys.v20632,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 183), mark33, mark183, template191, [
       (EN.Certificate.SharedKeys.v17611, maskMove326), (EN.Certificate.SharedKeys.v20633,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 184), mark33, mark184, template191, [
       (EN.Certificate.SharedKeys.v17606, maskMove326), (EN.Certificate.SharedKeys.v20626,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 185), mark33, mark185, template191, [
       (EN.Certificate.SharedKeys.v17601, maskMove326), (EN.Certificate.SharedKeys.v20611,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 186), mark33, mark186, template191, [
       (EN.Certificate.SharedKeys.v17613, maskMove326), (EN.Certificate.SharedKeys.v20636,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 187), mark33, mark187, template191, [
       (EN.Certificate.SharedKeys.v17614, maskMove326), (EN.Certificate.SharedKeys.v20637,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 188), mark33, mark188, template191, [
       (EN.Certificate.SharedKeys.v17612, maskMove326), (EN.Certificate.SharedKeys.v20634,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 189), mark33, mark189, template191, [
       (EN.Certificate.SharedKeys.v17615, maskMove326), (EN.Certificate.SharedKeys.v20639,
       maskMove1078)]⟩,
     ⟨(blockIndex 33), (blockIndex 190), mark33, mark190, template192, [
       (EN.Certificate.SharedKeys.v20237, maskMove367), (EN.Certificate.SharedKeys.v21188,
       maskMove1104)]⟩,
     ⟨(blockIndex 33), (blockIndex 191), mark33, mark191, template192, [
       (EN.Certificate.SharedKeys.v20244, maskMove367), (EN.Certificate.SharedKeys.v21195,
       maskMove1104)]⟩,
     ⟨(blockIndex 33), (blockIndex 192), mark33, mark192, template192, [
       (EN.Certificate.SharedKeys.v20246, maskMove367), (EN.Certificate.SharedKeys.v21198,
       maskMove1104)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5216
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5248


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 193), mark33, mark193, template192, [
      (EN.Certificate.SharedKeys.v20245, maskMove367), (EN.Certificate.SharedKeys.v21197,
      maskMove1104)]⟩,
     ⟨(blockIndex 33), (blockIndex 194), mark33, mark194, template192, [
       (EN.Certificate.SharedKeys.v20247, maskMove367), (EN.Certificate.SharedKeys.v21199,
       maskMove1104)]⟩,
     ⟨(blockIndex 33), (blockIndex 195), mark33, mark195, template192, [
       (EN.Certificate.SharedKeys.v20248, maskMove367), (EN.Certificate.SharedKeys.v21201,
       maskMove1104)]⟩,
     ⟨(blockIndex 33), (blockIndex 196), mark33, mark196, template192, [
       (EN.Certificate.SharedKeys.v20249, maskMove367), (EN.Certificate.SharedKeys.v21202,
       maskMove1104)]⟩,
     ⟨(blockIndex 33), (blockIndex 197), mark33, mark197, template192, [
       (EN.Certificate.SharedKeys.v20250, maskMove367), (EN.Certificate.SharedKeys.v21204,
       maskMove1104)]⟩,
     ⟨(blockIndex 33), (blockIndex 198), mark33, mark198, template193, [
       (EN.Certificate.SharedKeys.v20316, maskMove370), (EN.Certificate.SharedKeys.v21231,
       maskMove1108)]⟩,
     ⟨(blockIndex 33), (blockIndex 199), mark33, mark199, template193, [
       (EN.Certificate.SharedKeys.v20331, maskMove370), (EN.Certificate.SharedKeys.v21238,
       maskMove1108)]⟩,
     ⟨(blockIndex 33), (blockIndex 200), mark33, mark200, template193, [
       (EN.Certificate.SharedKeys.v20333, maskMove370), (EN.Certificate.SharedKeys.v21240,
       maskMove1110)]⟩,
     ⟨(blockIndex 33), (blockIndex 201), mark33, mark201, template193, [
       (EN.Certificate.SharedKeys.v20332, maskMove370), (EN.Certificate.SharedKeys.v21240,
       maskMove1108)]⟩,
     ⟨(blockIndex 33), (blockIndex 202), mark33, mark202, template193, [
       (EN.Certificate.SharedKeys.v20324, maskMove370), (EN.Certificate.SharedKeys.v21231,
       maskMove1110)]⟩,
     ⟨(blockIndex 33), (blockIndex 203), mark33, mark203, template193, [
       (EN.Certificate.SharedKeys.v20334, maskMove370), (EN.Certificate.SharedKeys.v21241,
       maskMove1108)]⟩,
     ⟨(blockIndex 33), (blockIndex 204), mark33, mark204, template193, [
       (EN.Certificate.SharedKeys.v20335, maskMove370), (EN.Certificate.SharedKeys.v21243,
       maskMove1108)]⟩,
     ⟨(blockIndex 33), (blockIndex 205), mark33, mark205, template193, [
       (EN.Certificate.SharedKeys.v20336, maskMove370), (EN.Certificate.SharedKeys.v21241,
       maskMove1110)]⟩,
     ⟨(blockIndex 33), (blockIndex 206), mark33, mark206, template193, [
       (EN.Certificate.SharedKeys.v20337, maskMove370), (EN.Certificate.SharedKeys.v21243,
       maskMove1110)]⟩,
     ⟨(blockIndex 33), (blockIndex 207), mark33, mark207, template194, [
       (EN.Certificate.SharedKeys.v20503, maskMove376), (EN.Certificate.SharedKeys.v21301,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 208), mark33, mark208, template194, [
       (EN.Certificate.SharedKeys.v20511, maskMove376), (EN.Certificate.SharedKeys.v21309,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 209), mark33, mark209, template194, [
       (EN.Certificate.SharedKeys.v20513, maskMove376), (EN.Certificate.SharedKeys.v21312,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 210), mark33, mark210, template194, [
       (EN.Certificate.SharedKeys.v20512, maskMove376), (EN.Certificate.SharedKeys.v21311,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 211), mark33, mark211, template194, [
       (EN.Certificate.SharedKeys.v20515, maskMove376), (EN.Certificate.SharedKeys.v21314,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 212), mark33, mark212, template194, [
       (EN.Certificate.SharedKeys.v20516, maskMove376), (EN.Certificate.SharedKeys.v21316,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 213), mark33, mark213, template194, [
       (EN.Certificate.SharedKeys.v20514, maskMove376), (EN.Certificate.SharedKeys.v21313,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 214), mark33, mark214, template194, [
       (EN.Certificate.SharedKeys.v20517, maskMove376), (EN.Certificate.SharedKeys.v21317,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 215), mark33, mark215, template194, [
       (EN.Certificate.SharedKeys.v20518, maskMove376), (EN.Certificate.SharedKeys.v21319,
       maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 216), mark33, mark216, template195, [
       (EN.Certificate.SharedKeys.v20600, maskMove379), (EN.Certificate.SharedKeys.v21353,
       maskMove1126)]⟩,
     ⟨(blockIndex 33), (blockIndex 217), mark33, mark217, template195, [
       (EN.Certificate.SharedKeys.v20617, maskMove379), (EN.Certificate.SharedKeys.v21361,
       maskMove1126)]⟩,
     ⟨(blockIndex 33), (blockIndex 218), mark33, mark218, template195, [
       (EN.Certificate.SharedKeys.v20619, maskMove379), (EN.Certificate.SharedKeys.v21363,
       maskMove1128)]⟩,
     ⟨(blockIndex 33), (blockIndex 219), mark33, mark219, template195, [
       (EN.Certificate.SharedKeys.v20618, maskMove379), (EN.Certificate.SharedKeys.v21363,
       maskMove1126)]⟩,
     ⟨(blockIndex 33), (blockIndex 220), mark33, mark220, template195, [
       (EN.Certificate.SharedKeys.v20609, maskMove379), (EN.Certificate.SharedKeys.v21353,
       maskMove1128)]⟩,
     ⟨(blockIndex 33), (blockIndex 221), mark33, mark221, template195, [
       (EN.Certificate.SharedKeys.v20621, maskMove379), (EN.Certificate.SharedKeys.v21365,
       maskMove1126)]⟩,
     ⟨(blockIndex 33), (blockIndex 222), mark33, mark222, template195, [
       (EN.Certificate.SharedKeys.v20622, maskMove379), (EN.Certificate.SharedKeys.v21367,
       maskMove1126)]⟩,
     ⟨(blockIndex 33), (blockIndex 223), mark33, mark223, template195, [
       (EN.Certificate.SharedKeys.v20620, maskMove379), (EN.Certificate.SharedKeys.v21364,
       maskMove1126)]⟩,
     ⟨(blockIndex 33), (blockIndex 224), mark33, mark224, template195, [
       (EN.Certificate.SharedKeys.v20623, maskMove379), (EN.Certificate.SharedKeys.v21365,
       maskMove1128)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5248
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0075 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5280


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 225), mark33, mark225, template195, [
      (EN.Certificate.SharedKeys.v20624, maskMove379), (EN.Certificate.SharedKeys.v21367,
      maskMove1128)]⟩,
     ⟨(blockIndex 33), (blockIndex 226), mark33, mark226, template205, [
       (EN.Certificate.SharedKeys.v20239, maskMove492), (EN.Certificate.SharedKeys.v21190,
       maskMove1228)]⟩,
     ⟨(blockIndex 33), (blockIndex 227), mark33, mark227, template205, [
       (EN.Certificate.SharedKeys.v20257, maskMove492), (EN.Certificate.SharedKeys.v21211,
       maskMove1228)]⟩,
     ⟨(blockIndex 33), (blockIndex 228), mark33, mark228, template205, [
       (EN.Certificate.SharedKeys.v20246, maskMove492), (EN.Certificate.SharedKeys.v21198,
       maskMove1228)]⟩,
     ⟨(blockIndex 33), (blockIndex 229), mark33, mark229, template205, [
       (EN.Certificate.SharedKeys.v20252, maskMove492), (EN.Certificate.SharedKeys.v21206,
       maskMove1228)]⟩,
     ⟨(blockIndex 33), (blockIndex 230), mark33, mark230, template205, [
       (EN.Certificate.SharedKeys.v20260, maskMove492), (EN.Certificate.SharedKeys.v21213,
       maskMove1228)]⟩,
     ⟨(blockIndex 33), (blockIndex 231), mark33, mark231, template205, [
       (EN.Certificate.SharedKeys.v20259, maskMove492), (EN.Certificate.SharedKeys.v21212,
       maskMove1228)]⟩,
     ⟨(blockIndex 33), (blockIndex 232), mark33, mark232, template205, [
       (EN.Certificate.SharedKeys.v20262, maskMove492), (EN.Certificate.SharedKeys.v21214,
       maskMove1228)]⟩,
     ⟨(blockIndex 33), (blockIndex 233), mark33, mark233, template205, [
       (EN.Certificate.SharedKeys.v20263, maskMove492), (EN.Certificate.SharedKeys.v21215,
       maskMove1228)]⟩,
     ⟨(blockIndex 33), (blockIndex 234), mark33, mark234, template206, [
       (EN.Certificate.SharedKeys.v20318, maskMove494), (EN.Certificate.SharedKeys.v21233,
       maskMove1231)]⟩,
     ⟨(blockIndex 33), (blockIndex 235), mark33, mark235, template206, [
       (EN.Certificate.SharedKeys.v20344, maskMove494), (EN.Certificate.SharedKeys.v21244,
       maskMove1232)]⟩,
     ⟨(blockIndex 33), (blockIndex 236), mark33, mark236, template206, [
       (EN.Certificate.SharedKeys.v20333, maskMove494), (EN.Certificate.SharedKeys.v21240,
       maskMove1232)]⟩,
     ⟨(blockIndex 33), (blockIndex 237), mark33, mark237, template206, [
       (EN.Certificate.SharedKeys.v20339, maskMove494), (EN.Certificate.SharedKeys.v21245,
       maskMove1231)]⟩,
     ⟨(blockIndex 33), (blockIndex 238), mark33, mark238, template206, [
       (EN.Certificate.SharedKeys.v20326, maskMove494), (EN.Certificate.SharedKeys.v21232,
       maskMove1232)]⟩,
     ⟨(blockIndex 33), (blockIndex 239), mark33, mark239, template206, [
       (EN.Certificate.SharedKeys.v20347, maskMove494), (EN.Certificate.SharedKeys.v21249,
       maskMove1232)]⟩,
     ⟨(blockIndex 33), (blockIndex 240), mark33, mark240, template206, [
       (EN.Certificate.SharedKeys.v20346, maskMove494), (EN.Certificate.SharedKeys.v21248,
       maskMove1232)]⟩,
     ⟨(blockIndex 33), (blockIndex 241), mark33, mark241, template206, [
       (EN.Certificate.SharedKeys.v20349, maskMove494), (EN.Certificate.SharedKeys.v21246,
       maskMove1232)]⟩,
     ⟨(blockIndex 33), (blockIndex 242), mark33, mark242, template206, [
       (EN.Certificate.SharedKeys.v20350, maskMove494), (EN.Certificate.SharedKeys.v21247,
       maskMove1232)]⟩,
     ⟨(blockIndex 33), (blockIndex 243), mark33, mark243, template207, [
       (EN.Certificate.SharedKeys.v20505, maskMove499), (EN.Certificate.SharedKeys.v21303,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 244), mark33, mark244, template207, [
       (EN.Certificate.SharedKeys.v20526, maskMove499), (EN.Certificate.SharedKeys.v21327,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 245), mark33, mark245, template207, [
       (EN.Certificate.SharedKeys.v20513, maskMove499), (EN.Certificate.SharedKeys.v21312,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 246), mark33, mark246, template207, [
       (EN.Certificate.SharedKeys.v20520, maskMove499), (EN.Certificate.SharedKeys.v21321,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 247), mark33, mark247, template207, [
       (EN.Certificate.SharedKeys.v20530, maskMove499), (EN.Certificate.SharedKeys.v21330,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 248), mark33, mark248, template207, [
       (EN.Certificate.SharedKeys.v20529, maskMove499), (EN.Certificate.SharedKeys.v21329,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 249), mark33, mark249, template207, [
       (EN.Certificate.SharedKeys.v20528, maskMove499), (EN.Certificate.SharedKeys.v21328,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 250), mark33, mark250, template207, [
       (EN.Certificate.SharedKeys.v20532, maskMove499), (EN.Certificate.SharedKeys.v21331,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 251), mark33, mark251, template207, [
       (EN.Certificate.SharedKeys.v20533, maskMove499), (EN.Certificate.SharedKeys.v21332,
       maskMove1237)]⟩,
     ⟨(blockIndex 33), (blockIndex 252), mark33, mark252, template208, [
       (EN.Certificate.SharedKeys.v20602, maskMove501), (EN.Certificate.SharedKeys.v21355,
       maskMove1244)]⟩,
     ⟨(blockIndex 33), (blockIndex 253), mark33, mark253, template208, [
       (EN.Certificate.SharedKeys.v20632, maskMove501), (EN.Certificate.SharedKeys.v21368,
       maskMove1245)]⟩,
     ⟨(blockIndex 33), (blockIndex 254), mark33, mark254, template208, [
       (EN.Certificate.SharedKeys.v20619, maskMove501), (EN.Certificate.SharedKeys.v21363,
       maskMove1245)]⟩,
     ⟨(blockIndex 33), (blockIndex 255), mark33, mark255, template208, [
       (EN.Certificate.SharedKeys.v20626, maskMove501), (EN.Certificate.SharedKeys.v21369,
       maskMove1244)]⟩,
     ⟨(blockIndex 33), (blockIndex 256), mark33, mark256, template208, [
       (EN.Certificate.SharedKeys.v20611, maskMove501), (EN.Certificate.SharedKeys.v21354,
       maskMove1245)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5280
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5312


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 257), mark33, mark257, template208, [
      (EN.Certificate.SharedKeys.v20636, maskMove501), (EN.Certificate.SharedKeys.v21374,
      maskMove1245)]⟩,
     ⟨(blockIndex 33), (blockIndex 258), mark33, mark258, template208, [
       (EN.Certificate.SharedKeys.v20635, maskMove501), (EN.Certificate.SharedKeys.v21373,
       maskMove1245)]⟩,
     ⟨(blockIndex 33), (blockIndex 259), mark33, mark259, template208, [
       (EN.Certificate.SharedKeys.v20634, maskMove501), (EN.Certificate.SharedKeys.v21370,
       maskMove1245)]⟩,
     ⟨(blockIndex 33), (blockIndex 260), mark33, mark260, template208, [
       (EN.Certificate.SharedKeys.v20638, maskMove501), (EN.Certificate.SharedKeys.v21371,
       maskMove1245)]⟩,
     ⟨(blockIndex 33), (blockIndex 261), mark33, mark261, template208, [
       (EN.Certificate.SharedKeys.v20639, maskMove501), (EN.Certificate.SharedKeys.v21372,
       maskMove1245)]⟩,
     ⟨(blockIndex 33), (blockIndex 262), mark33, mark262, template196, [
       (EN.Certificate.SharedKeys.v21188, maskMove529), (EN.Certificate.SharedKeys.v21417,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 263), mark33, mark263, template196, [
       (EN.Certificate.SharedKeys.v21195, maskMove529), (EN.Certificate.SharedKeys.v21422,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 264), mark33, mark264, template196, [
       (EN.Certificate.SharedKeys.v21196, maskMove529), (EN.Certificate.SharedKeys.v21423,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 265), mark33, mark265, template196, [
       (EN.Certificate.SharedKeys.v21197, maskMove529), (EN.Certificate.SharedKeys.v21424,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 266), mark33, mark266, template196, [
       (EN.Certificate.SharedKeys.v21199, maskMove529), (EN.Certificate.SharedKeys.v21428,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 267), mark33, mark267, template196, [
       (EN.Certificate.SharedKeys.v21200, maskMove529), (EN.Certificate.SharedKeys.v21429,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 268), mark33, mark268, template196, [
       (EN.Certificate.SharedKeys.v21202, maskMove529), (EN.Certificate.SharedKeys.v21425,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 269), mark33, mark269, template196, [
       (EN.Certificate.SharedKeys.v21203, maskMove529), (EN.Certificate.SharedKeys.v21426,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 270), mark33, mark270, template196, [
       (EN.Certificate.SharedKeys.v21204, maskMove529), (EN.Certificate.SharedKeys.v21427,
       maskMove1276)]⟩,
     ⟨(blockIndex 33), (blockIndex 271), mark33, mark271, template197, [
       (EN.Certificate.SharedKeys.v21231, maskMove533), (EN.Certificate.SharedKeys.v21451,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 272), mark33, mark272, template197, [
       (EN.Certificate.SharedKeys.v21238, maskMove533), (EN.Certificate.SharedKeys.v21456,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 273), mark33, mark273, template197, [
       (EN.Certificate.SharedKeys.v21239, maskMove533), (EN.Certificate.SharedKeys.v21457,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 274), mark33, mark274, template197, [
       (EN.Certificate.SharedKeys.v21240, maskMove533), (EN.Certificate.SharedKeys.v21458,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 275), mark33, mark275, template197, [
       (EN.Certificate.SharedKeys.v21231, maskMove535), (EN.Certificate.SharedKeys.v21445,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 276), mark33, mark276, template197, [
       (EN.Certificate.SharedKeys.v21241, maskMove533), (EN.Certificate.SharedKeys.v21462,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 277), mark33, mark277, template197, [
       (EN.Certificate.SharedKeys.v21242, maskMove533), (EN.Certificate.SharedKeys.v21463,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 278), mark33, mark278, template197, [
       (EN.Certificate.SharedKeys.v21241, maskMove535), (EN.Certificate.SharedKeys.v21459,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 279), mark33, mark279, template197, [
       (EN.Certificate.SharedKeys.v21242, maskMove535), (EN.Certificate.SharedKeys.v21460,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 280), mark33, mark280, template197, [
       (EN.Certificate.SharedKeys.v21243, maskMove535), (EN.Certificate.SharedKeys.v21461,
       maskMove1282)]⟩,
     ⟨(blockIndex 33), (blockIndex 281), mark33, mark281, template198, [
       (EN.Certificate.SharedKeys.v21301, maskMove543), (EN.Certificate.SharedKeys.v21478,
       maskMove1300)]⟩,
     ⟨(blockIndex 33), (blockIndex 282), mark33, mark282, template198, [
       (EN.Certificate.SharedKeys.v21309, maskMove543), (EN.Certificate.SharedKeys.v21484,
       maskMove1300)]⟩,
     ⟨(blockIndex 33), (blockIndex 283), mark33, mark283, template198, [
       (EN.Certificate.SharedKeys.v21310, maskMove543), (EN.Certificate.SharedKeys.v21485,
       maskMove1300)]⟩,
     ⟨(blockIndex 33), (blockIndex 284), mark33, mark284, template198, [
       (EN.Certificate.SharedKeys.v21311, maskMove543), (EN.Certificate.SharedKeys.v21486,
       maskMove1300)]⟩,
     ⟨(blockIndex 33), (blockIndex 285), mark33, mark285, template198, [
       (EN.Certificate.SharedKeys.v21314, maskMove543), (EN.Certificate.SharedKeys.v21490,
       maskMove1300)]⟩,
     ⟨(blockIndex 33), (blockIndex 286), mark33, mark286, template198, [
       (EN.Certificate.SharedKeys.v21315, maskMove543), (EN.Certificate.SharedKeys.v21491,
       maskMove1300)]⟩,
     ⟨(blockIndex 33), (blockIndex 287), mark33, mark287, template198, [
       (EN.Certificate.SharedKeys.v21313, maskMove543), (EN.Certificate.SharedKeys.v21481,
       maskMove1304)]⟩,
     ⟨(blockIndex 33), (blockIndex 288), mark33, mark288, template198, [
       (EN.Certificate.SharedKeys.v21317, maskMove543), (EN.Certificate.SharedKeys.v21487,
       maskMove1300)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5312
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5344


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 289), mark33, mark289, template198, [
      (EN.Certificate.SharedKeys.v21318, maskMove543), (EN.Certificate.SharedKeys.v21488,
      maskMove1300)]⟩,
     ⟨(blockIndex 33), (blockIndex 290), mark33, mark290, template198, [
       (EN.Certificate.SharedKeys.v21319, maskMove543), (EN.Certificate.SharedKeys.v21489,
       maskMove1300)]⟩,
     ⟨(blockIndex 33), (blockIndex 291), mark33, mark291, template199, [
       (EN.Certificate.SharedKeys.v21353, maskMove548), (EN.Certificate.SharedKeys.v21503,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 292), mark33, mark292, template199, [
       (EN.Certificate.SharedKeys.v21361, maskMove548), (EN.Certificate.SharedKeys.v21509,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 293), mark33, mark293, template199, [
       (EN.Certificate.SharedKeys.v21362, maskMove548), (EN.Certificate.SharedKeys.v21510,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 294), mark33, mark294, template199, [
       (EN.Certificate.SharedKeys.v21363, maskMove548), (EN.Certificate.SharedKeys.v21511,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 295), mark33, mark295, template199, [
       (EN.Certificate.SharedKeys.v21353, maskMove550), (EN.Certificate.SharedKeys.v21499,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 296), mark33, mark296, template199, [
       (EN.Certificate.SharedKeys.v21365, maskMove548), (EN.Certificate.SharedKeys.v21515,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 297), mark33, mark297, template199, [
       (EN.Certificate.SharedKeys.v21366, maskMove548), (EN.Certificate.SharedKeys.v21516,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 298), mark33, mark298, template199, [
       (EN.Certificate.SharedKeys.v21364, maskMove548), (EN.Certificate.SharedKeys.v21506,
       maskMove1316)]⟩,
     ⟨(blockIndex 33), (blockIndex 299), mark33, mark299, template199, [
       (EN.Certificate.SharedKeys.v21365, maskMove550), (EN.Certificate.SharedKeys.v21512,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 300), mark33, mark300, template199, [
       (EN.Certificate.SharedKeys.v21366, maskMove550), (EN.Certificate.SharedKeys.v21513,
       maskMove1312)]⟩,
     ⟨(blockIndex 33), (blockIndex 301), mark33, mark301, template199, [
       (EN.Certificate.SharedKeys.v21367, maskMove550), (EN.Certificate.SharedKeys.v21514,
       maskMove1312)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), mark35, mark35, template177, [
       (EN.Certificate.SharedKeys.v16126, maskMove104), (EN.Certificate.SharedKeys.v17440,
       maskMove863)]⟩,
     ⟨(blockIndex 35), (blockIndex 36), mark35, mark36, template177, [
       (EN.Certificate.SharedKeys.v16123, maskMove107), (EN.Certificate.SharedKeys.v17428,
       maskMove864)]⟩,
     ⟨(blockIndex 35), (blockIndex 37), mark35, mark37, template177, [
       (EN.Certificate.SharedKeys.v16127, maskMove104), (EN.Certificate.SharedKeys.v17442,
       maskMove863)]⟩,
     ⟨(blockIndex 35), (blockIndex 39), mark35, mark39, template177, [
       (EN.Certificate.SharedKeys.v16127, maskMove107), (EN.Certificate.SharedKeys.v17441,
       maskMove864)]⟩,
     ⟨(blockIndex 35), (blockIndex 40), mark35, mark40, template178, [
       (EN.Certificate.SharedKeys.v04385, maskMove15)]⟩,
     ⟨(blockIndex 35), (blockIndex 41), mark35, mark41, template179, [
       (EN.Certificate.SharedKeys.v17083, maskMove117), (EN.Certificate.SharedKeys.v19228,
       maskMove869)]⟩,
     ⟨(blockIndex 35), (blockIndex 42), mark35, mark42, template178, [
       (EN.Certificate.SharedKeys.v04409, maskMove10)]⟩,
     ⟨(blockIndex 35), (blockIndex 43), mark35, mark43, template179, [
       (EN.Certificate.SharedKeys.v17089, maskMove117), (EN.Certificate.SharedKeys.v19235,
       maskMove869)]⟩,
     ⟨(blockIndex 35), (blockIndex 44), mark35, mark44, template178, [
       (EN.Certificate.SharedKeys.v04408, maskMove14)]⟩,
     ⟨(blockIndex 35), (blockIndex 45), mark35, mark45, template179, [
       (EN.Certificate.SharedKeys.v17095, maskMove117), (EN.Certificate.SharedKeys.v19242,
       maskMove869)]⟩,
     ⟨(blockIndex 35), (blockIndex 46), mark35, mark46, template178, [
       (EN.Certificate.SharedKeys.v04427, maskMove15)]⟩,
     ⟨(blockIndex 35), (blockIndex 47), mark35, mark47, template179, [
       (EN.Certificate.SharedKeys.v17100, maskMove117), (EN.Certificate.SharedKeys.v19246,
       maskMove869)]⟩,
     ⟨(blockIndex 35), (blockIndex 48), mark35, mark48, template178, [
       (EN.Certificate.SharedKeys.v04433, maskMove10)]⟩,
     ⟨(blockIndex 35), (blockIndex 49), mark35, mark49, template179, [
       (EN.Certificate.SharedKeys.v17101, maskMove117), (EN.Certificate.SharedKeys.v19247,
       maskMove869)]⟩,
     ⟨(blockIndex 35), (blockIndex 50), mark35, mark50, template178, [
       (EN.Certificate.SharedKeys.v04432, maskMove14)]⟩,
     ⟨(blockIndex 35), (blockIndex 51), mark35, mark51, template179, [
       (EN.Certificate.SharedKeys.v17102, maskMove117), (EN.Certificate.SharedKeys.v19248,
       maskMove869)]⟩,
     ⟨(blockIndex 35), (blockIndex 52), mark35, mark52, template179, [
       (EN.Certificate.SharedKeys.v17103, maskMove117), (EN.Certificate.SharedKeys.v19249,
       maskMove869)]⟩,
     ⟨(blockIndex 35), (blockIndex 53), mark35, mark53, template180, [
       (EN.Certificate.SharedKeys.v17201, maskMove120), (EN.Certificate.SharedKeys.v19297,
       maskMove872)]⟩,
     ⟨(blockIndex 35), (blockIndex 54), mark35, mark54, template180, [
       (EN.Certificate.SharedKeys.v17208, maskMove120), (EN.Certificate.SharedKeys.v19311,
       maskMove872)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5344
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5376


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 55), mark35, mark55, template180, [
      (EN.Certificate.SharedKeys.v17220, maskMove120), (EN.Certificate.SharedKeys.v19318,
      maskMove872)]⟩,
     ⟨(blockIndex 35), (blockIndex 56), mark35, mark56, template180, [
       (EN.Certificate.SharedKeys.v17225, maskMove120), (EN.Certificate.SharedKeys.v19322,
       maskMove872)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), mark35, mark57, template180, [
       (EN.Certificate.SharedKeys.v17214, maskMove120), (EN.Certificate.SharedKeys.v19304,
       maskMove872)]⟩,
     ⟨(blockIndex 35), (blockIndex 58), mark35, mark58, template180, [
       (EN.Certificate.SharedKeys.v17226, maskMove120), (EN.Certificate.SharedKeys.v19323,
       maskMove872)]⟩,
     ⟨(blockIndex 35), (blockIndex 59), mark35, mark59, template180, [
       (EN.Certificate.SharedKeys.v17227, maskMove120), (EN.Certificate.SharedKeys.v19324,
       maskMove872)]⟩,
     ⟨(blockIndex 35), (blockIndex 60), mark35, mark60, template180, [
       (EN.Certificate.SharedKeys.v17228, maskMove120), (EN.Certificate.SharedKeys.v19325,
       maskMove872)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), mark35, mark61, template181, [
       (EN.Certificate.SharedKeys.v17355, maskMove129), (EN.Certificate.SharedKeys.v19763,
       maskMove878)]⟩,
     ⟨(blockIndex 35), (blockIndex 62), mark35, mark62, template181, [
       (EN.Certificate.SharedKeys.v17362, maskMove129), (EN.Certificate.SharedKeys.v19771,
       maskMove878)]⟩,
     ⟨(blockIndex 35), (blockIndex 63), mark35, mark63, template181, [
       (EN.Certificate.SharedKeys.v17369, maskMove129), (EN.Certificate.SharedKeys.v19779,
       maskMove878)]⟩,
     ⟨(blockIndex 35), (blockIndex 64), mark35, mark64, template181, [
       (EN.Certificate.SharedKeys.v17375, maskMove129), (EN.Certificate.SharedKeys.v19784,
       maskMove878)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), mark35, mark65, template181, [
       (EN.Certificate.SharedKeys.v17376, maskMove129), (EN.Certificate.SharedKeys.v19786,
       maskMove878)]⟩,
     ⟨(blockIndex 35), (blockIndex 66), mark35, mark66, template181, [
       (EN.Certificate.SharedKeys.v17378, maskMove129), (EN.Certificate.SharedKeys.v19787,
       maskMove878)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), mark35, mark67, template181, [
       (EN.Certificate.SharedKeys.v17377, maskMove129), (EN.Certificate.SharedKeys.v19785,
       maskMove878)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), mark35, mark68, template181, [
       (EN.Certificate.SharedKeys.v17379, maskMove129), (EN.Certificate.SharedKeys.v19788,
       maskMove878)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), mark35, mark69, template182, [
       (EN.Certificate.SharedKeys.v17421, maskMove135), (EN.Certificate.SharedKeys.v19848,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), mark35, mark70, template182, [
       (EN.Certificate.SharedKeys.v17428, maskMove135), (EN.Certificate.SharedKeys.v19864,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 71), mark35, mark71, template182, [
       (EN.Certificate.SharedKeys.v17435, maskMove135), (EN.Certificate.SharedKeys.v19872,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), mark35, mark72, template182, [
       (EN.Certificate.SharedKeys.v17440, maskMove135), (EN.Certificate.SharedKeys.v19877,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), mark35, mark73, template182, [
       (EN.Certificate.SharedKeys.v17428, maskMove137), (EN.Certificate.SharedKeys.v19856,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), mark35, mark74, template182, [
       (EN.Certificate.SharedKeys.v17441, maskMove135), (EN.Certificate.SharedKeys.v19879,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 75), mark35, mark75, template182, [
       (EN.Certificate.SharedKeys.v17442, maskMove135), (EN.Certificate.SharedKeys.v19880,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), mark35, mark76, template182, [
       (EN.Certificate.SharedKeys.v17441, maskMove137), (EN.Certificate.SharedKeys.v19878,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), mark35, mark77, template182, [
       (EN.Certificate.SharedKeys.v17443, maskMove135), (EN.Certificate.SharedKeys.v19881,
       maskMove881)]⟩,
     ⟨(blockIndex 35), (blockIndex 116), mark35, mark116, template183, [
       (EN.Certificate.SharedKeys.v19228, maskMove211), (EN.Certificate.SharedKeys.v20895,
       maskMove947)]⟩,
     ⟨(blockIndex 35), (blockIndex 117), mark35, mark117, template183, [
       (EN.Certificate.SharedKeys.v19235, maskMove211), (EN.Certificate.SharedKeys.v20900,
       maskMove947)]⟩,
     ⟨(blockIndex 35), (blockIndex 119), mark35, mark119, template183, [
       (EN.Certificate.SharedKeys.v19246, maskMove211), (EN.Certificate.SharedKeys.v20905,
       maskMove947)]⟩,
     ⟨(blockIndex 35), (blockIndex 120), mark35, mark120, template183, [
       (EN.Certificate.SharedKeys.v19247, maskMove211), (EN.Certificate.SharedKeys.v20906,
       maskMove947)]⟩,
     ⟨(blockIndex 35), (blockIndex 122), mark35, mark122, template183, [
       (EN.Certificate.SharedKeys.v19249, maskMove211), (EN.Certificate.SharedKeys.v20907,
       maskMove947)]⟩,
     ⟨(blockIndex 35), (blockIndex 124), mark35, mark124, template184, [
       (EN.Certificate.SharedKeys.v19297, maskMove215), (EN.Certificate.SharedKeys.v20917,
       maskMove954)]⟩,
     ⟨(blockIndex 35), (blockIndex 125), mark35, mark125, template184, [
       (EN.Certificate.SharedKeys.v19311, maskMove215), (EN.Certificate.SharedKeys.v20922,
       maskMove954)]⟩,
     ⟨(blockIndex 35), (blockIndex 127), mark35, mark127, template184, [
       (EN.Certificate.SharedKeys.v19322, maskMove215), (EN.Certificate.SharedKeys.v20925,
       maskMove954)]⟩,
     ⟨(blockIndex 35), (blockIndex 128), mark35, mark128, template184, [
       (EN.Certificate.SharedKeys.v19304, maskMove215), (EN.Certificate.SharedKeys.v20917,
       maskMove958)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5376
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5408


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 129), mark35, mark129, template184, [
      (EN.Certificate.SharedKeys.v19323, maskMove215), (EN.Certificate.SharedKeys.v20926,
      maskMove954)]⟩,
     ⟨(blockIndex 35), (blockIndex 131), mark35, mark131, template184, [
       (EN.Certificate.SharedKeys.v19325, maskMove215), (EN.Certificate.SharedKeys.v20926,
       maskMove958)]⟩,
     ⟨(blockIndex 35), (blockIndex 133), mark35, mark133, template185, [
       (EN.Certificate.SharedKeys.v19763, maskMove227), (EN.Certificate.SharedKeys.v21043,
       maskMove966)]⟩,
     ⟨(blockIndex 35), (blockIndex 134), mark35, mark134, template185, [
       (EN.Certificate.SharedKeys.v19771, maskMove227), (EN.Certificate.SharedKeys.v21049,
       maskMove966)]⟩,
     ⟨(blockIndex 35), (blockIndex 136), mark35, mark136, template185, [
       (EN.Certificate.SharedKeys.v19784, maskMove227), (EN.Certificate.SharedKeys.v21055,
       maskMove966)]⟩,
     ⟨(blockIndex 35), (blockIndex 137), mark35, mark137, template185, [
       (EN.Certificate.SharedKeys.v19786, maskMove227), (EN.Certificate.SharedKeys.v21057,
       maskMove966)]⟩,
     ⟨(blockIndex 35), (blockIndex 139), mark35, mark139, template185, [
       (EN.Certificate.SharedKeys.v19785, maskMove227), (EN.Certificate.SharedKeys.v21056,
       maskMove966)]⟩,
     ⟨(blockIndex 35), (blockIndex 140), mark35, mark140, template185, [
       (EN.Certificate.SharedKeys.v19788, maskMove227), (EN.Certificate.SharedKeys.v21058,
       maskMove966)]⟩,
     ⟨(blockIndex 35), (blockIndex 142), mark35, mark142, template186, [
       (EN.Certificate.SharedKeys.v19848, maskMove232), (EN.Certificate.SharedKeys.v21071,
       maskMove973)]⟩,
     ⟨(blockIndex 35), (blockIndex 143), mark35, mark143, template186, [
       (EN.Certificate.SharedKeys.v19864, maskMove232), (EN.Certificate.SharedKeys.v21077,
       maskMove973)]⟩,
     ⟨(blockIndex 35), (blockIndex 145), mark35, mark145, template186, [
       (EN.Certificate.SharedKeys.v19877, maskMove232), (EN.Certificate.SharedKeys.v21081,
       maskMove973)]⟩,
     ⟨(blockIndex 35), (blockIndex 146), mark35, mark146, template186, [
       (EN.Certificate.SharedKeys.v19856, maskMove232), (EN.Certificate.SharedKeys.v21071,
       maskMove977)]⟩,
     ⟨(blockIndex 35), (blockIndex 147), mark35, mark147, template186, [
       (EN.Certificate.SharedKeys.v19879, maskMove232), (EN.Certificate.SharedKeys.v21083,
       maskMove973)]⟩,
     ⟨(blockIndex 35), (blockIndex 149), mark35, mark149, template186, [
       (EN.Certificate.SharedKeys.v19878, maskMove232), (EN.Certificate.SharedKeys.v21082,
       maskMove973)]⟩,
     ⟨(blockIndex 35), (blockIndex 150), mark35, mark150, template186, [
       (EN.Certificate.SharedKeys.v19881, maskMove232), (EN.Certificate.SharedKeys.v21083,
       maskMove977)]⟩,
     ⟨(blockIndex 35), (blockIndex 152), mark35, mark152, template187, [
       (EN.Certificate.SharedKeys.v04384, maskMove10)]⟩,
     ⟨(blockIndex 35), (blockIndex 153), mark35, mark153, template188, [
       (EN.Certificate.SharedKeys.v17466, maskMove298), (EN.Certificate.SharedKeys.v20238,
       maskMove1057)]⟩,
     ⟨(blockIndex 35), (blockIndex 154), mark35, mark154, template187, [
       (EN.Certificate.SharedKeys.v04407, maskMove10)]⟩,
     ⟨(blockIndex 35), (blockIndex 155), mark35, mark155, template188, [
       (EN.Certificate.SharedKeys.v17471, maskMove298), (EN.Certificate.SharedKeys.v20252,
       maskMove1057)]⟩,
     ⟨(blockIndex 35), (blockIndex 158), mark35, mark158, template187, [
       (EN.Certificate.SharedKeys.v04426, maskMove10)]⟩,
     ⟨(blockIndex 35), (blockIndex 159), mark35, mark159, template188, [
       (EN.Certificate.SharedKeys.v17470, maskMove298), (EN.Certificate.SharedKeys.v20251,
       maskMove1057)]⟩,
     ⟨(blockIndex 35), (blockIndex 160), mark35, mark160, template187, [
       (EN.Certificate.SharedKeys.v04431, maskMove10)]⟩,
     ⟨(blockIndex 35), (blockIndex 161), mark35, mark161, template188, [
       (EN.Certificate.SharedKeys.v17472, maskMove298), (EN.Certificate.SharedKeys.v20254,
       maskMove1057)]⟩,
     ⟨(blockIndex 35), (blockIndex 164), mark35, mark164, template188, [
       (EN.Certificate.SharedKeys.v17473, maskMove298), (EN.Certificate.SharedKeys.v20256,
       maskMove1057)]⟩,
     ⟨(blockIndex 35), (blockIndex 165), mark35, mark165, template189, [
       (EN.Certificate.SharedKeys.v17498, maskMove305), (EN.Certificate.SharedKeys.v20317,
       maskMove1061)]⟩,
     ⟨(blockIndex 35), (blockIndex 166), mark35, mark166, template189, [
       (EN.Certificate.SharedKeys.v17504, maskMove305), (EN.Certificate.SharedKeys.v20339,
       maskMove1061)]⟩,
     ⟨(blockIndex 35), (blockIndex 168), mark35, mark168, template189, [
       (EN.Certificate.SharedKeys.v17502, maskMove305), (EN.Certificate.SharedKeys.v20338,
       maskMove1061)]⟩,
     ⟨(blockIndex 35), (blockIndex 169), mark35, mark169, template189, [
       (EN.Certificate.SharedKeys.v17503, maskMove305), (EN.Certificate.SharedKeys.v20325,
       maskMove1061)]⟩,
     ⟨(blockIndex 35), (blockIndex 170), mark35, mark170, template189, [
       (EN.Certificate.SharedKeys.v17505, maskMove305), (EN.Certificate.SharedKeys.v20341,
       maskMove1061)]⟩,
     ⟨(blockIndex 35), (blockIndex 172), mark35, mark172, template189, [
       (EN.Certificate.SharedKeys.v17506, maskMove305), (EN.Certificate.SharedKeys.v20343,
       maskMove1061)]⟩,
     ⟨(blockIndex 35), (blockIndex 173), mark35, mark173, template190, [
       (EN.Certificate.SharedKeys.v17554, maskMove317), (EN.Certificate.SharedKeys.v20504,
       maskMove1073)]⟩,
     ⟨(blockIndex 35), (blockIndex 174), mark35, mark174, template190, [
       (EN.Certificate.SharedKeys.v17558, maskMove317), (EN.Certificate.SharedKeys.v20520,
       maskMove1073)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5408
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5440


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 176), mark35, mark176, template190, [
      (EN.Certificate.SharedKeys.v17557, maskMove317), (EN.Certificate.SharedKeys.v20519,
      maskMove1073)]⟩,
     ⟨(blockIndex 35), (blockIndex 177), mark35, mark177, template190, [
       (EN.Certificate.SharedKeys.v17560, maskMove317), (EN.Certificate.SharedKeys.v20523,
       maskMove1073)]⟩,
     ⟨(blockIndex 35), (blockIndex 179), mark35, mark179, template190, [
       (EN.Certificate.SharedKeys.v17559, maskMove317), (EN.Certificate.SharedKeys.v20521,
       maskMove1073)]⟩,
     ⟨(blockIndex 35), (blockIndex 180), mark35, mark180, template190, [
       (EN.Certificate.SharedKeys.v17561, maskMove317), (EN.Certificate.SharedKeys.v20525,
       maskMove1073)]⟩,
     ⟨(blockIndex 35), (blockIndex 181), mark35, mark181, template191, [
       (EN.Certificate.SharedKeys.v17594, maskMove326), (EN.Certificate.SharedKeys.v20601,
       maskMove1078)]⟩,
     ⟨(blockIndex 35), (blockIndex 182), mark35, mark182, template191, [
       (EN.Certificate.SharedKeys.v17606, maskMove326), (EN.Certificate.SharedKeys.v20626,
       maskMove1078)]⟩,
     ⟨(blockIndex 35), (blockIndex 184), mark35, mark184, template191, [
       (EN.Certificate.SharedKeys.v17605, maskMove326), (EN.Certificate.SharedKeys.v20625,
       maskMove1078)]⟩,
     ⟨(blockIndex 35), (blockIndex 185), mark35, mark185, template191, [
       (EN.Certificate.SharedKeys.v17600, maskMove326), (EN.Certificate.SharedKeys.v20610,
       maskMove1078)]⟩,
     ⟨(blockIndex 35), (blockIndex 186), mark35, mark186, template191, [
       (EN.Certificate.SharedKeys.v17608, maskMove326), (EN.Certificate.SharedKeys.v20629,
       maskMove1078)]⟩,
     ⟨(blockIndex 35), (blockIndex 188), mark35, mark188, template191, [
       (EN.Certificate.SharedKeys.v17607, maskMove326), (EN.Certificate.SharedKeys.v20627,
       maskMove1078)]⟩,
     ⟨(blockIndex 35), (blockIndex 189), mark35, mark189, template191, [
       (EN.Certificate.SharedKeys.v17609, maskMove326), (EN.Certificate.SharedKeys.v20631,
       maskMove1078)]⟩,
     ⟨(blockIndex 35), (blockIndex 190), mark35, mark190, template192, [
       (EN.Certificate.SharedKeys.v20238, maskMove367), (EN.Certificate.SharedKeys.v21189,
       maskMove1104)]⟩,
     ⟨(blockIndex 35), (blockIndex 191), mark35, mark191, template192, [
       (EN.Certificate.SharedKeys.v20245, maskMove367), (EN.Certificate.SharedKeys.v21197,
       maskMove1104)]⟩,
     ⟨(blockIndex 35), (blockIndex 192), mark35, mark192, template192, [
       (EN.Certificate.SharedKeys.v20252, maskMove367), (EN.Certificate.SharedKeys.v21206,
       maskMove1104)]⟩,
     ⟨(blockIndex 35), (blockIndex 193), mark35, mark193, template192, [
       (EN.Certificate.SharedKeys.v20251, maskMove367), (EN.Certificate.SharedKeys.v21205,
       maskMove1104)]⟩,
     ⟨(blockIndex 35), (blockIndex 194), mark35, mark194, template192, [
       (EN.Certificate.SharedKeys.v20253, maskMove367), (EN.Certificate.SharedKeys.v21207,
       maskMove1104)]⟩,
     ⟨(blockIndex 35), (blockIndex 195), mark35, mark195, template192, [
       (EN.Certificate.SharedKeys.v20254, maskMove367), (EN.Certificate.SharedKeys.v21208,
       maskMove1104)]⟩,
     ⟨(blockIndex 35), (blockIndex 196), mark35, mark196, template192, [
       (EN.Certificate.SharedKeys.v20255, maskMove367), (EN.Certificate.SharedKeys.v21209,
       maskMove1104)]⟩,
     ⟨(blockIndex 35), (blockIndex 197), mark35, mark197, template192, [
       (EN.Certificate.SharedKeys.v20256, maskMove367), (EN.Certificate.SharedKeys.v21210,
       maskMove1104)]⟩,
     ⟨(blockIndex 35), (blockIndex 198), mark35, mark198, template193, [
       (EN.Certificate.SharedKeys.v20317, maskMove370), (EN.Certificate.SharedKeys.v21232,
       maskMove1108)]⟩,
     ⟨(blockIndex 35), (blockIndex 199), mark35, mark199, template193, [
       (EN.Certificate.SharedKeys.v20332, maskMove370), (EN.Certificate.SharedKeys.v21240,
       maskMove1108)]⟩,
     ⟨(blockIndex 35), (blockIndex 200), mark35, mark200, template193, [
       (EN.Certificate.SharedKeys.v20339, maskMove370), (EN.Certificate.SharedKeys.v21245,
       maskMove1108)]⟩,
     ⟨(blockIndex 35), (blockIndex 201), mark35, mark201, template193, [
       (EN.Certificate.SharedKeys.v20338, maskMove370), (EN.Certificate.SharedKeys.v21244,
       maskMove1108)]⟩,
     ⟨(blockIndex 35), (blockIndex 202), mark35, mark202, template193, [
       (EN.Certificate.SharedKeys.v20325, maskMove370), (EN.Certificate.SharedKeys.v21233,
       maskMove1110)]⟩,
     ⟨(blockIndex 35), (blockIndex 203), mark35, mark203, template193, [
       (EN.Certificate.SharedKeys.v20340, maskMove370), (EN.Certificate.SharedKeys.v21246,
       maskMove1108)]⟩,
     ⟨(blockIndex 35), (blockIndex 204), mark35, mark204, template193, [
       (EN.Certificate.SharedKeys.v20341, maskMove370), (EN.Certificate.SharedKeys.v21247,
       maskMove1108)]⟩,
     ⟨(blockIndex 35), (blockIndex 205), mark35, mark205, template193, [
       (EN.Certificate.SharedKeys.v20342, maskMove370), (EN.Certificate.SharedKeys.v21248,
       maskMove1108)]⟩,
     ⟨(blockIndex 35), (blockIndex 206), mark35, mark206, template193, [
       (EN.Certificate.SharedKeys.v20343, maskMove370), (EN.Certificate.SharedKeys.v21249,
       maskMove1108)]⟩,
     ⟨(blockIndex 35), (blockIndex 207), mark35, mark207, template194, [
       (EN.Certificate.SharedKeys.v20504, maskMove376), (EN.Certificate.SharedKeys.v21302,
       maskMove1118)]⟩,
     ⟨(blockIndex 35), (blockIndex 208), mark35, mark208, template194, [
       (EN.Certificate.SharedKeys.v20512, maskMove376), (EN.Certificate.SharedKeys.v21311,
       maskMove1118)]⟩,
     ⟨(blockIndex 35), (blockIndex 209), mark35, mark209, template194, [
       (EN.Certificate.SharedKeys.v20520, maskMove376), (EN.Certificate.SharedKeys.v21321,
       maskMove1118)]⟩,
     ⟨(blockIndex 35), (blockIndex 210), mark35, mark210, template194, [
       (EN.Certificate.SharedKeys.v20519, maskMove376), (EN.Certificate.SharedKeys.v21320,
       maskMove1118)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5440
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5472


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 211), mark35, mark211, template194, [
      (EN.Certificate.SharedKeys.v20522, maskMove376), (EN.Certificate.SharedKeys.v21323,
      maskMove1118)]⟩,
     ⟨(blockIndex 35), (blockIndex 212), mark35, mark212, template194, [
       (EN.Certificate.SharedKeys.v20523, maskMove376), (EN.Certificate.SharedKeys.v21324,
       maskMove1118)]⟩,
     ⟨(blockIndex 35), (blockIndex 213), mark35, mark213, template194, [
       (EN.Certificate.SharedKeys.v20521, maskMove376), (EN.Certificate.SharedKeys.v21322,
       maskMove1118)]⟩,
     ⟨(blockIndex 35), (blockIndex 214), mark35, mark214, template194, [
       (EN.Certificate.SharedKeys.v20524, maskMove376), (EN.Certificate.SharedKeys.v21325,
       maskMove1118)]⟩,
     ⟨(blockIndex 35), (blockIndex 215), mark35, mark215, template194, [
       (EN.Certificate.SharedKeys.v20525, maskMove376), (EN.Certificate.SharedKeys.v21326,
       maskMove1118)]⟩,
     ⟨(blockIndex 35), (blockIndex 216), mark35, mark216, template195, [
       (EN.Certificate.SharedKeys.v20601, maskMove379), (EN.Certificate.SharedKeys.v21354,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 217), mark35, mark217, template195, [
       (EN.Certificate.SharedKeys.v20618, maskMove379), (EN.Certificate.SharedKeys.v21363,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 218), mark35, mark218, template195, [
       (EN.Certificate.SharedKeys.v20626, maskMove379), (EN.Certificate.SharedKeys.v21369,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 219), mark35, mark219, template195, [
       (EN.Certificate.SharedKeys.v20625, maskMove379), (EN.Certificate.SharedKeys.v21368,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 220), mark35, mark220, template195, [
       (EN.Certificate.SharedKeys.v20610, maskMove379), (EN.Certificate.SharedKeys.v21355,
       maskMove1128)]⟩,
     ⟨(blockIndex 35), (blockIndex 221), mark35, mark221, template195, [
       (EN.Certificate.SharedKeys.v20628, maskMove379), (EN.Certificate.SharedKeys.v21371,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 222), mark35, mark222, template195, [
       (EN.Certificate.SharedKeys.v20629, maskMove379), (EN.Certificate.SharedKeys.v21372,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 223), mark35, mark223, template195, [
       (EN.Certificate.SharedKeys.v20627, maskMove379), (EN.Certificate.SharedKeys.v21370,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 224), mark35, mark224, template195, [
       (EN.Certificate.SharedKeys.v20630, maskMove379), (EN.Certificate.SharedKeys.v21373,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 225), mark35, mark225, template195, [
       (EN.Certificate.SharedKeys.v20631, maskMove379), (EN.Certificate.SharedKeys.v21374,
       maskMove1126)]⟩,
     ⟨(blockIndex 35), (blockIndex 262), mark35, mark262, template196, [
       (EN.Certificate.SharedKeys.v21189, maskMove529), (EN.Certificate.SharedKeys.v21418,
       maskMove1276)]⟩,
     ⟨(blockIndex 35), (blockIndex 263), mark35, mark263, template196, [
       (EN.Certificate.SharedKeys.v21197, maskMove529), (EN.Certificate.SharedKeys.v21424,
       maskMove1276)]⟩,
     ⟨(blockIndex 35), (blockIndex 265), mark35, mark265, template196, [
       (EN.Certificate.SharedKeys.v21205, maskMove529), (EN.Certificate.SharedKeys.v21430,
       maskMove1276)]⟩,
     ⟨(blockIndex 35), (blockIndex 266), mark35, mark266, template196, [
       (EN.Certificate.SharedKeys.v21207, maskMove529), (EN.Certificate.SharedKeys.v21433,
       maskMove1276)]⟩,
     ⟨(blockIndex 35), (blockIndex 268), mark35, mark268, template196, [
       (EN.Certificate.SharedKeys.v21209, maskMove529), (EN.Certificate.SharedKeys.v21431,
       maskMove1276)]⟩,
     ⟨(blockIndex 35), (blockIndex 270), mark35, mark270, template196, [
       (EN.Certificate.SharedKeys.v21210, maskMove529), (EN.Certificate.SharedKeys.v21432,
       maskMove1276)]⟩,
     ⟨(blockIndex 35), (blockIndex 271), mark35, mark271, template197, [
       (EN.Certificate.SharedKeys.v21232, maskMove533), (EN.Certificate.SharedKeys.v21452,
       maskMove1282)]⟩,
     ⟨(blockIndex 35), (blockIndex 272), mark35, mark272, template197, [
       (EN.Certificate.SharedKeys.v21240, maskMove533), (EN.Certificate.SharedKeys.v21458,
       maskMove1282)]⟩,
     ⟨(blockIndex 35), (blockIndex 274), mark35, mark274, template197, [
       (EN.Certificate.SharedKeys.v21244, maskMove533), (EN.Certificate.SharedKeys.v21464,
       maskMove1282)]⟩,
     ⟨(blockIndex 35), (blockIndex 275), mark35, mark275, template197, [
       (EN.Certificate.SharedKeys.v21233, maskMove535), (EN.Certificate.SharedKeys.v21446,
       maskMove1282)]⟩,
     ⟨(blockIndex 35), (blockIndex 276), mark35, mark276, template197, [
       (EN.Certificate.SharedKeys.v21246, maskMove533), (EN.Certificate.SharedKeys.v21467,
       maskMove1282)]⟩,
     ⟨(blockIndex 35), (blockIndex 278), mark35, mark278, template197, [
       (EN.Certificate.SharedKeys.v21248, maskMove533), (EN.Certificate.SharedKeys.v21465,
       maskMove1282)]⟩,
     ⟨(blockIndex 35), (blockIndex 280), mark35, mark280, template197, [
       (EN.Certificate.SharedKeys.v21249, maskMove533), (EN.Certificate.SharedKeys.v21466,
       maskMove1282)]⟩,
     ⟨(blockIndex 35), (blockIndex 281), mark35, mark281, template198, [
       (EN.Certificate.SharedKeys.v21302, maskMove543), (EN.Certificate.SharedKeys.v21479,
       maskMove1300)]⟩,
     ⟨(blockIndex 35), (blockIndex 282), mark35, mark282, template198, [
       (EN.Certificate.SharedKeys.v21311, maskMove543), (EN.Certificate.SharedKeys.v21486,
       maskMove1300)]⟩,
     ⟨(blockIndex 35), (blockIndex 284), mark35, mark284, template198, [
       (EN.Certificate.SharedKeys.v21320, maskMove543), (EN.Certificate.SharedKeys.v21492,
       maskMove1300)]⟩,
     ⟨(blockIndex 35), (blockIndex 285), mark35, mark285, template198, [
       (EN.Certificate.SharedKeys.v21323, maskMove543), (EN.Certificate.SharedKeys.v21494,
       maskMove1300)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5472
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5504


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 287), mark35, mark287, template198, [
      (EN.Certificate.SharedKeys.v21322, maskMove543), (EN.Certificate.SharedKeys.v21482,
      maskMove1304)]⟩,
     ⟨(blockIndex 35), (blockIndex 288), mark35, mark288, template198, [
       (EN.Certificate.SharedKeys.v21325, maskMove543), (EN.Certificate.SharedKeys.v21489,
       maskMove1304)]⟩,
     ⟨(blockIndex 35), (blockIndex 290), mark35, mark290, template198, [
       (EN.Certificate.SharedKeys.v21326, maskMove543), (EN.Certificate.SharedKeys.v21493,
       maskMove1300)]⟩,
     ⟨(blockIndex 35), (blockIndex 291), mark35, mark291, template199, [
       (EN.Certificate.SharedKeys.v21354, maskMove548), (EN.Certificate.SharedKeys.v21504,
       maskMove1312)]⟩,
     ⟨(blockIndex 35), (blockIndex 292), mark35, mark292, template199, [
       (EN.Certificate.SharedKeys.v21363, maskMove548), (EN.Certificate.SharedKeys.v21511,
       maskMove1312)]⟩,
     ⟨(blockIndex 35), (blockIndex 294), mark35, mark294, template199, [
       (EN.Certificate.SharedKeys.v21368, maskMove548), (EN.Certificate.SharedKeys.v21517,
       maskMove1312)]⟩,
     ⟨(blockIndex 35), (blockIndex 295), mark35, mark295, template199, [
       (EN.Certificate.SharedKeys.v21355, maskMove550), (EN.Certificate.SharedKeys.v21500,
       maskMove1312)]⟩,
     ⟨(blockIndex 35), (blockIndex 296), mark35, mark296, template199, [
       (EN.Certificate.SharedKeys.v21371, maskMove548), (EN.Certificate.SharedKeys.v21519,
       maskMove1312)]⟩,
     ⟨(blockIndex 35), (blockIndex 298), mark35, mark298, template199, [
       (EN.Certificate.SharedKeys.v21370, maskMove548), (EN.Certificate.SharedKeys.v21507,
       maskMove1316)]⟩,
     ⟨(blockIndex 35), (blockIndex 299), mark35, mark299, template199, [
       (EN.Certificate.SharedKeys.v21373, maskMove548), (EN.Certificate.SharedKeys.v21514,
       maskMove1316)]⟩,
     ⟨(blockIndex 35), (blockIndex 301), mark35, mark301, template199, [
       (EN.Certificate.SharedKeys.v21374, maskMove548), (EN.Certificate.SharedKeys.v21518,
       maskMove1312)]⟩,
     ⟨(blockIndex 36), (blockIndex 36), mark36, mark36, template177, [
       (EN.Certificate.SharedKeys.v16122, maskMove108), (EN.Certificate.SharedKeys.v17426,
       maskMove863)]⟩,
     ⟨(blockIndex 36), (blockIndex 37), mark36, mark37, template177, [
       (EN.Certificate.SharedKeys.v16125, maskMove106), (EN.Certificate.SharedKeys.v17431,
       maskMove863)]⟩,
     ⟨(blockIndex 36), (blockIndex 39), mark36, mark39, template177, [
       (EN.Certificate.SharedKeys.v16125, maskMove108), (EN.Certificate.SharedKeys.v17430,
       maskMove863)]⟩,
     ⟨(blockIndex 36), (blockIndex 40), mark36, mark40, template178, [
       (EN.Certificate.SharedKeys.v04379, maskMove15)]⟩,
     ⟨(blockIndex 36), (blockIndex 41), mark36, mark41, template179, [
       (EN.Certificate.SharedKeys.v17082, maskMove118), (EN.Certificate.SharedKeys.v19226,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 42), mark36, mark42, template178, [
       (EN.Certificate.SharedKeys.v04403, maskMove13)]⟩,
     ⟨(blockIndex 36), (blockIndex 43), mark36, mark43, template179, [
       (EN.Certificate.SharedKeys.v17088, maskMove118), (EN.Certificate.SharedKeys.v19233,
       maskMove869)]⟩,
     ⟨(blockIndex 36), (blockIndex 44), mark36, mark44, template178, [
       (EN.Certificate.SharedKeys.v04402, maskMove15)]⟩,
     ⟨(blockIndex 36), (blockIndex 45), mark36, mark45, template179, [
       (EN.Certificate.SharedKeys.v17094, maskMove117), (EN.Certificate.SharedKeys.v19234,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 46), mark36, mark46, template178, [
       (EN.Certificate.SharedKeys.v04408, maskMove15)]⟩,
     ⟨(blockIndex 36), (blockIndex 47), mark36, mark47, template179, [
       (EN.Certificate.SharedKeys.v17095, maskMove118), (EN.Certificate.SharedKeys.v19235,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 48), mark36, mark48, template178, [
       (EN.Certificate.SharedKeys.v04421, maskMove13)]⟩,
     ⟨(blockIndex 36), (blockIndex 49), mark36, mark49, template179, [
       (EN.Certificate.SharedKeys.v17096, maskMove118), (EN.Certificate.SharedKeys.v19237,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 50), mark36, mark50, template178, [
       (EN.Certificate.SharedKeys.v04420, maskMove15)]⟩,
     ⟨(blockIndex 36), (blockIndex 51), mark36, mark51, template179, [
       (EN.Certificate.SharedKeys.v17098, maskMove118), (EN.Certificate.SharedKeys.v19238,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 52), mark36, mark52, template179, [
       (EN.Certificate.SharedKeys.v17099, maskMove118), (EN.Certificate.SharedKeys.v19240,
       maskMove870)]⟩,
     ⟨(blockIndex 36), (blockIndex 53), mark36, mark53, template180, [
       (EN.Certificate.SharedKeys.v17200, maskMove121), (EN.Certificate.SharedKeys.v19295,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 54), mark36, mark54, template180, [
       (EN.Certificate.SharedKeys.v17207, maskMove121), (EN.Certificate.SharedKeys.v19309,
       maskMove872)]⟩,
     ⟨(blockIndex 36), (blockIndex 55), mark36, mark55, template180, [
       (EN.Certificate.SharedKeys.v17219, maskMove120), (EN.Certificate.SharedKeys.v19310,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 56), mark36, mark56, template180, [
       (EN.Certificate.SharedKeys.v17220, maskMove121), (EN.Certificate.SharedKeys.v19311,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 57), mark36, mark57, template180, [
       (EN.Certificate.SharedKeys.v17213, maskMove121), (EN.Certificate.SharedKeys.v19302,
       maskMove873)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5504
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5536


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 58), mark36, mark58, template180, [
      (EN.Certificate.SharedKeys.v17221, maskMove121), (EN.Certificate.SharedKeys.v19313,
      maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 59), mark36, mark59, template180, [
       (EN.Certificate.SharedKeys.v17223, maskMove121), (EN.Certificate.SharedKeys.v19314,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 60), mark36, mark60, template180, [
       (EN.Certificate.SharedKeys.v17224, maskMove121), (EN.Certificate.SharedKeys.v19316,
       maskMove873)]⟩,
     ⟨(blockIndex 36), (blockIndex 61), mark36, mark61, template181, [
       (EN.Certificate.SharedKeys.v17354, maskMove130), (EN.Certificate.SharedKeys.v19761,
       maskMove879)]⟩,
     ⟨(blockIndex 36), (blockIndex 62), mark36, mark62, template181, [
       (EN.Certificate.SharedKeys.v17361, maskMove130), (EN.Certificate.SharedKeys.v19769,
       maskMove878)]⟩,
     ⟨(blockIndex 36), (blockIndex 63), mark36, mark63, template181, [
       (EN.Certificate.SharedKeys.v17368, maskMove129), (EN.Certificate.SharedKeys.v19770,
       maskMove879)]⟩,
     ⟨(blockIndex 36), (blockIndex 64), mark36, mark64, template181, [
       (EN.Certificate.SharedKeys.v17369, maskMove130), (EN.Certificate.SharedKeys.v19771,
       maskMove879)]⟩,
     ⟨(blockIndex 36), (blockIndex 65), mark36, mark65, template181, [
       (EN.Certificate.SharedKeys.v17370, maskMove130), (EN.Certificate.SharedKeys.v19774,
       maskMove879)]⟩,
     ⟨(blockIndex 36), (blockIndex 66), mark36, mark66, template181, [
       (EN.Certificate.SharedKeys.v17373, maskMove130), (EN.Certificate.SharedKeys.v19775,
       maskMove879)]⟩,
     ⟨(blockIndex 36), (blockIndex 67), mark36, mark67, template181, [
       (EN.Certificate.SharedKeys.v17371, maskMove130), (EN.Certificate.SharedKeys.v19772,
       maskMove879)]⟩,
     ⟨(blockIndex 36), (blockIndex 68), mark36, mark68, template181, [
       (EN.Certificate.SharedKeys.v17374, maskMove130), (EN.Certificate.SharedKeys.v19777,
       maskMove879)]⟩,
     ⟨(blockIndex 36), (blockIndex 69), mark36, mark69, template182, [
       (EN.Certificate.SharedKeys.v17420, maskMove136), (EN.Certificate.SharedKeys.v19846,
       maskMove882)]⟩,
     ⟨(blockIndex 36), (blockIndex 70), mark36, mark70, template182, [
       (EN.Certificate.SharedKeys.v17427, maskMove136), (EN.Certificate.SharedKeys.v19862,
       maskMove881)]⟩,
     ⟨(blockIndex 36), (blockIndex 71), mark36, mark71, template182, [
       (EN.Certificate.SharedKeys.v17434, maskMove135), (EN.Certificate.SharedKeys.v19863,
       maskMove882)]⟩,
     ⟨(blockIndex 36), (blockIndex 72), mark36, mark72, template182, [
       (EN.Certificate.SharedKeys.v17435, maskMove136), (EN.Certificate.SharedKeys.v19864,
       maskMove882)]⟩,
     ⟨(blockIndex 36), (blockIndex 73), mark36, mark73, template182, [
       (EN.Certificate.SharedKeys.v17427, maskMove138), (EN.Certificate.SharedKeys.v19854,
       maskMove882)]⟩,
     ⟨(blockIndex 36), (blockIndex 74), mark36, mark74, template182, [
       (EN.Certificate.SharedKeys.v17436, maskMove136), (EN.Certificate.SharedKeys.v19867,
       maskMove882)]⟩,
     ⟨(blockIndex 36), (blockIndex 75), mark36, mark75, template182, [
       (EN.Certificate.SharedKeys.v17438, maskMove136), (EN.Certificate.SharedKeys.v19868,
       maskMove882)]⟩,
     ⟨(blockIndex 36), (blockIndex 76), mark36, mark76, template182, [
       (EN.Certificate.SharedKeys.v17436, maskMove138), (EN.Certificate.SharedKeys.v19865,
       maskMove882)]⟩,
     ⟨(blockIndex 36), (blockIndex 77), mark36, mark77, template182, [
       (EN.Certificate.SharedKeys.v17439, maskMove136), (EN.Certificate.SharedKeys.v19870,
       maskMove882)]⟩,
     ⟨(blockIndex 36), (blockIndex 116), mark36, mark116, template183, [
       (EN.Certificate.SharedKeys.v19227, maskMove211), (EN.Certificate.SharedKeys.v20894,
       maskMove950)]⟩,
     ⟨(blockIndex 36), (blockIndex 117), mark36, mark117, template183, [
       (EN.Certificate.SharedKeys.v19234, maskMove211), (EN.Certificate.SharedKeys.v20899,
       maskMove948)]⟩,
     ⟨(blockIndex 36), (blockIndex 119), mark36, mark119, template183, [
       (EN.Certificate.SharedKeys.v19242, maskMove211), (EN.Certificate.SharedKeys.v20900,
       maskMove950)]⟩,
     ⟨(blockIndex 36), (blockIndex 120), mark36, mark120, template183, [
       (EN.Certificate.SharedKeys.v19243, maskMove211), (EN.Certificate.SharedKeys.v20902,
       maskMove950)]⟩,
     ⟨(blockIndex 36), (blockIndex 122), mark36, mark122, template183, [
       (EN.Certificate.SharedKeys.v19245, maskMove211), (EN.Certificate.SharedKeys.v20904,
       maskMove950)]⟩,
     ⟨(blockIndex 36), (blockIndex 124), mark36, mark124, template184, [
       (EN.Certificate.SharedKeys.v19296, maskMove215), (EN.Certificate.SharedKeys.v20916,
       maskMove957)]⟩,
     ⟨(blockIndex 36), (blockIndex 125), mark36, mark125, template184, [
       (EN.Certificate.SharedKeys.v19310, maskMove215), (EN.Certificate.SharedKeys.v20921,
       maskMove955)]⟩,
     ⟨(blockIndex 36), (blockIndex 127), mark36, mark127, template184, [
       (EN.Certificate.SharedKeys.v19318, maskMove215), (EN.Certificate.SharedKeys.v20922,
       maskMove957)]⟩,
     ⟨(blockIndex 36), (blockIndex 128), mark36, mark128, template184, [
       (EN.Certificate.SharedKeys.v19303, maskMove215), (EN.Certificate.SharedKeys.v20916,
       maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 129), mark36, mark129, template184, [
       (EN.Certificate.SharedKeys.v19319, maskMove215), (EN.Certificate.SharedKeys.v20924,
       maskMove957)]⟩,
     ⟨(blockIndex 36), (blockIndex 131), mark36, mark131, template184, [
       (EN.Certificate.SharedKeys.v19321, maskMove215), (EN.Certificate.SharedKeys.v20924,
       maskMove959)]⟩,
     ⟨(blockIndex 36), (blockIndex 133), mark36, mark133, template185, [
       (EN.Certificate.SharedKeys.v19762, maskMove227), (EN.Certificate.SharedKeys.v21042,
       maskMove969)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5536
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5568


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 134), mark36, mark134, template185, [
      (EN.Certificate.SharedKeys.v19770, maskMove227), (EN.Certificate.SharedKeys.v21048,
      maskMove967)]⟩,
     ⟨(blockIndex 36), (blockIndex 136), mark36, mark136, template185, [
       (EN.Certificate.SharedKeys.v19779, maskMove227), (EN.Certificate.SharedKeys.v21049,
       maskMove969)]⟩,
     ⟨(blockIndex 36), (blockIndex 137), mark36, mark137, template185, [
       (EN.Certificate.SharedKeys.v19781, maskMove227), (EN.Certificate.SharedKeys.v21052,
       maskMove969)]⟩,
     ⟨(blockIndex 36), (blockIndex 139), mark36, mark139, template185, [
       (EN.Certificate.SharedKeys.v19780, maskMove227), (EN.Certificate.SharedKeys.v21050,
       maskMove969)]⟩,
     ⟨(blockIndex 36), (blockIndex 140), mark36, mark140, template185, [
       (EN.Certificate.SharedKeys.v19783, maskMove227), (EN.Certificate.SharedKeys.v21054,
       maskMove969)]⟩,
     ⟨(blockIndex 36), (blockIndex 142), mark36, mark142, template186, [
       (EN.Certificate.SharedKeys.v19847, maskMove232), (EN.Certificate.SharedKeys.v21070,
       maskMove976)]⟩,
     ⟨(blockIndex 36), (blockIndex 143), mark36, mark143, template186, [
       (EN.Certificate.SharedKeys.v19863, maskMove232), (EN.Certificate.SharedKeys.v21076,
       maskMove974)]⟩,
     ⟨(blockIndex 36), (blockIndex 145), mark36, mark145, template186, [
       (EN.Certificate.SharedKeys.v19872, maskMove232), (EN.Certificate.SharedKeys.v21077,
       maskMove976)]⟩,
     ⟨(blockIndex 36), (blockIndex 146), mark36, mark146, template186, [
       (EN.Certificate.SharedKeys.v19855, maskMove232), (EN.Certificate.SharedKeys.v21070,
       maskMove978)]⟩,
     ⟨(blockIndex 36), (blockIndex 147), mark36, mark147, template186, [
       (EN.Certificate.SharedKeys.v19874, maskMove232), (EN.Certificate.SharedKeys.v21080,
       maskMove976)]⟩,
     ⟨(blockIndex 36), (blockIndex 149), mark36, mark149, template186, [
       (EN.Certificate.SharedKeys.v19873, maskMove232), (EN.Certificate.SharedKeys.v21078,
       maskMove976)]⟩,
     ⟨(blockIndex 36), (blockIndex 150), mark36, mark150, template186, [
       (EN.Certificate.SharedKeys.v19876, maskMove232), (EN.Certificate.SharedKeys.v21080,
       maskMove978)]⟩,
     ⟨(blockIndex 36), (blockIndex 152), mark36, mark152, template187, [
       (EN.Certificate.SharedKeys.v04378, maskMove13)]⟩,
     ⟨(blockIndex 36), (blockIndex 153), mark36, mark153, template188, [
       (EN.Certificate.SharedKeys.v17467, maskMove301), (EN.Certificate.SharedKeys.v20237,
       maskMove1057)]⟩,
     ⟨(blockIndex 36), (blockIndex 154), mark36, mark154, template187, [
       (EN.Certificate.SharedKeys.v04401, maskMove11)]⟩,
     ⟨(blockIndex 36), (blockIndex 155), mark36, mark155, template188, [
       (EN.Certificate.SharedKeys.v17475, maskMove299), (EN.Certificate.SharedKeys.v20246,
       maskMove1057)]⟩,
     ⟨(blockIndex 36), (blockIndex 158), mark36, mark158, template187, [
       (EN.Certificate.SharedKeys.v04407, maskMove13)]⟩,
     ⟨(blockIndex 36), (blockIndex 159), mark36, mark159, template188, [
       (EN.Certificate.SharedKeys.v17471, maskMove301), (EN.Certificate.SharedKeys.v20245,
       maskMove1057)]⟩,
     ⟨(blockIndex 36), (blockIndex 160), mark36, mark160, template187, [
       (EN.Certificate.SharedKeys.v04419, maskMove13)]⟩,
     ⟨(blockIndex 36), (blockIndex 161), mark36, mark161, template188, [
       (EN.Certificate.SharedKeys.v17477, maskMove301), (EN.Certificate.SharedKeys.v20248,
       maskMove1057)]⟩,
     ⟨(blockIndex 36), (blockIndex 164), mark36, mark164, template188, [
       (EN.Certificate.SharedKeys.v17478, maskMove301), (EN.Certificate.SharedKeys.v20250,
       maskMove1057)]⟩,
     ⟨(blockIndex 36), (blockIndex 165), mark36, mark165, template189, [
       (EN.Certificate.SharedKeys.v17499, maskMove309), (EN.Certificate.SharedKeys.v20316,
       maskMove1061)]⟩,
     ⟨(blockIndex 36), (blockIndex 166), mark36, mark166, template189, [
       (EN.Certificate.SharedKeys.v17508, maskMove307), (EN.Certificate.SharedKeys.v20333,
       maskMove1061)]⟩,
     ⟨(blockIndex 36), (blockIndex 168), mark36, mark168, template189, [
       (EN.Certificate.SharedKeys.v17504, maskMove309), (EN.Certificate.SharedKeys.v20332,
       maskMove1061)]⟩,
     ⟨(blockIndex 36), (blockIndex 169), mark36, mark169, template189, [
       (EN.Certificate.SharedKeys.v17504, maskMove310), (EN.Certificate.SharedKeys.v20324,
       maskMove1061)]⟩,
     ⟨(blockIndex 36), (blockIndex 170), mark36, mark170, template189, [
       (EN.Certificate.SharedKeys.v17510, maskMove309), (EN.Certificate.SharedKeys.v20335,
       maskMove1061)]⟩,
     ⟨(blockIndex 36), (blockIndex 172), mark36, mark172, template189, [
       (EN.Certificate.SharedKeys.v17511, maskMove309), (EN.Certificate.SharedKeys.v20337,
       maskMove1061)]⟩,
     ⟨(blockIndex 36), (blockIndex 173), mark36, mark173, template190, [
       (EN.Certificate.SharedKeys.v17555, maskMove320), (EN.Certificate.SharedKeys.v20503,
       maskMove1073)]⟩,
     ⟨(blockIndex 36), (blockIndex 174), mark36, mark174, template190, [
       (EN.Certificate.SharedKeys.v17563, maskMove318), (EN.Certificate.SharedKeys.v20513,
       maskMove1073)]⟩,
     ⟨(blockIndex 36), (blockIndex 176), mark36, mark176, template190, [
       (EN.Certificate.SharedKeys.v17558, maskMove320), (EN.Certificate.SharedKeys.v20512,
       maskMove1073)]⟩,
     ⟨(blockIndex 36), (blockIndex 177), mark36, mark177, template190, [
       (EN.Certificate.SharedKeys.v17565, maskMove320), (EN.Certificate.SharedKeys.v20516,
       maskMove1073)]⟩,
     ⟨(blockIndex 36), (blockIndex 179), mark36, mark179, template190, [
       (EN.Certificate.SharedKeys.v17560, maskMove323), (EN.Certificate.SharedKeys.v20514,
       maskMove1073)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5568
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5600


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 180), mark36, mark180, template190, [
      (EN.Certificate.SharedKeys.v17566, maskMove320), (EN.Certificate.SharedKeys.v20518,
      maskMove1073)]⟩,
     ⟨(blockIndex 36), (blockIndex 181), mark36, mark181, template191, [
       (EN.Certificate.SharedKeys.v17595, maskMove329), (EN.Certificate.SharedKeys.v20600,
       maskMove1078)]⟩,
     ⟨(blockIndex 36), (blockIndex 182), mark36, mark182, template191, [
       (EN.Certificate.SharedKeys.v17611, maskMove327), (EN.Certificate.SharedKeys.v20619,
       maskMove1078)]⟩,
     ⟨(blockIndex 36), (blockIndex 184), mark36, mark184, template191, [
       (EN.Certificate.SharedKeys.v17606, maskMove329), (EN.Certificate.SharedKeys.v20618,
       maskMove1078)]⟩,
     ⟨(blockIndex 36), (blockIndex 185), mark36, mark185, template191, [
       (EN.Certificate.SharedKeys.v17601, maskMove329), (EN.Certificate.SharedKeys.v20609,
       maskMove1078)]⟩,
     ⟨(blockIndex 36), (blockIndex 186), mark36, mark186, template191, [
       (EN.Certificate.SharedKeys.v17614, maskMove329), (EN.Certificate.SharedKeys.v20622,
       maskMove1078)]⟩,
     ⟨(blockIndex 36), (blockIndex 188), mark36, mark188, template191, [
       (EN.Certificate.SharedKeys.v17612, maskMove329), (EN.Certificate.SharedKeys.v20620,
       maskMove1078)]⟩,
     ⟨(blockIndex 36), (blockIndex 189), mark36, mark189, template191, [
       (EN.Certificate.SharedKeys.v17615, maskMove329), (EN.Certificate.SharedKeys.v20624,
       maskMove1078)]⟩,
     ⟨(blockIndex 36), (blockIndex 190), mark36, mark190, template192, [
       (EN.Certificate.SharedKeys.v20239, maskMove368), (EN.Certificate.SharedKeys.v21188,
       maskMove1105)]⟩,
     ⟨(blockIndex 36), (blockIndex 191), mark36, mark191, template192, [
       (EN.Certificate.SharedKeys.v20246, maskMove368), (EN.Certificate.SharedKeys.v21196,
       maskMove1104)]⟩,
     ⟨(blockIndex 36), (blockIndex 192), mark36, mark192, template192, [
       (EN.Certificate.SharedKeys.v20258, maskMove367), (EN.Certificate.SharedKeys.v21198,
       maskMove1105)]⟩,
     ⟨(blockIndex 36), (blockIndex 193), mark36, mark193, template192, [
       (EN.Certificate.SharedKeys.v20252, maskMove368), (EN.Certificate.SharedKeys.v21197,
       maskMove1105)]⟩,
     ⟨(blockIndex 36), (blockIndex 194), mark36, mark194, template192, [
       (EN.Certificate.SharedKeys.v20259, maskMove368), (EN.Certificate.SharedKeys.v21200,
       maskMove1105)]⟩,
     ⟨(blockIndex 36), (blockIndex 195), mark36, mark195, template192, [
       (EN.Certificate.SharedKeys.v20261, maskMove368), (EN.Certificate.SharedKeys.v21201,
       maskMove1105)]⟩,
     ⟨(blockIndex 36), (blockIndex 196), mark36, mark196, template192, [
       (EN.Certificate.SharedKeys.v20262, maskMove368), (EN.Certificate.SharedKeys.v21203,
       maskMove1105)]⟩,
     ⟨(blockIndex 36), (blockIndex 197), mark36, mark197, template192, [
       (EN.Certificate.SharedKeys.v20263, maskMove368), (EN.Certificate.SharedKeys.v21204,
       maskMove1105)]⟩,
     ⟨(blockIndex 36), (blockIndex 198), mark36, mark198, template193, [
       (EN.Certificate.SharedKeys.v20318, maskMove371), (EN.Certificate.SharedKeys.v21231,
       maskMove1109)]⟩,
     ⟨(blockIndex 36), (blockIndex 199), mark36, mark199, template193, [
       (EN.Certificate.SharedKeys.v20333, maskMove371), (EN.Certificate.SharedKeys.v21239,
       maskMove1108)]⟩,
     ⟨(blockIndex 36), (blockIndex 200), mark36, mark200, template193, [
       (EN.Certificate.SharedKeys.v20345, maskMove370), (EN.Certificate.SharedKeys.v21240,
       maskMove1111)]⟩,
     ⟨(blockIndex 36), (blockIndex 201), mark36, mark201, template193, [
       (EN.Certificate.SharedKeys.v20339, maskMove371), (EN.Certificate.SharedKeys.v21240,
       maskMove1109)]⟩,
     ⟨(blockIndex 36), (blockIndex 202), mark36, mark202, template193, [
       (EN.Certificate.SharedKeys.v20326, maskMove371), (EN.Certificate.SharedKeys.v21231,
       maskMove1111)]⟩,
     ⟨(blockIndex 36), (blockIndex 203), mark36, mark203, template193, [
       (EN.Certificate.SharedKeys.v20346, maskMove371), (EN.Certificate.SharedKeys.v21242,
       maskMove1109)]⟩,
     ⟨(blockIndex 36), (blockIndex 204), mark36, mark204, template193, [
       (EN.Certificate.SharedKeys.v20348, maskMove371), (EN.Certificate.SharedKeys.v21243,
       maskMove1109)]⟩,
     ⟨(blockIndex 36), (blockIndex 205), mark36, mark205, template193, [
       (EN.Certificate.SharedKeys.v20349, maskMove371), (EN.Certificate.SharedKeys.v21242,
       maskMove1111)]⟩,
     ⟨(blockIndex 36), (blockIndex 206), mark36, mark206, template193, [
       (EN.Certificate.SharedKeys.v20350, maskMove371), (EN.Certificate.SharedKeys.v21243,
       maskMove1111)]⟩,
     ⟨(blockIndex 36), (blockIndex 207), mark36, mark207, template194, [
       (EN.Certificate.SharedKeys.v20505, maskMove377), (EN.Certificate.SharedKeys.v21301,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 208), mark36, mark208, template194, [
       (EN.Certificate.SharedKeys.v20513, maskMove377), (EN.Certificate.SharedKeys.v21310,
       maskMove1118)]⟩,
     ⟨(blockIndex 36), (blockIndex 209), mark36, mark209, template194, [
       (EN.Certificate.SharedKeys.v20527, maskMove376), (EN.Certificate.SharedKeys.v21312,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 210), mark36, mark210, template194, [
       (EN.Certificate.SharedKeys.v20520, maskMove377), (EN.Certificate.SharedKeys.v21311,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 211), mark36, mark211, template194, [
       (EN.Certificate.SharedKeys.v20529, maskMove377), (EN.Certificate.SharedKeys.v21315,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 212), mark36, mark212, template194, [
       (EN.Certificate.SharedKeys.v20531, maskMove377), (EN.Certificate.SharedKeys.v21316,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 213), mark36, mark213, template194, [
       (EN.Certificate.SharedKeys.v20528, maskMove377), (EN.Certificate.SharedKeys.v21313,
       maskMove1119)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5600
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5632


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 214), mark36, mark214, template194, [
      (EN.Certificate.SharedKeys.v20532, maskMove377), (EN.Certificate.SharedKeys.v21318,
      maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 215), mark36, mark215, template194, [
       (EN.Certificate.SharedKeys.v20533, maskMove377), (EN.Certificate.SharedKeys.v21319,
       maskMove1119)]⟩,
     ⟨(blockIndex 36), (blockIndex 216), mark36, mark216, template195, [
       (EN.Certificate.SharedKeys.v20602, maskMove380), (EN.Certificate.SharedKeys.v21353,
       maskMove1127)]⟩,
     ⟨(blockIndex 36), (blockIndex 217), mark36, mark217, template195, [
       (EN.Certificate.SharedKeys.v20619, maskMove380), (EN.Certificate.SharedKeys.v21362,
       maskMove1126)]⟩,
     ⟨(blockIndex 36), (blockIndex 218), mark36, mark218, template195, [
       (EN.Certificate.SharedKeys.v20633, maskMove379), (EN.Certificate.SharedKeys.v21363,
       maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 219), mark36, mark219, template195, [
       (EN.Certificate.SharedKeys.v20626, maskMove380), (EN.Certificate.SharedKeys.v21363,
       maskMove1127)]⟩,
     ⟨(blockIndex 36), (blockIndex 220), mark36, mark220, template195, [
       (EN.Certificate.SharedKeys.v20611, maskMove380), (EN.Certificate.SharedKeys.v21353,
       maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 221), mark36, mark221, template195, [
       (EN.Certificate.SharedKeys.v20635, maskMove380), (EN.Certificate.SharedKeys.v21366,
       maskMove1127)]⟩,
     ⟨(blockIndex 36), (blockIndex 222), mark36, mark222, template195, [
       (EN.Certificate.SharedKeys.v20637, maskMove380), (EN.Certificate.SharedKeys.v21367,
       maskMove1127)]⟩,
     ⟨(blockIndex 36), (blockIndex 223), mark36, mark223, template195, [
       (EN.Certificate.SharedKeys.v20634, maskMove380), (EN.Certificate.SharedKeys.v21364,
       maskMove1127)]⟩,
     ⟨(blockIndex 36), (blockIndex 224), mark36, mark224, template195, [
       (EN.Certificate.SharedKeys.v20638, maskMove380), (EN.Certificate.SharedKeys.v21366,
       maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 225), mark36, mark225, template195, [
       (EN.Certificate.SharedKeys.v20639, maskMove380), (EN.Certificate.SharedKeys.v21367,
       maskMove1129)]⟩,
     ⟨(blockIndex 36), (blockIndex 262), mark36, mark262, template196, [
       (EN.Certificate.SharedKeys.v21190, maskMove529), (EN.Certificate.SharedKeys.v21417,
       maskMove1279)]⟩,
     ⟨(blockIndex 36), (blockIndex 263), mark36, mark263, template196, [
       (EN.Certificate.SharedKeys.v21198, maskMove529), (EN.Certificate.SharedKeys.v21423,
       maskMove1277)]⟩,
     ⟨(blockIndex 36), (blockIndex 265), mark36, mark265, template196, [
       (EN.Certificate.SharedKeys.v21206, maskMove529), (EN.Certificate.SharedKeys.v21424,
       maskMove1279)]⟩,
     ⟨(blockIndex 36), (blockIndex 266), mark36, mark266, template196, [
       (EN.Certificate.SharedKeys.v21212, maskMove529), (EN.Certificate.SharedKeys.v21429,
       maskMove1279)]⟩,
     ⟨(blockIndex 36), (blockIndex 268), mark36, mark268, template196, [
       (EN.Certificate.SharedKeys.v21214, maskMove529), (EN.Certificate.SharedKeys.v21426,
       maskMove1279)]⟩,
     ⟨(blockIndex 36), (blockIndex 270), mark36, mark270, template196, [
       (EN.Certificate.SharedKeys.v21215, maskMove529), (EN.Certificate.SharedKeys.v21427,
       maskMove1279)]⟩,
     ⟨(blockIndex 36), (blockIndex 271), mark36, mark271, template197, [
       (EN.Certificate.SharedKeys.v21233, maskMove533), (EN.Certificate.SharedKeys.v21451,
       maskMove1285)]⟩,
     ⟨(blockIndex 36), (blockIndex 272), mark36, mark272, template197, [
       (EN.Certificate.SharedKeys.v21240, maskMove535), (EN.Certificate.SharedKeys.v21457,
       maskMove1283)]⟩,
     ⟨(blockIndex 36), (blockIndex 274), mark36, mark274, template197, [
       (EN.Certificate.SharedKeys.v21245, maskMove533), (EN.Certificate.SharedKeys.v21458,
       maskMove1285)]⟩,
     ⟨(blockIndex 36), (blockIndex 275), mark36, mark275, template197, [
       (EN.Certificate.SharedKeys.v21232, maskMove535), (EN.Certificate.SharedKeys.v21445,
       maskMove1285)]⟩,
     ⟨(blockIndex 36), (blockIndex 276), mark36, mark276, template197, [
       (EN.Certificate.SharedKeys.v21248, maskMove535), (EN.Certificate.SharedKeys.v21463,
       maskMove1285)]⟩,
     ⟨(blockIndex 36), (blockIndex 278), mark36, mark278, template197, [
       (EN.Certificate.SharedKeys.v21246, maskMove535), (EN.Certificate.SharedKeys.v21460,
       maskMove1285)]⟩,
     ⟨(blockIndex 36), (blockIndex 280), mark36, mark280, template197, [
       (EN.Certificate.SharedKeys.v21247, maskMove535), (EN.Certificate.SharedKeys.v21461,
       maskMove1285)]⟩,
     ⟨(blockIndex 36), (blockIndex 281), mark36, mark281, template198, [
       (EN.Certificate.SharedKeys.v21303, maskMove543), (EN.Certificate.SharedKeys.v21478,
       maskMove1303)]⟩,
     ⟨(blockIndex 36), (blockIndex 282), mark36, mark282, template198, [
       (EN.Certificate.SharedKeys.v21312, maskMove543), (EN.Certificate.SharedKeys.v21485,
       maskMove1301)]⟩,
     ⟨(blockIndex 36), (blockIndex 284), mark36, mark284, template198, [
       (EN.Certificate.SharedKeys.v21321, maskMove543), (EN.Certificate.SharedKeys.v21486,
       maskMove1303)]⟩,
     ⟨(blockIndex 36), (blockIndex 285), mark36, mark285, template198, [
       (EN.Certificate.SharedKeys.v21329, maskMove543), (EN.Certificate.SharedKeys.v21491,
       maskMove1303)]⟩,
     ⟨(blockIndex 36), (blockIndex 287), mark36, mark287, template198, [
       (EN.Certificate.SharedKeys.v21328, maskMove543), (EN.Certificate.SharedKeys.v21481,
       maskMove1307)]⟩,
     ⟨(blockIndex 36), (blockIndex 288), mark36, mark288, template198, [
       (EN.Certificate.SharedKeys.v21331, maskMove543), (EN.Certificate.SharedKeys.v21488,
       maskMove1303)]⟩,
     ⟨(blockIndex 36), (blockIndex 290), mark36, mark290, template198, [
       (EN.Certificate.SharedKeys.v21332, maskMove543), (EN.Certificate.SharedKeys.v21489,
       maskMove1303)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5632
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5664


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 291), mark36, mark291, template199, [
      (EN.Certificate.SharedKeys.v21355, maskMove548), (EN.Certificate.SharedKeys.v21503,
      maskMove1315)]⟩,
     ⟨(blockIndex 36), (blockIndex 292), mark36, mark292, template199, [
       (EN.Certificate.SharedKeys.v21363, maskMove550), (EN.Certificate.SharedKeys.v21510,
       maskMove1313)]⟩,
     ⟨(blockIndex 36), (blockIndex 294), mark36, mark294, template199, [
       (EN.Certificate.SharedKeys.v21369, maskMove548), (EN.Certificate.SharedKeys.v21511,
       maskMove1315)]⟩,
     ⟨(blockIndex 36), (blockIndex 295), mark36, mark295, template199, [
       (EN.Certificate.SharedKeys.v21354, maskMove550), (EN.Certificate.SharedKeys.v21499,
       maskMove1315)]⟩,
     ⟨(blockIndex 36), (blockIndex 296), mark36, mark296, template199, [
       (EN.Certificate.SharedKeys.v21373, maskMove550), (EN.Certificate.SharedKeys.v21516,
       maskMove1315)]⟩,
     ⟨(blockIndex 36), (blockIndex 298), mark36, mark298, template199, [
       (EN.Certificate.SharedKeys.v21370, maskMove550), (EN.Certificate.SharedKeys.v21506,
       maskMove1319)]⟩,
     ⟨(blockIndex 36), (blockIndex 299), mark36, mark299, template199, [
       (EN.Certificate.SharedKeys.v21371, maskMove550), (EN.Certificate.SharedKeys.v21513,
       maskMove1315)]⟩,
     ⟨(blockIndex 36), (blockIndex 301), mark36, mark301, template199, [
       (EN.Certificate.SharedKeys.v21372, maskMove550), (EN.Certificate.SharedKeys.v21514,
       maskMove1315)]⟩,
     ⟨(blockIndex 37), (blockIndex 37), mark37, mark37, template177, [
       (EN.Certificate.SharedKeys.v16128, maskMove104), (EN.Certificate.SharedKeys.v17448,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 38), mark37, mark38, template177, [
       (EN.Certificate.SharedKeys.v16129, maskMove104), (EN.Certificate.SharedKeys.v17449,
       maskMove863)]⟩,
     ⟨(blockIndex 37), (blockIndex 39), mark37, mark39, template177, [
       (EN.Certificate.SharedKeys.v16129, maskMove105), (EN.Certificate.SharedKeys.v17446,
       maskMove864)]⟩,
     ⟨(blockIndex 37), (blockIndex 40), mark37, mark40, template178, [
       (EN.Certificate.SharedKeys.v04391, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 41), mark37, mark41, template179, [
       (EN.Certificate.SharedKeys.v17084, maskMove117), (EN.Certificate.SharedKeys.v19229,
       maskMove869)]⟩,
     ⟨(blockIndex 37), (blockIndex 42), mark37, mark42, template178, [
       (EN.Certificate.SharedKeys.v04415, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 43), mark37, mark43, template179, [
       (EN.Certificate.SharedKeys.v17090, maskMove117), (EN.Certificate.SharedKeys.v19236,
       maskMove869)]⟩,
     ⟨(blockIndex 37), (blockIndex 44), mark37, mark44, template178, [
       (EN.Certificate.SharedKeys.v04421, maskMove12)]⟩,
     ⟨(blockIndex 37), (blockIndex 45), mark37, mark45, template179, [
       (EN.Certificate.SharedKeys.v17096, maskMove117), (EN.Certificate.SharedKeys.v19243,
       maskMove869)]⟩,
     ⟨(blockIndex 37), (blockIndex 46), mark37, mark46, template178, [
       (EN.Certificate.SharedKeys.v04433, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 47), mark37, mark47, template179, [
       (EN.Certificate.SharedKeys.v17101, maskMove117), (EN.Certificate.SharedKeys.v19247,
       maskMove869)]⟩,
     ⟨(blockIndex 37), (blockIndex 48), mark37, mark48, template178, [
       (EN.Certificate.SharedKeys.v04439, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 49), mark37, mark49, template179, [
       (EN.Certificate.SharedKeys.v17104, maskMove117), (EN.Certificate.SharedKeys.v19250,
       maskMove869)]⟩,
     ⟨(blockIndex 37), (blockIndex 50), mark37, mark50, template178, [
       (EN.Certificate.SharedKeys.v04445, maskMove12)]⟩,
     ⟨(blockIndex 37), (blockIndex 51), mark37, mark51, template179, [
       (EN.Certificate.SharedKeys.v17105, maskMove117), (EN.Certificate.SharedKeys.v19252,
       maskMove869)]⟩,
     ⟨(blockIndex 37), (blockIndex 52), mark37, mark52, template179, [
       (EN.Certificate.SharedKeys.v17106, maskMove117), (EN.Certificate.SharedKeys.v19253,
       maskMove869)]⟩,
     ⟨(blockIndex 37), (blockIndex 53), mark37, mark53, template180, [
       (EN.Certificate.SharedKeys.v17202, maskMove120), (EN.Certificate.SharedKeys.v19298,
       maskMove872)]⟩,
     ⟨(blockIndex 37), (blockIndex 54), mark37, mark54, template180, [
       (EN.Certificate.SharedKeys.v17209, maskMove120), (EN.Certificate.SharedKeys.v19312,
       maskMove872)]⟩,
     ⟨(blockIndex 37), (blockIndex 55), mark37, mark55, template180, [
       (EN.Certificate.SharedKeys.v17221, maskMove120), (EN.Certificate.SharedKeys.v19319,
       maskMove872)]⟩,
     ⟨(blockIndex 37), (blockIndex 56), mark37, mark56, template180, [
       (EN.Certificate.SharedKeys.v17226, maskMove120), (EN.Certificate.SharedKeys.v19323,
       maskMove872)]⟩,
     ⟨(blockIndex 37), (blockIndex 57), mark37, mark57, template180, [
       (EN.Certificate.SharedKeys.v17215, maskMove120), (EN.Certificate.SharedKeys.v19305,
       maskMove872)]⟩,
     ⟨(blockIndex 37), (blockIndex 58), mark37, mark58, template180, [
       (EN.Certificate.SharedKeys.v17229, maskMove120), (EN.Certificate.SharedKeys.v19326,
       maskMove872)]⟩,
     ⟨(blockIndex 37), (blockIndex 59), mark37, mark59, template180, [
       (EN.Certificate.SharedKeys.v17230, maskMove120), (EN.Certificate.SharedKeys.v19328,
       maskMove872)]⟩,
     ⟨(blockIndex 37), (blockIndex 60), mark37, mark60, template180, [
       (EN.Certificate.SharedKeys.v17231, maskMove120), (EN.Certificate.SharedKeys.v19329,
       maskMove872)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5664
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5696


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 61), mark37, mark61, template181, [
      (EN.Certificate.SharedKeys.v17356, maskMove129), (EN.Certificate.SharedKeys.v19765,
      maskMove878)]⟩,
     ⟨(blockIndex 37), (blockIndex 62), mark37, mark62, template181, [
       (EN.Certificate.SharedKeys.v17363, maskMove129), (EN.Certificate.SharedKeys.v19773,
       maskMove878)]⟩,
     ⟨(blockIndex 37), (blockIndex 63), mark37, mark63, template181, [
       (EN.Certificate.SharedKeys.v17370, maskMove129), (EN.Certificate.SharedKeys.v19781,
       maskMove878)]⟩,
     ⟨(blockIndex 37), (blockIndex 64), mark37, mark64, template181, [
       (EN.Certificate.SharedKeys.v17376, maskMove129), (EN.Certificate.SharedKeys.v19786,
       maskMove878)]⟩,
     ⟨(blockIndex 37), (blockIndex 65), mark37, mark65, template181, [
       (EN.Certificate.SharedKeys.v17380, maskMove129), (EN.Certificate.SharedKeys.v19793,
       maskMove878)]⟩,
     ⟨(blockIndex 37), (blockIndex 66), mark37, mark66, template181, [
       (EN.Certificate.SharedKeys.v17382, maskMove129), (EN.Certificate.SharedKeys.v19795,
       maskMove878)]⟩,
     ⟨(blockIndex 37), (blockIndex 67), mark37, mark67, template181, [
       (EN.Certificate.SharedKeys.v17381, maskMove129), (EN.Certificate.SharedKeys.v19790,
       maskMove878)]⟩,
     ⟨(blockIndex 37), (blockIndex 68), mark37, mark68, template181, [
       (EN.Certificate.SharedKeys.v17383, maskMove129), (EN.Certificate.SharedKeys.v19796,
       maskMove878)]⟩,
     ⟨(blockIndex 37), (blockIndex 69), mark37, mark69, template182, [
       (EN.Certificate.SharedKeys.v17422, maskMove135), (EN.Certificate.SharedKeys.v19850,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 70), mark37, mark70, template182, [
       (EN.Certificate.SharedKeys.v17429, maskMove135), (EN.Certificate.SharedKeys.v19866,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 71), mark37, mark71, template182, [
       (EN.Certificate.SharedKeys.v17436, maskMove135), (EN.Certificate.SharedKeys.v19874,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 72), mark37, mark72, template182, [
       (EN.Certificate.SharedKeys.v17441, maskMove135), (EN.Certificate.SharedKeys.v19879,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 73), mark37, mark73, template182, [
       (EN.Certificate.SharedKeys.v17430, maskMove137), (EN.Certificate.SharedKeys.v19858,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 74), mark37, mark74, template182, [
       (EN.Certificate.SharedKeys.v17444, maskMove135), (EN.Certificate.SharedKeys.v19886,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 75), mark37, mark75, template182, [
       (EN.Certificate.SharedKeys.v17446, maskMove135), (EN.Certificate.SharedKeys.v19888,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 76), mark37, mark76, template182, [
       (EN.Certificate.SharedKeys.v17445, maskMove135), (EN.Certificate.SharedKeys.v19883,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 77), mark37, mark77, template182, [
       (EN.Certificate.SharedKeys.v17447, maskMove135), (EN.Certificate.SharedKeys.v19889,
       maskMove881)]⟩,
     ⟨(blockIndex 37), (blockIndex 78), mark37, mark78, template200, [
       (EN.Certificate.SharedKeys.v04390, maskMove11)]⟩,
     ⟨(blockIndex 37), (blockIndex 79), mark37, mark79, template201, [
       (EN.Certificate.SharedKeys.v17085, maskMove161), (EN.Certificate.SharedKeys.v19230,
       maskMove908)]⟩,
     ⟨(blockIndex 37), (blockIndex 80), mark37, mark80, template200, [
       (EN.Certificate.SharedKeys.v04414, maskMove11)]⟩,
     ⟨(blockIndex 37), (blockIndex 81), mark37, mark81, template201, [
       (EN.Certificate.SharedKeys.v17097, maskMove161), (EN.Certificate.SharedKeys.v19244,
       maskMove908)]⟩,
     ⟨(blockIndex 37), (blockIndex 82), mark37, mark82, template200, [
       (EN.Certificate.SharedKeys.v04422, maskMove12)]⟩,
     ⟨(blockIndex 37), (blockIndex 83), mark37, mark83, template201, [
       (EN.Certificate.SharedKeys.v17091, maskMove161), (EN.Certificate.SharedKeys.v19238,
       maskMove908)]⟩,
     ⟨(blockIndex 37), (blockIndex 84), mark37, mark84, template200, [
       (EN.Certificate.SharedKeys.v04432, maskMove11)]⟩,
     ⟨(blockIndex 37), (blockIndex 85), mark37, mark85, template201, [
       (EN.Certificate.SharedKeys.v17102, maskMove161), (EN.Certificate.SharedKeys.v19248,
       maskMove908)]⟩,
     ⟨(blockIndex 37), (blockIndex 86), mark37, mark86, template200, [
       (EN.Certificate.SharedKeys.v04438, maskMove11)]⟩,
     ⟨(blockIndex 37), (blockIndex 87), mark37, mark87, template201, [
       (EN.Certificate.SharedKeys.v17107, maskMove161), (EN.Certificate.SharedKeys.v19255,
       maskMove908)]⟩,
     ⟨(blockIndex 37), (blockIndex 88), mark37, mark88, template200, [
       (EN.Certificate.SharedKeys.v04445, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 89), mark37, mark89, template201, [
       (EN.Certificate.SharedKeys.v17105, maskMove161), (EN.Certificate.SharedKeys.v19252,
       maskMove908)]⟩,
     ⟨(blockIndex 37), (blockIndex 90), mark37, mark90, template201, [
       (EN.Certificate.SharedKeys.v17109, maskMove161), (EN.Certificate.SharedKeys.v19256,
       maskMove908)]⟩,
     ⟨(blockIndex 37), (blockIndex 91), mark37, mark91, template202, [
       (EN.Certificate.SharedKeys.v17203, maskMove163), (EN.Certificate.SharedKeys.v19299,
       maskMove910)]⟩,
     ⟨(blockIndex 37), (blockIndex 92), mark37, mark92, template202, [
       (EN.Certificate.SharedKeys.v17222, maskMove163), (EN.Certificate.SharedKeys.v19320,
       maskMove910)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5696
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5728


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 93), mark37, mark93, template202, [
      (EN.Certificate.SharedKeys.v17210, maskMove163), (EN.Certificate.SharedKeys.v19314,
      maskMove910)]⟩,
     ⟨(blockIndex 37), (blockIndex 94), mark37, mark94, template202, [
       (EN.Certificate.SharedKeys.v17227, maskMove163), (EN.Certificate.SharedKeys.v19324,
       maskMove910)]⟩,
     ⟨(blockIndex 37), (blockIndex 95), mark37, mark95, template202, [
       (EN.Certificate.SharedKeys.v17216, maskMove163), (EN.Certificate.SharedKeys.v19306,
       maskMove910)]⟩,
     ⟨(blockIndex 37), (blockIndex 96), mark37, mark96, template202, [
       (EN.Certificate.SharedKeys.v17232, maskMove163), (EN.Certificate.SharedKeys.v19331,
       maskMove910)]⟩,
     ⟨(blockIndex 37), (blockIndex 97), mark37, mark97, template202, [
       (EN.Certificate.SharedKeys.v17230, maskMove163), (EN.Certificate.SharedKeys.v19328,
       maskMove910)]⟩,
     ⟨(blockIndex 37), (blockIndex 98), mark37, mark98, template202, [
       (EN.Certificate.SharedKeys.v17234, maskMove163), (EN.Certificate.SharedKeys.v19332,
       maskMove910)]⟩,
     ⟨(blockIndex 37), (blockIndex 99), mark37, mark99, template203, [
       (EN.Certificate.SharedKeys.v17358, maskMove168), (EN.Certificate.SharedKeys.v19766,
       maskMove915)]⟩,
     ⟨(blockIndex 37), (blockIndex 100), mark37, mark100, template203, [
       (EN.Certificate.SharedKeys.v17372, maskMove168), (EN.Certificate.SharedKeys.v19782,
       maskMove915)]⟩,
     ⟨(blockIndex 37), (blockIndex 101), mark37, mark101, template203, [
       (EN.Certificate.SharedKeys.v17365, maskMove168), (EN.Certificate.SharedKeys.v19775,
       maskMove915)]⟩,
     ⟨(blockIndex 37), (blockIndex 102), mark37, mark102, template203, [
       (EN.Certificate.SharedKeys.v17378, maskMove168), (EN.Certificate.SharedKeys.v19787,
       maskMove915)]⟩,
     ⟨(blockIndex 37), (blockIndex 103), mark37, mark103, template203, [
       (EN.Certificate.SharedKeys.v17387, maskMove168), (EN.Certificate.SharedKeys.v19798,
       maskMove915)]⟩,
     ⟨(blockIndex 37), (blockIndex 104), mark37, mark104, template203, [
       (EN.Certificate.SharedKeys.v17382, maskMove168), (EN.Certificate.SharedKeys.v19795,
       maskMove915)]⟩,
     ⟨(blockIndex 37), (blockIndex 105), mark37, mark105, template203, [
       (EN.Certificate.SharedKeys.v17385, maskMove168), (EN.Certificate.SharedKeys.v19791,
       maskMove915)]⟩,
     ⟨(blockIndex 37), (blockIndex 106), mark37, mark106, template203, [
       (EN.Certificate.SharedKeys.v17389, maskMove168), (EN.Certificate.SharedKeys.v19799,
       maskMove915)]⟩,
     ⟨(blockIndex 37), (blockIndex 107), mark37, mark107, template204, [
       (EN.Certificate.SharedKeys.v17423, maskMove173), (EN.Certificate.SharedKeys.v19851,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 108), mark37, mark108, template204, [
       (EN.Certificate.SharedKeys.v17437, maskMove173), (EN.Certificate.SharedKeys.v19875,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 109), mark37, mark109, template204, [
       (EN.Certificate.SharedKeys.v17431, maskMove173), (EN.Certificate.SharedKeys.v19868,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 110), mark37, mark110, template204, [
       (EN.Certificate.SharedKeys.v17442, maskMove173), (EN.Certificate.SharedKeys.v19880,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 111), mark37, mark111, template204, [
       (EN.Certificate.SharedKeys.v17431, maskMove174), (EN.Certificate.SharedKeys.v19859,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 112), mark37, mark112, template204, [
       (EN.Certificate.SharedKeys.v17448, maskMove173), (EN.Certificate.SharedKeys.v19891,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 113), mark37, mark113, template204, [
       (EN.Certificate.SharedKeys.v17446, maskMove173), (EN.Certificate.SharedKeys.v19888,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 114), mark37, mark114, template204, [
       (EN.Certificate.SharedKeys.v17446, maskMove174), (EN.Certificate.SharedKeys.v19884,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 115), mark37, mark115, template204, [
       (EN.Certificate.SharedKeys.v17450, maskMove173), (EN.Certificate.SharedKeys.v19892,
       maskMove917)]⟩,
     ⟨(blockIndex 37), (blockIndex 116), mark37, mark116, template183, [
       (EN.Certificate.SharedKeys.v19229, maskMove211), (EN.Certificate.SharedKeys.v20896,
       maskMove947)]⟩,
     ⟨(blockIndex 37), (blockIndex 117), mark37, mark117, template183, [
       (EN.Certificate.SharedKeys.v19236, maskMove211), (EN.Certificate.SharedKeys.v20901,
       maskMove947)]⟩,
     ⟨(blockIndex 37), (blockIndex 118), mark37, mark118, template183, [
       (EN.Certificate.SharedKeys.v19237, maskMove212), (EN.Certificate.SharedKeys.v20902,
       maskMove949)]⟩,
     ⟨(blockIndex 37), (blockIndex 119), mark37, mark119, template183, [
       (EN.Certificate.SharedKeys.v19247, maskMove211), (EN.Certificate.SharedKeys.v20906,
       maskMove947)]⟩,
     ⟨(blockIndex 37), (blockIndex 120), mark37, mark120, template183, [
       (EN.Certificate.SharedKeys.v19250, maskMove211), (EN.Certificate.SharedKeys.v20908,
       maskMove947)]⟩,
     ⟨(blockIndex 37), (blockIndex 121), mark37, mark121, template183, [
       (EN.Certificate.SharedKeys.v19251, maskMove211), (EN.Certificate.SharedKeys.v20909,
       maskMove947)]⟩,
     ⟨(blockIndex 37), (blockIndex 122), mark37, mark122, template183, [
       (EN.Certificate.SharedKeys.v19253, maskMove211), (EN.Certificate.SharedKeys.v20910,
       maskMove947)]⟩,
     ⟨(blockIndex 37), (blockIndex 123), mark37, mark123, template183, [
       (EN.Certificate.SharedKeys.v19254, maskMove211), (EN.Certificate.SharedKeys.v20911,
       maskMove947)]⟩,
     ⟨(blockIndex 37), (blockIndex 124), mark37, mark124, template184, [
       (EN.Certificate.SharedKeys.v19298, maskMove215), (EN.Certificate.SharedKeys.v20918,
       maskMove954)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5728
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5760


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 125), mark37, mark125, template184, [
      (EN.Certificate.SharedKeys.v19312, maskMove215), (EN.Certificate.SharedKeys.v20923,
      maskMove954)]⟩,
     ⟨(blockIndex 37), (blockIndex 126), mark37, mark126, template184, [
       (EN.Certificate.SharedKeys.v19313, maskMove216), (EN.Certificate.SharedKeys.v20924,
       maskMove956)]⟩,
     ⟨(blockIndex 37), (blockIndex 127), mark37, mark127, template184, [
       (EN.Certificate.SharedKeys.v19323, maskMove215), (EN.Certificate.SharedKeys.v20926,
       maskMove954)]⟩,
     ⟨(blockIndex 37), (blockIndex 128), mark37, mark128, template184, [
       (EN.Certificate.SharedKeys.v19305, maskMove215), (EN.Certificate.SharedKeys.v20919,
       maskMove958)]⟩,
     ⟨(blockIndex 37), (blockIndex 129), mark37, mark129, template184, [
       (EN.Certificate.SharedKeys.v19326, maskMove215), (EN.Certificate.SharedKeys.v20927,
       maskMove954)]⟩,
     ⟨(blockIndex 37), (blockIndex 130), mark37, mark130, template184, [
       (EN.Certificate.SharedKeys.v19327, maskMove215), (EN.Certificate.SharedKeys.v20928,
       maskMove954)]⟩,
     ⟨(blockIndex 37), (blockIndex 131), mark37, mark131, template184, [
       (EN.Certificate.SharedKeys.v19329, maskMove215), (EN.Certificate.SharedKeys.v20929,
       maskMove954)]⟩,
     ⟨(blockIndex 37), (blockIndex 132), mark37, mark132, template184, [
       (EN.Certificate.SharedKeys.v19330, maskMove215), (EN.Certificate.SharedKeys.v20930,
       maskMove954)]⟩,
     ⟨(blockIndex 37), (blockIndex 133), mark37, mark133, template185, [
       (EN.Certificate.SharedKeys.v19765, maskMove227), (EN.Certificate.SharedKeys.v21045,
       maskMove966)]⟩,
     ⟨(blockIndex 37), (blockIndex 134), mark37, mark134, template185, [
       (EN.Certificate.SharedKeys.v19773, maskMove227), (EN.Certificate.SharedKeys.v21051,
       maskMove966)]⟩,
     ⟨(blockIndex 37), (blockIndex 135), mark37, mark135, template185, [
       (EN.Certificate.SharedKeys.v19774, maskMove228), (EN.Certificate.SharedKeys.v21052,
       maskMove968)]⟩,
     ⟨(blockIndex 37), (blockIndex 136), mark37, mark136, template185, [
       (EN.Certificate.SharedKeys.v19786, maskMove227), (EN.Certificate.SharedKeys.v21057,
       maskMove966)]⟩,
     ⟨(blockIndex 37), (blockIndex 137), mark37, mark137, template185, [
       (EN.Certificate.SharedKeys.v19793, maskMove227), (EN.Certificate.SharedKeys.v21062,
       maskMove966)]⟩,
     ⟨(blockIndex 37), (blockIndex 138), mark37, mark138, template185, [
       (EN.Certificate.SharedKeys.v19794, maskMove227), (EN.Certificate.SharedKeys.v21063,
       maskMove966)]⟩,
     ⟨(blockIndex 37), (blockIndex 139), mark37, mark139, template185, [
       (EN.Certificate.SharedKeys.v19790, maskMove227), (EN.Certificate.SharedKeys.v21060,
       maskMove966)]⟩,
     ⟨(blockIndex 37), (blockIndex 140), mark37, mark140, template185, [
       (EN.Certificate.SharedKeys.v19796, maskMove227), (EN.Certificate.SharedKeys.v21064,
       maskMove966)]⟩,
     ⟨(blockIndex 37), (blockIndex 141), mark37, mark141, template185, [
       (EN.Certificate.SharedKeys.v19797, maskMove227), (EN.Certificate.SharedKeys.v21065,
       maskMove966)]⟩,
     ⟨(blockIndex 37), (blockIndex 142), mark37, mark142, template186, [
       (EN.Certificate.SharedKeys.v19850, maskMove232), (EN.Certificate.SharedKeys.v21073,
       maskMove973)]⟩,
     ⟨(blockIndex 37), (blockIndex 143), mark37, mark143, template186, [
       (EN.Certificate.SharedKeys.v19866, maskMove232), (EN.Certificate.SharedKeys.v21079,
       maskMove973)]⟩,
     ⟨(blockIndex 37), (blockIndex 144), mark37, mark144, template186, [
       (EN.Certificate.SharedKeys.v19867, maskMove233), (EN.Certificate.SharedKeys.v21080,
       maskMove975)]⟩,
     ⟨(blockIndex 37), (blockIndex 145), mark37, mark145, template186, [
       (EN.Certificate.SharedKeys.v19879, maskMove232), (EN.Certificate.SharedKeys.v21083,
       maskMove973)]⟩,
     ⟨(blockIndex 37), (blockIndex 146), mark37, mark146, template186, [
       (EN.Certificate.SharedKeys.v19858, maskMove232), (EN.Certificate.SharedKeys.v21074,
       maskMove977)]⟩,
     ⟨(blockIndex 37), (blockIndex 147), mark37, mark147, template186, [
       (EN.Certificate.SharedKeys.v19886, maskMove232), (EN.Certificate.SharedKeys.v21086,
       maskMove973)]⟩,
     ⟨(blockIndex 37), (blockIndex 148), mark37, mark148, template186, [
       (EN.Certificate.SharedKeys.v19887, maskMove232), (EN.Certificate.SharedKeys.v21087,
       maskMove973)]⟩,
     ⟨(blockIndex 37), (blockIndex 149), mark37, mark149, template186, [
       (EN.Certificate.SharedKeys.v19883, maskMove232), (EN.Certificate.SharedKeys.v21085,
       maskMove973)]⟩,
     ⟨(blockIndex 37), (blockIndex 150), mark37, mark150, template186, [
       (EN.Certificate.SharedKeys.v19889, maskMove232), (EN.Certificate.SharedKeys.v21088,
       maskMove973)]⟩,
     ⟨(blockIndex 37), (blockIndex 151), mark37, mark151, template186, [
       (EN.Certificate.SharedKeys.v19890, maskMove232), (EN.Certificate.SharedKeys.v21089,
       maskMove973)]⟩,
     ⟨(blockIndex 37), (blockIndex 152), mark37, mark152, template187, [
       (EN.Certificate.SharedKeys.v04389, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 153), mark37, mark153, template188, [
       (EN.Certificate.SharedKeys.v17468, maskMove298), (EN.Certificate.SharedKeys.v20241,
       maskMove1057)]⟩,
     ⟨(blockIndex 37), (blockIndex 154), mark37, mark154, template187, [
       (EN.Certificate.SharedKeys.v04413, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 155), mark37, mark155, template188, [
       (EN.Certificate.SharedKeys.v17476, maskMove298), (EN.Certificate.SharedKeys.v20260,
       maskMove1057)]⟩,
     ⟨(blockIndex 37), (blockIndex 156), mark37, mark156, template187, [
       (EN.Certificate.SharedKeys.v04419, maskMove12)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5760
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5792


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 157), mark37, mark157, template188, [
      (EN.Certificate.SharedKeys.v17477, maskMove300), (EN.Certificate.SharedKeys.v20261,
      maskMove1058)]⟩,
     ⟨(blockIndex 37), (blockIndex 158), mark37, mark158, template187, [
       (EN.Certificate.SharedKeys.v04431, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 159), mark37, mark159, template188, [
       (EN.Certificate.SharedKeys.v17472, maskMove298), (EN.Certificate.SharedKeys.v20254,
       maskMove1057)]⟩,
     ⟨(blockIndex 37), (blockIndex 160), mark37, mark160, template187, [
       (EN.Certificate.SharedKeys.v04437, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 161), mark37, mark161, template188, [
       (EN.Certificate.SharedKeys.v17479, maskMove298), (EN.Certificate.SharedKeys.v20268,
       maskMove1057)]⟩,
     ⟨(blockIndex 37), (blockIndex 162), mark37, mark162, template187, [
       (EN.Certificate.SharedKeys.v04443, maskMove10)]⟩,
     ⟨(blockIndex 37), (blockIndex 163), mark37, mark163, template188, [
       (EN.Certificate.SharedKeys.v17480, maskMove298), (EN.Certificate.SharedKeys.v20269,
       maskMove1057)]⟩,
     ⟨(blockIndex 37), (blockIndex 164), mark37, mark164, template188, [
       (EN.Certificate.SharedKeys.v17481, maskMove298), (EN.Certificate.SharedKeys.v20271,
       maskMove1057)]⟩,
     ⟨(blockIndex 37), (blockIndex 165), mark37, mark165, template189, [
       (EN.Certificate.SharedKeys.v17500, maskMove305), (EN.Certificate.SharedKeys.v20320,
       maskMove1061)]⟩,
     ⟨(blockIndex 37), (blockIndex 166), mark37, mark166, template189, [
       (EN.Certificate.SharedKeys.v17509, maskMove305), (EN.Certificate.SharedKeys.v20347,
       maskMove1061)]⟩,
     ⟨(blockIndex 37), (blockIndex 167), mark37, mark167, template189, [
       (EN.Certificate.SharedKeys.v17510, maskMove308), (EN.Certificate.SharedKeys.v20348,
       maskMove1062)]⟩,
     ⟨(blockIndex 37), (blockIndex 168), mark37, mark168, template189, [
       (EN.Certificate.SharedKeys.v17505, maskMove305), (EN.Certificate.SharedKeys.v20341,
       maskMove1061)]⟩,
     ⟨(blockIndex 37), (blockIndex 169), mark37, mark169, template189, [
       (EN.Certificate.SharedKeys.v17505, maskMove306), (EN.Certificate.SharedKeys.v20328,
       maskMove1061)]⟩,
     ⟨(blockIndex 37), (blockIndex 170), mark37, mark170, template189, [
       (EN.Certificate.SharedKeys.v17512, maskMove305), (EN.Certificate.SharedKeys.v20355,
       maskMove1061)]⟩,
     ⟨(blockIndex 37), (blockIndex 171), mark37, mark171, template189, [
       (EN.Certificate.SharedKeys.v17513, maskMove305), (EN.Certificate.SharedKeys.v20356,
       maskMove1061)]⟩,
     ⟨(blockIndex 37), (blockIndex 172), mark37, mark172, template189, [
       (EN.Certificate.SharedKeys.v17514, maskMove305), (EN.Certificate.SharedKeys.v20358,
       maskMove1061)]⟩,
     ⟨(blockIndex 37), (blockIndex 173), mark37, mark173, template190, [
       (EN.Certificate.SharedKeys.v17555, maskMove321), (EN.Certificate.SharedKeys.v20508,
       maskMove1073)]⟩,
     ⟨(blockIndex 37), (blockIndex 174), mark37, mark174, template190, [
       (EN.Certificate.SharedKeys.v17564, maskMove317), (EN.Certificate.SharedKeys.v20530,
       maskMove1073)]⟩,
     ⟨(blockIndex 37), (blockIndex 175), mark37, mark175, template190, [
       (EN.Certificate.SharedKeys.v17565, maskMove319), (EN.Certificate.SharedKeys.v20531,
       maskMove1074)]⟩,
     ⟨(blockIndex 37), (blockIndex 176), mark37, mark176, template190, [
       (EN.Certificate.SharedKeys.v17560, maskMove317), (EN.Certificate.SharedKeys.v20523,
       maskMove1073)]⟩,
     ⟨(blockIndex 37), (blockIndex 177), mark37, mark177, template190, [
       (EN.Certificate.SharedKeys.v17562, maskMove321), (EN.Certificate.SharedKeys.v20543,
       maskMove1073)]⟩,
     ⟨(blockIndex 37), (blockIndex 178), mark37, mark178, template190, [
       (EN.Certificate.SharedKeys.v17563, maskMove321), (EN.Certificate.SharedKeys.v20544,
       maskMove1073)]⟩,
     ⟨(blockIndex 37), (blockIndex 179), mark37, mark179, template190, [
       (EN.Certificate.SharedKeys.v17558, maskMove321), (EN.Certificate.SharedKeys.v20536,
       maskMove1073)]⟩,
     ⟨(blockIndex 37), (blockIndex 180), mark37, mark180, template190, [
       (EN.Certificate.SharedKeys.v17566, maskMove321), (EN.Certificate.SharedKeys.v20546,
       maskMove1073)]⟩,
     ⟨(blockIndex 37), (blockIndex 181), mark37, mark181, template191, [
       (EN.Certificate.SharedKeys.v17597, maskMove326), (EN.Certificate.SharedKeys.v20605,
       maskMove1078)]⟩,
     ⟨(blockIndex 37), (blockIndex 182), mark37, mark182, template191, [
       (EN.Certificate.SharedKeys.v17613, maskMove326), (EN.Certificate.SharedKeys.v20636,
       maskMove1078)]⟩,
     ⟨(blockIndex 37), (blockIndex 183), mark37, mark183, template191, [
       (EN.Certificate.SharedKeys.v17614, maskMove328), (EN.Certificate.SharedKeys.v20637,
       maskMove1079)]⟩,
     ⟨(blockIndex 37), (blockIndex 184), mark37, mark184, template191, [
       (EN.Certificate.SharedKeys.v17608, maskMove326), (EN.Certificate.SharedKeys.v20629,
       maskMove1078)]⟩,
     ⟨(blockIndex 37), (blockIndex 185), mark37, mark185, template191, [
       (EN.Certificate.SharedKeys.v17603, maskMove326), (EN.Certificate.SharedKeys.v20614,
       maskMove1078)]⟩,
     ⟨(blockIndex 37), (blockIndex 186), mark37, mark186, template191, [
       (EN.Certificate.SharedKeys.v17619, maskMove326), (EN.Certificate.SharedKeys.v20649,
       maskMove1078)]⟩,
     ⟨(blockIndex 37), (blockIndex 187), mark37, mark187, template191, [
       (EN.Certificate.SharedKeys.v17620, maskMove326), (EN.Certificate.SharedKeys.v20650,
       maskMove1078)]⟩,
     ⟨(blockIndex 37), (blockIndex 188), mark37, mark188, template191, [
       (EN.Certificate.SharedKeys.v17617, maskMove326), (EN.Certificate.SharedKeys.v20642,
       maskMove1078)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5792
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5824


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 189), mark37, mark189, template191, [
      (EN.Certificate.SharedKeys.v17621, maskMove326), (EN.Certificate.SharedKeys.v20652,
      maskMove1078)]⟩,
     ⟨(blockIndex 37), (blockIndex 190), mark37, mark190, template192, [
       (EN.Certificate.SharedKeys.v20240, maskMove367), (EN.Certificate.SharedKeys.v21191,
       maskMove1104)]⟩,
     ⟨(blockIndex 37), (blockIndex 191), mark37, mark191, template192, [
       (EN.Certificate.SharedKeys.v20247, maskMove367), (EN.Certificate.SharedKeys.v21199,
       maskMove1104)]⟩,
     ⟨(blockIndex 37), (blockIndex 192), mark37, mark192, template192, [
       (EN.Certificate.SharedKeys.v20259, maskMove367), (EN.Certificate.SharedKeys.v21212,
       maskMove1104)]⟩,
     ⟨(blockIndex 37), (blockIndex 193), mark37, mark193, template192, [
       (EN.Certificate.SharedKeys.v20253, maskMove367), (EN.Certificate.SharedKeys.v21207,
       maskMove1104)]⟩,
     ⟨(blockIndex 37), (blockIndex 194), mark37, mark194, template192, [
       (EN.Certificate.SharedKeys.v20264, maskMove367), (EN.Certificate.SharedKeys.v21216,
       maskMove1104)]⟩,
     ⟨(blockIndex 37), (blockIndex 195), mark37, mark195, template192, [
       (EN.Certificate.SharedKeys.v20265, maskMove367), (EN.Certificate.SharedKeys.v21218,
       maskMove1104)]⟩,
     ⟨(blockIndex 37), (blockIndex 196), mark37, mark196, template192, [
       (EN.Certificate.SharedKeys.v20266, maskMove367), (EN.Certificate.SharedKeys.v21219,
       maskMove1104)]⟩,
     ⟨(blockIndex 37), (blockIndex 197), mark37, mark197, template192, [
       (EN.Certificate.SharedKeys.v20267, maskMove367), (EN.Certificate.SharedKeys.v21221,
       maskMove1104)]⟩,
     ⟨(blockIndex 37), (blockIndex 198), mark37, mark198, template193, [
       (EN.Certificate.SharedKeys.v20319, maskMove370), (EN.Certificate.SharedKeys.v21234,
       maskMove1108)]⟩,
     ⟨(blockIndex 37), (blockIndex 199), mark37, mark199, template193, [
       (EN.Certificate.SharedKeys.v20334, maskMove370), (EN.Certificate.SharedKeys.v21241,
       maskMove1108)]⟩,
     ⟨(blockIndex 37), (blockIndex 200), mark37, mark200, template193, [
       (EN.Certificate.SharedKeys.v20346, maskMove370), (EN.Certificate.SharedKeys.v21248,
       maskMove1110)]⟩,
     ⟨(blockIndex 37), (blockIndex 201), mark37, mark201, template193, [
       (EN.Certificate.SharedKeys.v20340, maskMove370), (EN.Certificate.SharedKeys.v21246,
       maskMove1108)]⟩,
     ⟨(blockIndex 37), (blockIndex 202), mark37, mark202, template193, [
       (EN.Certificate.SharedKeys.v20327, maskMove370), (EN.Certificate.SharedKeys.v21236,
       maskMove1110)]⟩,
     ⟨(blockIndex 37), (blockIndex 203), mark37, mark203, template193, [
       (EN.Certificate.SharedKeys.v20351, maskMove370), (EN.Certificate.SharedKeys.v21250,
       maskMove1108)]⟩,
     ⟨(blockIndex 37), (blockIndex 204), mark37, mark204, template193, [
       (EN.Certificate.SharedKeys.v20352, maskMove370), (EN.Certificate.SharedKeys.v21252,
       maskMove1108)]⟩,
     ⟨(blockIndex 37), (blockIndex 205), mark37, mark205, template193, [
       (EN.Certificate.SharedKeys.v20353, maskMove370), (EN.Certificate.SharedKeys.v21253,
       maskMove1108)]⟩,
     ⟨(blockIndex 37), (blockIndex 206), mark37, mark206, template193, [
       (EN.Certificate.SharedKeys.v20354, maskMove370), (EN.Certificate.SharedKeys.v21255,
       maskMove1108)]⟩,
     ⟨(blockIndex 37), (blockIndex 207), mark37, mark207, template194, [
       (EN.Certificate.SharedKeys.v20507, maskMove376), (EN.Certificate.SharedKeys.v21305,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 208), mark37, mark208, template194, [
       (EN.Certificate.SharedKeys.v20515, maskMove376), (EN.Certificate.SharedKeys.v21314,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 209), mark37, mark209, template194, [
       (EN.Certificate.SharedKeys.v20529, maskMove376), (EN.Certificate.SharedKeys.v21329,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 210), mark37, mark210, template194, [
       (EN.Certificate.SharedKeys.v20522, maskMove376), (EN.Certificate.SharedKeys.v21323,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 211), mark37, mark211, template194, [
       (EN.Certificate.SharedKeys.v20539, maskMove376), (EN.Certificate.SharedKeys.v21338,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 212), mark37, mark212, template194, [
       (EN.Certificate.SharedKeys.v20540, maskMove376), (EN.Certificate.SharedKeys.v21340,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 213), mark37, mark213, template194, [
       (EN.Certificate.SharedKeys.v20535, maskMove376), (EN.Certificate.SharedKeys.v21334,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 214), mark37, mark214, template194, [
       (EN.Certificate.SharedKeys.v20541, maskMove376), (EN.Certificate.SharedKeys.v21341,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 215), mark37, mark215, template194, [
       (EN.Certificate.SharedKeys.v20542, maskMove376), (EN.Certificate.SharedKeys.v21343,
       maskMove1118)]⟩,
     ⟨(blockIndex 37), (blockIndex 216), mark37, mark216, template195, [
       (EN.Certificate.SharedKeys.v20604, maskMove379), (EN.Certificate.SharedKeys.v21357,
       maskMove1126)]⟩,
     ⟨(blockIndex 37), (blockIndex 217), mark37, mark217, template195, [
       (EN.Certificate.SharedKeys.v20621, maskMove379), (EN.Certificate.SharedKeys.v21365,
       maskMove1126)]⟩,
     ⟨(blockIndex 37), (blockIndex 218), mark37, mark218, template195, [
       (EN.Certificate.SharedKeys.v20635, maskMove379), (EN.Certificate.SharedKeys.v21373,
       maskMove1128)]⟩,
     ⟨(blockIndex 37), (blockIndex 219), mark37, mark219, template195, [
       (EN.Certificate.SharedKeys.v20628, maskMove379), (EN.Certificate.SharedKeys.v21371,
       maskMove1126)]⟩,
     ⟨(blockIndex 37), (blockIndex 220), mark37, mark220, template195, [
       (EN.Certificate.SharedKeys.v20613, maskMove379), (EN.Certificate.SharedKeys.v21359,
       maskMove1128)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5824
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5856


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 221), mark37, mark221, template195, [
      (EN.Certificate.SharedKeys.v20645, maskMove379), (EN.Certificate.SharedKeys.v21378,
      maskMove1126)]⟩,
     ⟨(blockIndex 37), (blockIndex 222), mark37, mark222, template195, [
       (EN.Certificate.SharedKeys.v20646, maskMove379), (EN.Certificate.SharedKeys.v21380,
       maskMove1126)]⟩,
     ⟨(blockIndex 37), (blockIndex 223), mark37, mark223, template195, [
       (EN.Certificate.SharedKeys.v20641, maskMove379), (EN.Certificate.SharedKeys.v21376,
       maskMove1126)]⟩,
     ⟨(blockIndex 37), (blockIndex 224), mark37, mark224, template195, [
       (EN.Certificate.SharedKeys.v20647, maskMove379), (EN.Certificate.SharedKeys.v21381,
       maskMove1126)]⟩,
     ⟨(blockIndex 37), (blockIndex 225), mark37, mark225, template195, [
       (EN.Certificate.SharedKeys.v20648, maskMove379), (EN.Certificate.SharedKeys.v21383,
       maskMove1126)]⟩,
     ⟨(blockIndex 37), (blockIndex 226), mark37, mark226, template205, [
       (EN.Certificate.SharedKeys.v20241, maskMove492), (EN.Certificate.SharedKeys.v21192,
       maskMove1228)]⟩,
     ⟨(blockIndex 37), (blockIndex 227), mark37, mark227, template205, [
       (EN.Certificate.SharedKeys.v20260, maskMove492), (EN.Certificate.SharedKeys.v21213,
       maskMove1228)]⟩,
     ⟨(blockIndex 37), (blockIndex 228), mark37, mark228, template205, [
       (EN.Certificate.SharedKeys.v20248, maskMove492), (EN.Certificate.SharedKeys.v21201,
       maskMove1228)]⟩,
     ⟨(blockIndex 37), (blockIndex 229), mark37, mark229, template205, [
       (EN.Certificate.SharedKeys.v20254, maskMove492), (EN.Certificate.SharedKeys.v21208,
       maskMove1228)]⟩,
     ⟨(blockIndex 37), (blockIndex 230), mark37, mark230, template205, [
       (EN.Certificate.SharedKeys.v20268, maskMove492), (EN.Certificate.SharedKeys.v21222,
       maskMove1228)]⟩,
     ⟨(blockIndex 37), (blockIndex 231), mark37, mark231, template205, [
       (EN.Certificate.SharedKeys.v20265, maskMove492), (EN.Certificate.SharedKeys.v21218,
       maskMove1228)]⟩,
     ⟨(blockIndex 37), (blockIndex 232), mark37, mark232, template205, [
       (EN.Certificate.SharedKeys.v20270, maskMove492), (EN.Certificate.SharedKeys.v21223,
       maskMove1228)]⟩,
     ⟨(blockIndex 37), (blockIndex 233), mark37, mark233, template205, [
       (EN.Certificate.SharedKeys.v20271, maskMove492), (EN.Certificate.SharedKeys.v21224,
       maskMove1228)]⟩,
     ⟨(blockIndex 37), (blockIndex 234), mark37, mark234, template206, [
       (EN.Certificate.SharedKeys.v20320, maskMove494), (EN.Certificate.SharedKeys.v21235,
       maskMove1231)]⟩,
     ⟨(blockIndex 37), (blockIndex 235), mark37, mark235, template206, [
       (EN.Certificate.SharedKeys.v20347, maskMove494), (EN.Certificate.SharedKeys.v21249,
       maskMove1232)]⟩,
     ⟨(blockIndex 37), (blockIndex 236), mark37, mark236, template206, [
       (EN.Certificate.SharedKeys.v20335, maskMove494), (EN.Certificate.SharedKeys.v21243,
       maskMove1231)]⟩,
     ⟨(blockIndex 37), (blockIndex 237), mark37, mark237, template206, [
       (EN.Certificate.SharedKeys.v20341, maskMove494), (EN.Certificate.SharedKeys.v21247,
       maskMove1231)]⟩,
     ⟨(blockIndex 37), (blockIndex 238), mark37, mark238, template206, [
       (EN.Certificate.SharedKeys.v20328, maskMove494), (EN.Certificate.SharedKeys.v21237,
       maskMove1232)]⟩,
     ⟨(blockIndex 37), (blockIndex 239), mark37, mark239, template206, [
       (EN.Certificate.SharedKeys.v20355, maskMove494), (EN.Certificate.SharedKeys.v21256,
       maskMove1231)]⟩,
     ⟨(blockIndex 37), (blockIndex 240), mark37, mark240, template206, [
       (EN.Certificate.SharedKeys.v20352, maskMove494), (EN.Certificate.SharedKeys.v21252,
       maskMove1231)]⟩,
     ⟨(blockIndex 37), (blockIndex 241), mark37, mark241, template206, [
       (EN.Certificate.SharedKeys.v20357, maskMove494), (EN.Certificate.SharedKeys.v21255,
       maskMove1232)]⟩,
     ⟨(blockIndex 37), (blockIndex 242), mark37, mark242, template206, [
       (EN.Certificate.SharedKeys.v20358, maskMove494), (EN.Certificate.SharedKeys.v21257,
       maskMove1231)]⟩,
     ⟨(blockIndex 37), (blockIndex 243), mark37, mark243, template207, [
       (EN.Certificate.SharedKeys.v20508, maskMove499), (EN.Certificate.SharedKeys.v21306,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 244), mark37, mark244, template207, [
       (EN.Certificate.SharedKeys.v20530, maskMove499), (EN.Certificate.SharedKeys.v21330,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 245), mark37, mark245, template207, [
       (EN.Certificate.SharedKeys.v20516, maskMove499), (EN.Certificate.SharedKeys.v21316,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 246), mark37, mark246, template207, [
       (EN.Certificate.SharedKeys.v20523, maskMove499), (EN.Certificate.SharedKeys.v21324,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 247), mark37, mark247, template207, [
       (EN.Certificate.SharedKeys.v20543, maskMove499), (EN.Certificate.SharedKeys.v21344,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 248), mark37, mark248, template207, [
       (EN.Certificate.SharedKeys.v20540, maskMove499), (EN.Certificate.SharedKeys.v21340,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 249), mark37, mark249, template207, [
       (EN.Certificate.SharedKeys.v20536, maskMove499), (EN.Certificate.SharedKeys.v21335,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 250), mark37, mark250, template207, [
       (EN.Certificate.SharedKeys.v20545, maskMove499), (EN.Certificate.SharedKeys.v21345,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 251), mark37, mark251, template207, [
       (EN.Certificate.SharedKeys.v20546, maskMove499), (EN.Certificate.SharedKeys.v21346,
       maskMove1237)]⟩,
     ⟨(blockIndex 37), (blockIndex 252), mark37, mark252, template208, [
       (EN.Certificate.SharedKeys.v20605, maskMove501), (EN.Certificate.SharedKeys.v21358,
       maskMove1244)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5856
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5888


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 253), mark37, mark253, template208, [
      (EN.Certificate.SharedKeys.v20636, maskMove501), (EN.Certificate.SharedKeys.v21374,
      maskMove1245)]⟩,
     ⟨(blockIndex 37), (blockIndex 254), mark37, mark254, template208, [
       (EN.Certificate.SharedKeys.v20622, maskMove501), (EN.Certificate.SharedKeys.v21367,
       maskMove1244)]⟩,
     ⟨(blockIndex 37), (blockIndex 255), mark37, mark255, template208, [
       (EN.Certificate.SharedKeys.v20629, maskMove501), (EN.Certificate.SharedKeys.v21372,
       maskMove1244)]⟩,
     ⟨(blockIndex 37), (blockIndex 256), mark37, mark256, template208, [
       (EN.Certificate.SharedKeys.v20614, maskMove501), (EN.Certificate.SharedKeys.v21360,
       maskMove1245)]⟩,
     ⟨(blockIndex 37), (blockIndex 257), mark37, mark257, template208, [
       (EN.Certificate.SharedKeys.v20649, maskMove501), (EN.Certificate.SharedKeys.v21384,
       maskMove1244)]⟩,
     ⟨(blockIndex 37), (blockIndex 258), mark37, mark258, template208, [
       (EN.Certificate.SharedKeys.v20646, maskMove501), (EN.Certificate.SharedKeys.v21380,
       maskMove1244)]⟩,
     ⟨(blockIndex 37), (blockIndex 259), mark37, mark259, template208, [
       (EN.Certificate.SharedKeys.v20642, maskMove501), (EN.Certificate.SharedKeys.v21377,
       maskMove1244)]⟩,
     ⟨(blockIndex 37), (blockIndex 260), mark37, mark260, template208, [
       (EN.Certificate.SharedKeys.v20651, maskMove501), (EN.Certificate.SharedKeys.v21383,
       maskMove1245)]⟩,
     ⟨(blockIndex 37), (blockIndex 261), mark37, mark261, template208, [
       (EN.Certificate.SharedKeys.v20652, maskMove501), (EN.Certificate.SharedKeys.v21385,
       maskMove1244)]⟩,
     ⟨(blockIndex 37), (blockIndex 262), mark37, mark262, template196, [
       (EN.Certificate.SharedKeys.v21191, maskMove529), (EN.Certificate.SharedKeys.v21421,
       maskMove1276)]⟩,
     ⟨(blockIndex 37), (blockIndex 263), mark37, mark263, template196, [
       (EN.Certificate.SharedKeys.v21199, maskMove529), (EN.Certificate.SharedKeys.v21428,
       maskMove1276)]⟩,
     ⟨(blockIndex 37), (blockIndex 264), mark37, mark264, template196, [
       (EN.Certificate.SharedKeys.v21200, maskMove530), (EN.Certificate.SharedKeys.v21429,
       maskMove1278)]⟩,
     ⟨(blockIndex 37), (blockIndex 265), mark37, mark265, template196, [
       (EN.Certificate.SharedKeys.v21207, maskMove529), (EN.Certificate.SharedKeys.v21433,
       maskMove1276)]⟩,
     ⟨(blockIndex 37), (blockIndex 266), mark37, mark266, template196, [
       (EN.Certificate.SharedKeys.v21216, maskMove529), (EN.Certificate.SharedKeys.v21441,
       maskMove1276)]⟩,
     ⟨(blockIndex 37), (blockIndex 267), mark37, mark267, template196, [
       (EN.Certificate.SharedKeys.v21217, maskMove529), (EN.Certificate.SharedKeys.v21442,
       maskMove1276)]⟩,
     ⟨(blockIndex 37), (blockIndex 268), mark37, mark268, template196, [
       (EN.Certificate.SharedKeys.v21219, maskMove529), (EN.Certificate.SharedKeys.v21437,
       maskMove1276)]⟩,
     ⟨(blockIndex 37), (blockIndex 269), mark37, mark269, template196, [
       (EN.Certificate.SharedKeys.v21220, maskMove529), (EN.Certificate.SharedKeys.v21438,
       maskMove1278)]⟩,
     ⟨(blockIndex 37), (blockIndex 270), mark37, mark270, template196, [
       (EN.Certificate.SharedKeys.v21221, maskMove529), (EN.Certificate.SharedKeys.v21440,
       maskMove1276)]⟩,
     ⟨(blockIndex 37), (blockIndex 271), mark37, mark271, template197, [
       (EN.Certificate.SharedKeys.v21234, maskMove533), (EN.Certificate.SharedKeys.v21455,
       maskMove1282)]⟩,
     ⟨(blockIndex 37), (blockIndex 272), mark37, mark272, template197, [
       (EN.Certificate.SharedKeys.v21241, maskMove533), (EN.Certificate.SharedKeys.v21462,
       maskMove1282)]⟩,
     ⟨(blockIndex 37), (blockIndex 273), mark37, mark273, template197, [
       (EN.Certificate.SharedKeys.v21242, maskMove534), (EN.Certificate.SharedKeys.v21463,
       maskMove1284)]⟩,
     ⟨(blockIndex 37), (blockIndex 274), mark37, mark274, template197, [
       (EN.Certificate.SharedKeys.v21246, maskMove533), (EN.Certificate.SharedKeys.v21467,
       maskMove1282)]⟩,
     ⟨(blockIndex 37), (blockIndex 275), mark37, mark275, template197, [
       (EN.Certificate.SharedKeys.v21236, maskMove535), (EN.Certificate.SharedKeys.v21449,
       maskMove1282)]⟩,
     ⟨(blockIndex 37), (blockIndex 276), mark37, mark276, template197, [
       (EN.Certificate.SharedKeys.v21250, maskMove533), (EN.Certificate.SharedKeys.v21475,
       maskMove1282)]⟩,
     ⟨(blockIndex 37), (blockIndex 277), mark37, mark277, template197, [
       (EN.Certificate.SharedKeys.v21251, maskMove533), (EN.Certificate.SharedKeys.v21476,
       maskMove1282)]⟩,
     ⟨(blockIndex 37), (blockIndex 278), mark37, mark278, template197, [
       (EN.Certificate.SharedKeys.v21253, maskMove533), (EN.Certificate.SharedKeys.v21471,
       maskMove1282)]⟩,
     ⟨(blockIndex 37), (blockIndex 279), mark37, mark279, template197, [
       (EN.Certificate.SharedKeys.v21254, maskMove533), (EN.Certificate.SharedKeys.v21472,
       maskMove1284)]⟩,
     ⟨(blockIndex 37), (blockIndex 280), mark37, mark280, template197, [
       (EN.Certificate.SharedKeys.v21255, maskMove533), (EN.Certificate.SharedKeys.v21474,
       maskMove1282)]⟩,
     ⟨(blockIndex 37), (blockIndex 281), mark37, mark281, template198, [
       (EN.Certificate.SharedKeys.v21305, maskMove543), (EN.Certificate.SharedKeys.v21483,
       maskMove1300)]⟩,
     ⟨(blockIndex 37), (blockIndex 282), mark37, mark282, template198, [
       (EN.Certificate.SharedKeys.v21314, maskMove543), (EN.Certificate.SharedKeys.v21490,
       maskMove1300)]⟩,
     ⟨(blockIndex 37), (blockIndex 283), mark37, mark283, template198, [
       (EN.Certificate.SharedKeys.v21315, maskMove544), (EN.Certificate.SharedKeys.v21491,
       maskMove1302)]⟩,
     ⟨(blockIndex 37), (blockIndex 284), mark37, mark284, template198, [
       (EN.Certificate.SharedKeys.v21323, maskMove543), (EN.Certificate.SharedKeys.v21494,
       maskMove1300)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5888
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5920


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 285), mark37, mark285, template198, [
      (EN.Certificate.SharedKeys.v21338, maskMove543), (EN.Certificate.SharedKeys.v21495,
      maskMove1300)]⟩,
     ⟨(blockIndex 37), (blockIndex 286), mark37, mark286, template198, [
       (EN.Certificate.SharedKeys.v21339, maskMove543), (EN.Certificate.SharedKeys.v21496,
       maskMove1300)]⟩,
     ⟨(blockIndex 37), (blockIndex 287), mark37, mark287, template198, [
       (EN.Certificate.SharedKeys.v21334, maskMove543), (EN.Certificate.SharedKeys.v21483,
       maskMove1304)]⟩,
     ⟨(blockIndex 37), (blockIndex 288), mark37, mark288, template198, [
       (EN.Certificate.SharedKeys.v21341, maskMove543), (EN.Certificate.SharedKeys.v21490,
       maskMove1304)]⟩,
     ⟨(blockIndex 37), (blockIndex 289), mark37, mark289, template198, [
       (EN.Certificate.SharedKeys.v21342, maskMove543), (EN.Certificate.SharedKeys.v21491,
       maskMove1306)]⟩,
     ⟨(blockIndex 37), (blockIndex 290), mark37, mark290, template198, [
       (EN.Certificate.SharedKeys.v21343, maskMove543), (EN.Certificate.SharedKeys.v21494,
       maskMove1304)]⟩,
     ⟨(blockIndex 37), (blockIndex 291), mark37, mark291, template199, [
       (EN.Certificate.SharedKeys.v21357, maskMove548), (EN.Certificate.SharedKeys.v21508,
       maskMove1312)]⟩,
     ⟨(blockIndex 37), (blockIndex 292), mark37, mark292, template199, [
       (EN.Certificate.SharedKeys.v21365, maskMove548), (EN.Certificate.SharedKeys.v21515,
       maskMove1312)]⟩,
     ⟨(blockIndex 37), (blockIndex 293), mark37, mark293, template199, [
       (EN.Certificate.SharedKeys.v21366, maskMove549), (EN.Certificate.SharedKeys.v21516,
       maskMove1314)]⟩,
     ⟨(blockIndex 37), (blockIndex 294), mark37, mark294, template199, [
       (EN.Certificate.SharedKeys.v21371, maskMove548), (EN.Certificate.SharedKeys.v21519,
       maskMove1312)]⟩,
     ⟨(blockIndex 37), (blockIndex 295), mark37, mark295, template199, [
       (EN.Certificate.SharedKeys.v21359, maskMove550), (EN.Certificate.SharedKeys.v21501,
       maskMove1312)]⟩,
     ⟨(blockIndex 37), (blockIndex 296), mark37, mark296, template199, [
       (EN.Certificate.SharedKeys.v21378, maskMove548), (EN.Certificate.SharedKeys.v21520,
       maskMove1312)]⟩,
     ⟨(blockIndex 37), (blockIndex 297), mark37, mark297, template199, [
       (EN.Certificate.SharedKeys.v21379, maskMove548), (EN.Certificate.SharedKeys.v21521,
       maskMove1312)]⟩,
     ⟨(blockIndex 37), (blockIndex 298), mark37, mark298, template199, [
       (EN.Certificate.SharedKeys.v21376, maskMove548), (EN.Certificate.SharedKeys.v21508,
       maskMove1316)]⟩,
     ⟨(blockIndex 37), (blockIndex 299), mark37, mark299, template199, [
       (EN.Certificate.SharedKeys.v21381, maskMove548), (EN.Certificate.SharedKeys.v21515,
       maskMove1316)]⟩,
     ⟨(blockIndex 37), (blockIndex 300), mark37, mark300, template199, [
       (EN.Certificate.SharedKeys.v21382, maskMove548), (EN.Certificate.SharedKeys.v21516,
       maskMove1318)]⟩,
     ⟨(blockIndex 37), (blockIndex 301), mark37, mark301, template199, [
       (EN.Certificate.SharedKeys.v21383, maskMove548), (EN.Certificate.SharedKeys.v21519,
       maskMove1316)]⟩,
     ⟨(blockIndex 39), (blockIndex 39), mark39, mark39, template177, [
       (EN.Certificate.SharedKeys.v16129, maskMove108), (EN.Certificate.SharedKeys.v17445,
       maskMove863)]⟩,
     ⟨(blockIndex 39), (blockIndex 40), mark39, mark40, template178, [
       (EN.Certificate.SharedKeys.v04390, maskMove15)]⟩,
     ⟨(blockIndex 39), (blockIndex 41), mark39, mark41, template179, [
       (EN.Certificate.SharedKeys.v17085, maskMove118), (EN.Certificate.SharedKeys.v19229,
       maskMove870)]⟩,
     ⟨(blockIndex 39), (blockIndex 42), mark39, mark42, template178, [
       (EN.Certificate.SharedKeys.v04422, maskMove11)]⟩,
     ⟨(blockIndex 39), (blockIndex 43), mark39, mark43, template179, [
       (EN.Certificate.SharedKeys.v17091, maskMove118), (EN.Certificate.SharedKeys.v19237,
       maskMove869)]⟩,
     ⟨(blockIndex 39), (blockIndex 44), mark39, mark44, template178, [
       (EN.Certificate.SharedKeys.v04420, maskMove14)]⟩,
     ⟨(blockIndex 39), (blockIndex 45), mark39, mark45, template179, [
       (EN.Certificate.SharedKeys.v17098, maskMove117), (EN.Certificate.SharedKeys.v19243,
       maskMove870)]⟩,
     ⟨(blockIndex 39), (blockIndex 46), mark39, mark46, template178, [
       (EN.Certificate.SharedKeys.v04432, maskMove15)]⟩,
     ⟨(blockIndex 39), (blockIndex 47), mark39, mark47, template179, [
       (EN.Certificate.SharedKeys.v17102, maskMove118), (EN.Certificate.SharedKeys.v19247,
       maskMove870)]⟩,
     ⟨(blockIndex 39), (blockIndex 48), mark39, mark48, template178, [
       (EN.Certificate.SharedKeys.v04445, maskMove13)]⟩,
     ⟨(blockIndex 39), (blockIndex 49), mark39, mark49, template179, [
       (EN.Certificate.SharedKeys.v17105, maskMove118), (EN.Certificate.SharedKeys.v19251,
       maskMove869)]⟩,
     ⟨(blockIndex 39), (blockIndex 50), mark39, mark50, template178, [
       (EN.Certificate.SharedKeys.v04444, maskMove15)]⟩,
     ⟨(blockIndex 39), (blockIndex 51), mark39, mark51, template179, [
       (EN.Certificate.SharedKeys.v17108, maskMove117), (EN.Certificate.SharedKeys.v19252,
       maskMove870)]⟩,
     ⟨(blockIndex 39), (blockIndex 52), mark39, mark52, template179, [
       (EN.Certificate.SharedKeys.v17109, maskMove118), (EN.Certificate.SharedKeys.v19254,
       maskMove870)]⟩,
     ⟨(blockIndex 39), (blockIndex 53), mark39, mark53, template180, [
       (EN.Certificate.SharedKeys.v17203, maskMove121), (EN.Certificate.SharedKeys.v19298,
       maskMove873)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5920
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5952


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 54), mark39, mark54, template180, [
      (EN.Certificate.SharedKeys.v17210, maskMove121), (EN.Certificate.SharedKeys.v19313,
      maskMove872)]⟩,
     ⟨(blockIndex 39), (blockIndex 55), mark39, mark55, template180, [
       (EN.Certificate.SharedKeys.v17223, maskMove120), (EN.Certificate.SharedKeys.v19319,
       maskMove873)]⟩,
     ⟨(blockIndex 39), (blockIndex 56), mark39, mark56, template180, [
       (EN.Certificate.SharedKeys.v17227, maskMove121), (EN.Certificate.SharedKeys.v19323,
       maskMove873)]⟩,
     ⟨(blockIndex 39), (blockIndex 57), mark39, mark57, template180, [
       (EN.Certificate.SharedKeys.v17216, maskMove121), (EN.Certificate.SharedKeys.v19305,
       maskMove873)]⟩,
     ⟨(blockIndex 39), (blockIndex 58), mark39, mark58, template180, [
       (EN.Certificate.SharedKeys.v17230, maskMove121), (EN.Certificate.SharedKeys.v19327,
       maskMove872)]⟩,
     ⟨(blockIndex 39), (blockIndex 59), mark39, mark59, template180, [
       (EN.Certificate.SharedKeys.v17233, maskMove120), (EN.Certificate.SharedKeys.v19328,
       maskMove873)]⟩,
     ⟨(blockIndex 39), (blockIndex 60), mark39, mark60, template180, [
       (EN.Certificate.SharedKeys.v17234, maskMove121), (EN.Certificate.SharedKeys.v19330,
       maskMove873)]⟩,
     ⟨(blockIndex 39), (blockIndex 61), mark39, mark61, template181, [
       (EN.Certificate.SharedKeys.v17358, maskMove130), (EN.Certificate.SharedKeys.v19765,
       maskMove879)]⟩,
     ⟨(blockIndex 39), (blockIndex 62), mark39, mark62, template181, [
       (EN.Certificate.SharedKeys.v17365, maskMove130), (EN.Certificate.SharedKeys.v19774,
       maskMove878)]⟩,
     ⟨(blockIndex 39), (blockIndex 63), mark39, mark63, template181, [
       (EN.Certificate.SharedKeys.v17373, maskMove129), (EN.Certificate.SharedKeys.v19781,
       maskMove879)]⟩,
     ⟨(blockIndex 39), (blockIndex 64), mark39, mark64, template181, [
       (EN.Certificate.SharedKeys.v17378, maskMove130), (EN.Certificate.SharedKeys.v19786,
       maskMove879)]⟩,
     ⟨(blockIndex 39), (blockIndex 65), mark39, mark65, template181, [
       (EN.Certificate.SharedKeys.v17382, maskMove130), (EN.Certificate.SharedKeys.v19794,
       maskMove878)]⟩,
     ⟨(blockIndex 39), (blockIndex 66), mark39, mark66, template181, [
       (EN.Certificate.SharedKeys.v17388, maskMove129), (EN.Certificate.SharedKeys.v19795,
       maskMove879)]⟩,
     ⟨(blockIndex 39), (blockIndex 67), mark39, mark67, template181, [
       (EN.Certificate.SharedKeys.v17385, maskMove130), (EN.Certificate.SharedKeys.v19790,
       maskMove879)]⟩,
     ⟨(blockIndex 39), (blockIndex 68), mark39, mark68, template181, [
       (EN.Certificate.SharedKeys.v17389, maskMove130), (EN.Certificate.SharedKeys.v19797,
       maskMove879)]⟩,
     ⟨(blockIndex 39), (blockIndex 69), mark39, mark69, template182, [
       (EN.Certificate.SharedKeys.v17423, maskMove136), (EN.Certificate.SharedKeys.v19850,
       maskMove882)]⟩,
     ⟨(blockIndex 39), (blockIndex 70), mark39, mark70, template182, [
       (EN.Certificate.SharedKeys.v17431, maskMove136), (EN.Certificate.SharedKeys.v19867,
       maskMove881)]⟩,
     ⟨(blockIndex 39), (blockIndex 71), mark39, mark71, template182, [
       (EN.Certificate.SharedKeys.v17438, maskMove135), (EN.Certificate.SharedKeys.v19874,
       maskMove882)]⟩,
     ⟨(blockIndex 39), (blockIndex 72), mark39, mark72, template182, [
       (EN.Certificate.SharedKeys.v17442, maskMove136), (EN.Certificate.SharedKeys.v19879,
       maskMove882)]⟩,
     ⟨(blockIndex 39), (blockIndex 73), mark39, mark73, template182, [
       (EN.Certificate.SharedKeys.v17431, maskMove138), (EN.Certificate.SharedKeys.v19858,
       maskMove882)]⟩,
     ⟨(blockIndex 39), (blockIndex 74), mark39, mark74, template182, [
       (EN.Certificate.SharedKeys.v17446, maskMove136), (EN.Certificate.SharedKeys.v19887,
       maskMove881)]⟩,
     ⟨(blockIndex 39), (blockIndex 75), mark39, mark75, template182, [
       (EN.Certificate.SharedKeys.v17449, maskMove135), (EN.Certificate.SharedKeys.v19888,
       maskMove882)]⟩,
     ⟨(blockIndex 39), (blockIndex 76), mark39, mark76, template182, [
       (EN.Certificate.SharedKeys.v17446, maskMove138), (EN.Certificate.SharedKeys.v19883,
       maskMove882)]⟩,
     ⟨(blockIndex 39), (blockIndex 77), mark39, mark77, template182, [
       (EN.Certificate.SharedKeys.v17450, maskMove136), (EN.Certificate.SharedKeys.v19890,
       maskMove882)]⟩,
     ⟨(blockIndex 39), (blockIndex 116), mark39, mark116, template183, [
       (EN.Certificate.SharedKeys.v19230, maskMove211), (EN.Certificate.SharedKeys.v20896,
       maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 117), mark39, mark117, template183, [
       (EN.Certificate.SharedKeys.v19238, maskMove211), (EN.Certificate.SharedKeys.v20902,
       maskMove948)]⟩,
     ⟨(blockIndex 39), (blockIndex 119), mark39, mark119, template183, [
       (EN.Certificate.SharedKeys.v19248, maskMove211), (EN.Certificate.SharedKeys.v20906,
       maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 120), mark39, mark120, template183, [
       (EN.Certificate.SharedKeys.v19252, maskMove211), (EN.Certificate.SharedKeys.v20909,
       maskMove948)]⟩,
     ⟨(blockIndex 39), (blockIndex 122), mark39, mark122, template183, [
       (EN.Certificate.SharedKeys.v19256, maskMove211), (EN.Certificate.SharedKeys.v20911,
       maskMove950)]⟩,
     ⟨(blockIndex 39), (blockIndex 124), mark39, mark124, template184, [
       (EN.Certificate.SharedKeys.v19299, maskMove215), (EN.Certificate.SharedKeys.v20918,
       maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 125), mark39, mark125, template184, [
       (EN.Certificate.SharedKeys.v19314, maskMove215), (EN.Certificate.SharedKeys.v20924,
       maskMove955)]⟩,
     ⟨(blockIndex 39), (blockIndex 127), mark39, mark127, template184, [
       (EN.Certificate.SharedKeys.v19324, maskMove215), (EN.Certificate.SharedKeys.v20926,
       maskMove957)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5952
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives5984


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 128), mark39, mark128, template184, [
      (EN.Certificate.SharedKeys.v19306, maskMove215), (EN.Certificate.SharedKeys.v20919,
      maskMove959)]⟩,
     ⟨(blockIndex 39), (blockIndex 129), mark39, mark129, template184, [
       (EN.Certificate.SharedKeys.v19328, maskMove215), (EN.Certificate.SharedKeys.v20928,
       maskMove955)]⟩,
     ⟨(blockIndex 39), (blockIndex 131), mark39, mark131, template184, [
       (EN.Certificate.SharedKeys.v19332, maskMove215), (EN.Certificate.SharedKeys.v20930,
       maskMove957)]⟩,
     ⟨(blockIndex 39), (blockIndex 133), mark39, mark133, template185, [
       (EN.Certificate.SharedKeys.v19766, maskMove227), (EN.Certificate.SharedKeys.v21045,
       maskMove969)]⟩,
     ⟨(blockIndex 39), (blockIndex 134), mark39, mark134, template185, [
       (EN.Certificate.SharedKeys.v19775, maskMove227), (EN.Certificate.SharedKeys.v21052,
       maskMove967)]⟩,
     ⟨(blockIndex 39), (blockIndex 136), mark39, mark136, template185, [
       (EN.Certificate.SharedKeys.v19787, maskMove227), (EN.Certificate.SharedKeys.v21057,
       maskMove969)]⟩,
     ⟨(blockIndex 39), (blockIndex 137), mark39, mark137, template185, [
       (EN.Certificate.SharedKeys.v19795, maskMove227), (EN.Certificate.SharedKeys.v21063,
       maskMove967)]⟩,
     ⟨(blockIndex 39), (blockIndex 139), mark39, mark139, template185, [
       (EN.Certificate.SharedKeys.v19791, maskMove227), (EN.Certificate.SharedKeys.v21060,
       maskMove969)]⟩,
     ⟨(blockIndex 39), (blockIndex 140), mark39, mark140, template185, [
       (EN.Certificate.SharedKeys.v19799, maskMove227), (EN.Certificate.SharedKeys.v21065,
       maskMove969)]⟩,
     ⟨(blockIndex 39), (blockIndex 142), mark39, mark142, template186, [
       (EN.Certificate.SharedKeys.v19851, maskMove232), (EN.Certificate.SharedKeys.v21073,
       maskMove976)]⟩,
     ⟨(blockIndex 39), (blockIndex 143), mark39, mark143, template186, [
       (EN.Certificate.SharedKeys.v19868, maskMove232), (EN.Certificate.SharedKeys.v21080,
       maskMove974)]⟩,
     ⟨(blockIndex 39), (blockIndex 145), mark39, mark145, template186, [
       (EN.Certificate.SharedKeys.v19880, maskMove232), (EN.Certificate.SharedKeys.v21083,
       maskMove976)]⟩,
     ⟨(blockIndex 39), (blockIndex 146), mark39, mark146, template186, [
       (EN.Certificate.SharedKeys.v19859, maskMove232), (EN.Certificate.SharedKeys.v21074,
       maskMove978)]⟩,
     ⟨(blockIndex 39), (blockIndex 147), mark39, mark147, template186, [
       (EN.Certificate.SharedKeys.v19888, maskMove232), (EN.Certificate.SharedKeys.v21087,
       maskMove974)]⟩,
     ⟨(blockIndex 39), (blockIndex 149), mark39, mark149, template186, [
       (EN.Certificate.SharedKeys.v19884, maskMove232), (EN.Certificate.SharedKeys.v21085,
       maskMove976)]⟩,
     ⟨(blockIndex 39), (blockIndex 150), mark39, mark150, template186, [
       (EN.Certificate.SharedKeys.v19892, maskMove232), (EN.Certificate.SharedKeys.v21089,
       maskMove976)]⟩,
     ⟨(blockIndex 39), (blockIndex 152), mark39, mark152, template187, [
       (EN.Certificate.SharedKeys.v04389, maskMove13)]⟩,
     ⟨(blockIndex 39), (blockIndex 153), mark39, mark153, template188, [
       (EN.Certificate.SharedKeys.v17468, maskMove301), (EN.Certificate.SharedKeys.v20240,
       maskMove1057)]⟩,
     ⟨(blockIndex 39), (blockIndex 154), mark39, mark154, template187, [
       (EN.Certificate.SharedKeys.v04419, maskMove11)]⟩,
     ⟨(blockIndex 39), (blockIndex 155), mark39, mark155, template188, [
       (EN.Certificate.SharedKeys.v17477, maskMove299), (EN.Certificate.SharedKeys.v20259,
       maskMove1057)]⟩,
     ⟨(blockIndex 39), (blockIndex 158), mark39, mark158, template187, [
       (EN.Certificate.SharedKeys.v04431, maskMove13)]⟩,
     ⟨(blockIndex 39), (blockIndex 159), mark39, mark159, template188, [
       (EN.Certificate.SharedKeys.v17472, maskMove301), (EN.Certificate.SharedKeys.v20253,
       maskMove1057)]⟩,
     ⟨(blockIndex 39), (blockIndex 160), mark39, mark160, template187, [
       (EN.Certificate.SharedKeys.v04443, maskMove11)]⟩,
     ⟨(blockIndex 39), (blockIndex 161), mark39, mark161, template188, [
       (EN.Certificate.SharedKeys.v17480, maskMove299), (EN.Certificate.SharedKeys.v20265,
       maskMove1057)]⟩,
     ⟨(blockIndex 39), (blockIndex 164), mark39, mark164, template188, [
       (EN.Certificate.SharedKeys.v17481, maskMove301), (EN.Certificate.SharedKeys.v20267,
       maskMove1057)]⟩,
     ⟨(blockIndex 39), (blockIndex 165), mark39, mark165, template189, [
       (EN.Certificate.SharedKeys.v17500, maskMove309), (EN.Certificate.SharedKeys.v20319,
       maskMove1061)]⟩,
     ⟨(blockIndex 39), (blockIndex 166), mark39, mark166, template189, [
       (EN.Certificate.SharedKeys.v17510, maskMove307), (EN.Certificate.SharedKeys.v20346,
       maskMove1061)]⟩,
     ⟨(blockIndex 39), (blockIndex 168), mark39, mark168, template189, [
       (EN.Certificate.SharedKeys.v17505, maskMove309), (EN.Certificate.SharedKeys.v20340,
       maskMove1061)]⟩,
     ⟨(blockIndex 39), (blockIndex 169), mark39, mark169, template189, [
       (EN.Certificate.SharedKeys.v17505, maskMove310), (EN.Certificate.SharedKeys.v20327,
       maskMove1061)]⟩,
     ⟨(blockIndex 39), (blockIndex 170), mark39, mark170, template189, [
       (EN.Certificate.SharedKeys.v17513, maskMove307), (EN.Certificate.SharedKeys.v20352,
       maskMove1061)]⟩,
     ⟨(blockIndex 39), (blockIndex 172), mark39, mark172, template189, [
       (EN.Certificate.SharedKeys.v17514, maskMove309), (EN.Certificate.SharedKeys.v20354,
       maskMove1061)]⟩,
     ⟨(blockIndex 39), (blockIndex 173), mark39, mark173, template190, [
       (EN.Certificate.SharedKeys.v17555, maskMove323), (EN.Certificate.SharedKeys.v20507,
       maskMove1073)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives5984
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6016


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 174), mark39, mark174, template190, [
      (EN.Certificate.SharedKeys.v17565, maskMove318), (EN.Certificate.SharedKeys.v20529,
      maskMove1073)]⟩,
     ⟨(blockIndex 39), (blockIndex 176), mark39, mark176, template190, [
       (EN.Certificate.SharedKeys.v17560, maskMove320), (EN.Certificate.SharedKeys.v20522,
       maskMove1073)]⟩,
     ⟨(blockIndex 39), (blockIndex 177), mark39, mark177, template190, [
       (EN.Certificate.SharedKeys.v17563, maskMove322), (EN.Certificate.SharedKeys.v20540,
       maskMove1073)]⟩,
     ⟨(blockIndex 39), (blockIndex 179), mark39, mark179, template190, [
       (EN.Certificate.SharedKeys.v17558, maskMove323), (EN.Certificate.SharedKeys.v20535,
       maskMove1073)]⟩,
     ⟨(blockIndex 39), (blockIndex 180), mark39, mark180, template190, [
       (EN.Certificate.SharedKeys.v17566, maskMove323), (EN.Certificate.SharedKeys.v20542,
       maskMove1073)]⟩,
     ⟨(blockIndex 39), (blockIndex 181), mark39, mark181, template191, [
       (EN.Certificate.SharedKeys.v17597, maskMove329), (EN.Certificate.SharedKeys.v20604,
       maskMove1078)]⟩,
     ⟨(blockIndex 39), (blockIndex 182), mark39, mark182, template191, [
       (EN.Certificate.SharedKeys.v17614, maskMove327), (EN.Certificate.SharedKeys.v20635,
       maskMove1078)]⟩,
     ⟨(blockIndex 39), (blockIndex 184), mark39, mark184, template191, [
       (EN.Certificate.SharedKeys.v17608, maskMove329), (EN.Certificate.SharedKeys.v20628,
       maskMove1078)]⟩,
     ⟨(blockIndex 39), (blockIndex 185), mark39, mark185, template191, [
       (EN.Certificate.SharedKeys.v17603, maskMove329), (EN.Certificate.SharedKeys.v20613,
       maskMove1078)]⟩,
     ⟨(blockIndex 39), (blockIndex 186), mark39, mark186, template191, [
       (EN.Certificate.SharedKeys.v17620, maskMove327), (EN.Certificate.SharedKeys.v20646,
       maskMove1078)]⟩,
     ⟨(blockIndex 39), (blockIndex 188), mark39, mark188, template191, [
       (EN.Certificate.SharedKeys.v17617, maskMove329), (EN.Certificate.SharedKeys.v20641,
       maskMove1078)]⟩,
     ⟨(blockIndex 39), (blockIndex 189), mark39, mark189, template191, [
       (EN.Certificate.SharedKeys.v17621, maskMove329), (EN.Certificate.SharedKeys.v20648,
       maskMove1078)]⟩,
     ⟨(blockIndex 39), (blockIndex 190), mark39, mark190, template192, [
       (EN.Certificate.SharedKeys.v20241, maskMove368), (EN.Certificate.SharedKeys.v21191,
       maskMove1105)]⟩,
     ⟨(blockIndex 39), (blockIndex 191), mark39, mark191, template192, [
       (EN.Certificate.SharedKeys.v20248, maskMove368), (EN.Certificate.SharedKeys.v21200,
       maskMove1104)]⟩,
     ⟨(blockIndex 39), (blockIndex 192), mark39, mark192, template192, [
       (EN.Certificate.SharedKeys.v20261, maskMove367), (EN.Certificate.SharedKeys.v21212,
       maskMove1105)]⟩,
     ⟨(blockIndex 39), (blockIndex 193), mark39, mark193, template192, [
       (EN.Certificate.SharedKeys.v20254, maskMove368), (EN.Certificate.SharedKeys.v21207,
       maskMove1105)]⟩,
     ⟨(blockIndex 39), (blockIndex 194), mark39, mark194, template192, [
       (EN.Certificate.SharedKeys.v20265, maskMove368), (EN.Certificate.SharedKeys.v21217,
       maskMove1104)]⟩,
     ⟨(blockIndex 39), (blockIndex 195), mark39, mark195, template192, [
       (EN.Certificate.SharedKeys.v20269, maskMove367), (EN.Certificate.SharedKeys.v21218,
       maskMove1105)]⟩,
     ⟨(blockIndex 39), (blockIndex 196), mark39, mark196, template192, [
       (EN.Certificate.SharedKeys.v20270, maskMove368), (EN.Certificate.SharedKeys.v21220,
       maskMove1105)]⟩,
     ⟨(blockIndex 39), (blockIndex 197), mark39, mark197, template192, [
       (EN.Certificate.SharedKeys.v20271, maskMove368), (EN.Certificate.SharedKeys.v21221,
       maskMove1105)]⟩,
     ⟨(blockIndex 39), (blockIndex 198), mark39, mark198, template193, [
       (EN.Certificate.SharedKeys.v20320, maskMove371), (EN.Certificate.SharedKeys.v21234,
       maskMove1109)]⟩,
     ⟨(blockIndex 39), (blockIndex 199), mark39, mark199, template193, [
       (EN.Certificate.SharedKeys.v20335, maskMove371), (EN.Certificate.SharedKeys.v21242,
       maskMove1108)]⟩,
     ⟨(blockIndex 39), (blockIndex 200), mark39, mark200, template193, [
       (EN.Certificate.SharedKeys.v20348, maskMove370), (EN.Certificate.SharedKeys.v21248,
       maskMove1111)]⟩,
     ⟨(blockIndex 39), (blockIndex 201), mark39, mark201, template193, [
       (EN.Certificate.SharedKeys.v20341, maskMove371), (EN.Certificate.SharedKeys.v21246,
       maskMove1109)]⟩,
     ⟨(blockIndex 39), (blockIndex 202), mark39, mark202, template193, [
       (EN.Certificate.SharedKeys.v20328, maskMove371), (EN.Certificate.SharedKeys.v21236,
       maskMove1111)]⟩,
     ⟨(blockIndex 39), (blockIndex 203), mark39, mark203, template193, [
       (EN.Certificate.SharedKeys.v20352, maskMove371), (EN.Certificate.SharedKeys.v21251,
       maskMove1108)]⟩,
     ⟨(blockIndex 39), (blockIndex 204), mark39, mark204, template193, [
       (EN.Certificate.SharedKeys.v20356, maskMove370), (EN.Certificate.SharedKeys.v21252,
       maskMove1109)]⟩,
     ⟨(blockIndex 39), (blockIndex 205), mark39, mark205, template193, [
       (EN.Certificate.SharedKeys.v20357, maskMove371), (EN.Certificate.SharedKeys.v21254,
       maskMove1109)]⟩,
     ⟨(blockIndex 39), (blockIndex 206), mark39, mark206, template193, [
       (EN.Certificate.SharedKeys.v20358, maskMove371), (EN.Certificate.SharedKeys.v21255,
       maskMove1109)]⟩,
     ⟨(blockIndex 39), (blockIndex 207), mark39, mark207, template194, [
       (EN.Certificate.SharedKeys.v20508, maskMove377), (EN.Certificate.SharedKeys.v21305,
       maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 208), mark39, mark208, template194, [
       (EN.Certificate.SharedKeys.v20516, maskMove377), (EN.Certificate.SharedKeys.v21315,
       maskMove1118)]⟩,
     ⟨(blockIndex 39), (blockIndex 209), mark39, mark209, template194, [
       (EN.Certificate.SharedKeys.v20531, maskMove376), (EN.Certificate.SharedKeys.v21329,
       maskMove1119)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6016
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0078 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6048


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 210), mark39, mark210, template194, [
      (EN.Certificate.SharedKeys.v20523, maskMove377), (EN.Certificate.SharedKeys.v21323,
      maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 211), mark39, mark211, template194, [
       (EN.Certificate.SharedKeys.v20540, maskMove377), (EN.Certificate.SharedKeys.v21339,
       maskMove1118)]⟩,
     ⟨(blockIndex 39), (blockIndex 212), mark39, mark212, template194, [
       (EN.Certificate.SharedKeys.v20544, maskMove376), (EN.Certificate.SharedKeys.v21340,
       maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 213), mark39, mark213, template194, [
       (EN.Certificate.SharedKeys.v20536, maskMove377), (EN.Certificate.SharedKeys.v21334,
       maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 214), mark39, mark214, template194, [
       (EN.Certificate.SharedKeys.v20545, maskMove377), (EN.Certificate.SharedKeys.v21342,
       maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 215), mark39, mark215, template194, [
       (EN.Certificate.SharedKeys.v20546, maskMove377), (EN.Certificate.SharedKeys.v21343,
       maskMove1119)]⟩,
     ⟨(blockIndex 39), (blockIndex 216), mark39, mark216, template195, [
       (EN.Certificate.SharedKeys.v20605, maskMove380), (EN.Certificate.SharedKeys.v21357,
       maskMove1127)]⟩,
     ⟨(blockIndex 39), (blockIndex 217), mark39, mark217, template195, [
       (EN.Certificate.SharedKeys.v20622, maskMove380), (EN.Certificate.SharedKeys.v21366,
       maskMove1126)]⟩,
     ⟨(blockIndex 39), (blockIndex 218), mark39, mark218, template195, [
       (EN.Certificate.SharedKeys.v20637, maskMove379), (EN.Certificate.SharedKeys.v21373,
       maskMove1129)]⟩,
     ⟨(blockIndex 39), (blockIndex 219), mark39, mark219, template195, [
       (EN.Certificate.SharedKeys.v20629, maskMove380), (EN.Certificate.SharedKeys.v21371,
       maskMove1127)]⟩,
     ⟨(blockIndex 39), (blockIndex 220), mark39, mark220, template195, [
       (EN.Certificate.SharedKeys.v20614, maskMove380), (EN.Certificate.SharedKeys.v21359,
       maskMove1129)]⟩,
     ⟨(blockIndex 39), (blockIndex 221), mark39, mark221, template195, [
       (EN.Certificate.SharedKeys.v20646, maskMove380), (EN.Certificate.SharedKeys.v21379,
       maskMove1126)]⟩,
     ⟨(blockIndex 39), (blockIndex 222), mark39, mark222, template195, [
       (EN.Certificate.SharedKeys.v20650, maskMove379), (EN.Certificate.SharedKeys.v21380,
       maskMove1127)]⟩,
     ⟨(blockIndex 39), (blockIndex 223), mark39, mark223, template195, [
       (EN.Certificate.SharedKeys.v20642, maskMove380), (EN.Certificate.SharedKeys.v21376,
       maskMove1127)]⟩,
     ⟨(blockIndex 39), (blockIndex 224), mark39, mark224, template195, [
       (EN.Certificate.SharedKeys.v20651, maskMove380), (EN.Certificate.SharedKeys.v21382,
       maskMove1127)]⟩,
     ⟨(blockIndex 39), (blockIndex 225), mark39, mark225, template195, [
       (EN.Certificate.SharedKeys.v20652, maskMove380), (EN.Certificate.SharedKeys.v21383,
       maskMove1127)]⟩,
     ⟨(blockIndex 39), (blockIndex 262), mark39, mark262, template196, [
       (EN.Certificate.SharedKeys.v21192, maskMove529), (EN.Certificate.SharedKeys.v21421,
       maskMove1279)]⟩,
     ⟨(blockIndex 39), (blockIndex 263), mark39, mark263, template196, [
       (EN.Certificate.SharedKeys.v21201, maskMove529), (EN.Certificate.SharedKeys.v21429,
       maskMove1277)]⟩,
     ⟨(blockIndex 39), (blockIndex 265), mark39, mark265, template196, [
       (EN.Certificate.SharedKeys.v21208, maskMove529), (EN.Certificate.SharedKeys.v21433,
       maskMove1279)]⟩,
     ⟨(blockIndex 39), (blockIndex 266), mark39, mark266, template196, [
       (EN.Certificate.SharedKeys.v21218, maskMove529), (EN.Certificate.SharedKeys.v21442,
       maskMove1277)]⟩,
     ⟨(blockIndex 39), (blockIndex 268), mark39, mark268, template196, [
       (EN.Certificate.SharedKeys.v21223, maskMove529), (EN.Certificate.SharedKeys.v21438,
       maskMove1277)]⟩,
     ⟨(blockIndex 39), (blockIndex 270), mark39, mark270, template196, [
       (EN.Certificate.SharedKeys.v21224, maskMove529), (EN.Certificate.SharedKeys.v21440,
       maskMove1279)]⟩,
     ⟨(blockIndex 39), (blockIndex 271), mark39, mark271, template197, [
       (EN.Certificate.SharedKeys.v21235, maskMove533), (EN.Certificate.SharedKeys.v21455,
       maskMove1285)]⟩,
     ⟨(blockIndex 39), (blockIndex 272), mark39, mark272, template197, [
       (EN.Certificate.SharedKeys.v21243, maskMove533), (EN.Certificate.SharedKeys.v21463,
       maskMove1283)]⟩,
     ⟨(blockIndex 39), (blockIndex 274), mark39, mark274, template197, [
       (EN.Certificate.SharedKeys.v21247, maskMove533), (EN.Certificate.SharedKeys.v21467,
       maskMove1285)]⟩,
     ⟨(blockIndex 39), (blockIndex 275), mark39, mark275, template197, [
       (EN.Certificate.SharedKeys.v21237, maskMove535), (EN.Certificate.SharedKeys.v21449,
       maskMove1285)]⟩,
     ⟨(blockIndex 39), (blockIndex 276), mark39, mark276, template197, [
       (EN.Certificate.SharedKeys.v21252, maskMove533), (EN.Certificate.SharedKeys.v21476,
       maskMove1283)]⟩,
     ⟨(blockIndex 39), (blockIndex 278), mark39, mark278, template197, [
       (EN.Certificate.SharedKeys.v21255, maskMove535), (EN.Certificate.SharedKeys.v21472,
       maskMove1283)]⟩,
     ⟨(blockIndex 39), (blockIndex 280), mark39, mark280, template197, [
       (EN.Certificate.SharedKeys.v21257, maskMove533), (EN.Certificate.SharedKeys.v21474,
       maskMove1285)]⟩,
     ⟨(blockIndex 39), (blockIndex 281), mark39, mark281, template198, [
       (EN.Certificate.SharedKeys.v21306, maskMove543), (EN.Certificate.SharedKeys.v21483,
       maskMove1303)]⟩,
     ⟨(blockIndex 39), (blockIndex 282), mark39, mark282, template198, [
       (EN.Certificate.SharedKeys.v21316, maskMove543), (EN.Certificate.SharedKeys.v21491,
       maskMove1301)]⟩,
     ⟨(blockIndex 39), (blockIndex 284), mark39, mark284, template198, [
       (EN.Certificate.SharedKeys.v21324, maskMove543), (EN.Certificate.SharedKeys.v21494,
       maskMove1303)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6048
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6080


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 285), mark39, mark285, template198, [
      (EN.Certificate.SharedKeys.v21340, maskMove543), (EN.Certificate.SharedKeys.v21496,
      maskMove1301)]⟩,
     ⟨(blockIndex 39), (blockIndex 287), mark39, mark287, template198, [
       (EN.Certificate.SharedKeys.v21335, maskMove543), (EN.Certificate.SharedKeys.v21483,
       maskMove1307)]⟩,
     ⟨(blockIndex 39), (blockIndex 288), mark39, mark288, template198, [
       (EN.Certificate.SharedKeys.v21345, maskMove543), (EN.Certificate.SharedKeys.v21491,
       maskMove1305)]⟩,
     ⟨(blockIndex 39), (blockIndex 290), mark39, mark290, template198, [
       (EN.Certificate.SharedKeys.v21346, maskMove543), (EN.Certificate.SharedKeys.v21494,
       maskMove1307)]⟩,
     ⟨(blockIndex 39), (blockIndex 291), mark39, mark291, template199, [
       (EN.Certificate.SharedKeys.v21358, maskMove548), (EN.Certificate.SharedKeys.v21508,
       maskMove1315)]⟩,
     ⟨(blockIndex 39), (blockIndex 292), mark39, mark292, template199, [
       (EN.Certificate.SharedKeys.v21367, maskMove548), (EN.Certificate.SharedKeys.v21516,
       maskMove1313)]⟩,
     ⟨(blockIndex 39), (blockIndex 294), mark39, mark294, template199, [
       (EN.Certificate.SharedKeys.v21372, maskMove548), (EN.Certificate.SharedKeys.v21519,
       maskMove1315)]⟩,
     ⟨(blockIndex 39), (blockIndex 295), mark39, mark295, template199, [
       (EN.Certificate.SharedKeys.v21360, maskMove550), (EN.Certificate.SharedKeys.v21501,
       maskMove1315)]⟩,
     ⟨(blockIndex 39), (blockIndex 296), mark39, mark296, template199, [
       (EN.Certificate.SharedKeys.v21380, maskMove548), (EN.Certificate.SharedKeys.v21521,
       maskMove1313)]⟩,
     ⟨(blockIndex 39), (blockIndex 298), mark39, mark298, template199, [
       (EN.Certificate.SharedKeys.v21377, maskMove548), (EN.Certificate.SharedKeys.v21508,
       maskMove1319)]⟩,
     ⟨(blockIndex 39), (blockIndex 299), mark39, mark299, template199, [
       (EN.Certificate.SharedKeys.v21383, maskMove550), (EN.Certificate.SharedKeys.v21516,
       maskMove1317)]⟩,
     ⟨(blockIndex 39), (blockIndex 301), mark39, mark301, template199, [
       (EN.Certificate.SharedKeys.v21385, maskMove548), (EN.Certificate.SharedKeys.v21519,
       maskMove1319)]⟩,
     ⟨(blockIndex 40), (blockIndex 40), mark40, mark40, template209, [
       (EN.Certificate.SharedKeys.v01451, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 41), mark40, mark41, template210, [
       (EN.Certificate.SharedKeys.v05267, maskMove16)]⟩,
     ⟨(blockIndex 40), (blockIndex 42), mark40, mark42, template209, [
       (EN.Certificate.SharedKeys.v01471, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 43), mark40, mark43, template210, [
       (EN.Certificate.SharedKeys.v05225, maskMove16)]⟩,
     ⟨(blockIndex 40), (blockIndex 44), mark40, mark44, template209, [
       (EN.Certificate.SharedKeys.v01467, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 45), mark40, mark45, template210, [
       (EN.Certificate.SharedKeys.v05274, maskMove16)]⟩,
     ⟨(blockIndex 40), (blockIndex 46), mark40, mark46, template209, [
       (EN.Certificate.SharedKeys.v01488, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 47), mark40, mark47, template210, [
       (EN.Certificate.SharedKeys.v05281, maskMove16)]⟩,
     ⟨(blockIndex 40), (blockIndex 48), mark40, mark48, template209, [
       (EN.Certificate.SharedKeys.v01508, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 49), mark40, mark49, template210, [
       (EN.Certificate.SharedKeys.v05288, maskMove16)]⟩,
     ⟨(blockIndex 40), (blockIndex 50), mark40, mark50, template209, [
       (EN.Certificate.SharedKeys.v01504, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 51), mark40, mark51, template210, [
       (EN.Certificate.SharedKeys.v05302, maskMove16)]⟩,
     ⟨(blockIndex 40), (blockIndex 52), mark40, mark52, template210, [
       (EN.Certificate.SharedKeys.v05295, maskMove16)]⟩,
     ⟨(blockIndex 40), (blockIndex 53), mark40, mark53, template211, [
       (EN.Certificate.SharedKeys.v05690, maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 54), mark40, mark54, template211, [
       (EN.Certificate.SharedKeys.v05696, maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 55), mark40, mark55, template211, [
       (EN.Certificate.SharedKeys.v05709, maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 56), mark40, mark56, template211, [
       (EN.Certificate.SharedKeys.v05716, maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 57), mark40, mark57, template211, [
       (EN.Certificate.SharedKeys.v05702, maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 58), mark40, mark58, template211, [
       (EN.Certificate.SharedKeys.v05723, maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 59), mark40, mark59, template211, [
       (EN.Certificate.SharedKeys.v05730, maskMove17)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6080
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6112


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 60), mark40, mark60, template211, [
      (EN.Certificate.SharedKeys.v05737, maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 61), mark40, mark61, template212, [
       (EN.Certificate.SharedKeys.v06407, maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 62), mark40, mark62, template212, [
       (EN.Certificate.SharedKeys.v06414, maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 63), mark40, mark63, template212, [
       (EN.Certificate.SharedKeys.v06421, maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 64), mark40, mark64, template212, [
       (EN.Certificate.SharedKeys.v06428, maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 65), mark40, mark65, template212, [
       (EN.Certificate.SharedKeys.v06435, maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 66), mark40, mark66, template212, [
       (EN.Certificate.SharedKeys.v06449, maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 67), mark40, mark67, template212, [
       (EN.Certificate.SharedKeys.v06442, maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 68), mark40, mark68, template212, [
       (EN.Certificate.SharedKeys.v06456, maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 69), mark40, mark69, template213, [
       (EN.Certificate.SharedKeys.v06814, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 70), mark40, mark70, template213, [
       (EN.Certificate.SharedKeys.v06821, maskMove20)]⟩,
     ⟨(blockIndex 40), (blockIndex 71), mark40, mark71, template213, [
       (EN.Certificate.SharedKeys.v06827, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 72), mark40, mark72, template213, [
       (EN.Certificate.SharedKeys.v06833, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 73), mark40, mark73, template213, [
       (EN.Certificate.SharedKeys.v06820, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 74), mark40, mark74, template213, [
       (EN.Certificate.SharedKeys.v06840, maskMove20)]⟩,
     ⟨(blockIndex 40), (blockIndex 75), mark40, mark75, template213, [
       (EN.Certificate.SharedKeys.v06846, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 76), mark40, mark76, template213, [
       (EN.Certificate.SharedKeys.v06839, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 77), mark40, mark77, template213, [
       (EN.Certificate.SharedKeys.v06852, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 78), mark40, mark78, template214, [
       (EN.Certificate.SharedKeys.v01452, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 79), mark40, mark79, template215, [
       (EN.Certificate.SharedKeys.v05265, maskMove22)]⟩,
     ⟨(blockIndex 40), (blockIndex 80), mark40, mark80, template214, [
       (EN.Certificate.SharedKeys.v01470, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 81), mark40, mark81, template215, [
       (EN.Certificate.SharedKeys.v05272, maskMove22)]⟩,
     ⟨(blockIndex 40), (blockIndex 82), mark40, mark82, template214, [
       (EN.Certificate.SharedKeys.v01470, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 83), mark40, mark83, template215, [
       (EN.Certificate.SharedKeys.v05223, maskMove22)]⟩,
     ⟨(blockIndex 40), (blockIndex 84), mark40, mark84, template214, [
       (EN.Certificate.SharedKeys.v01489, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 85), mark40, mark85, template215, [
       (EN.Certificate.SharedKeys.v05279, maskMove22)]⟩,
     ⟨(blockIndex 40), (blockIndex 86), mark40, mark86, template214, [
       (EN.Certificate.SharedKeys.v01507, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 87), mark40, mark87, template215, [
       (EN.Certificate.SharedKeys.v05300, maskMove22)]⟩,
     ⟨(blockIndex 40), (blockIndex 88), mark40, mark88, template214, [
       (EN.Certificate.SharedKeys.v01507, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 89), mark40, mark89, template215, [
       (EN.Certificate.SharedKeys.v05286, maskMove22)]⟩,
     ⟨(blockIndex 40), (blockIndex 90), mark40, mark90, template215, [
       (EN.Certificate.SharedKeys.v05293, maskMove22)]⟩,
     ⟨(blockIndex 40), (blockIndex 91), mark40, mark91, template216, [
       (EN.Certificate.SharedKeys.v05688, maskMove23)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6112
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6144


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 92), mark40, mark92, template216, [
      (EN.Certificate.SharedKeys.v05707, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 93), mark40, mark93, template216, [
       (EN.Certificate.SharedKeys.v05695, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 94), mark40, mark94, template216, [
       (EN.Certificate.SharedKeys.v05714, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 95), mark40, mark95, template216, [
       (EN.Certificate.SharedKeys.v05700, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 96), mark40, mark96, template216, [
       (EN.Certificate.SharedKeys.v05728, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 97), mark40, mark97, template216, [
       (EN.Certificate.SharedKeys.v05721, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 98), mark40, mark98, template216, [
       (EN.Certificate.SharedKeys.v05735, maskMove23)]⟩,
     ⟨(blockIndex 40), (blockIndex 99), mark40, mark99, template217, [
       (EN.Certificate.SharedKeys.v06405, maskMove25)]⟩,
     ⟨(blockIndex 40), (blockIndex 100), mark40, mark100, template217, [
       (EN.Certificate.SharedKeys.v06419, maskMove25)]⟩,
     ⟨(blockIndex 40), (blockIndex 101), mark40, mark101, template217, [
       (EN.Certificate.SharedKeys.v06412, maskMove25)]⟩,
     ⟨(blockIndex 40), (blockIndex 102), mark40, mark102, template217, [
       (EN.Certificate.SharedKeys.v06426, maskMove25)]⟩,
     ⟨(blockIndex 40), (blockIndex 103), mark40, mark103, template217, [
       (EN.Certificate.SharedKeys.v06447, maskMove25)]⟩,
     ⟨(blockIndex 40), (blockIndex 104), mark40, mark104, template217, [
       (EN.Certificate.SharedKeys.v06433, maskMove25)]⟩,
     ⟨(blockIndex 40), (blockIndex 105), mark40, mark105, template217, [
       (EN.Certificate.SharedKeys.v06440, maskMove25)]⟩,
     ⟨(blockIndex 40), (blockIndex 106), mark40, mark106, template217, [
       (EN.Certificate.SharedKeys.v06454, maskMove25)]⟩,
     ⟨(blockIndex 40), (blockIndex 107), mark40, mark107, template218, [
       (EN.Certificate.SharedKeys.v06813, maskMove26)]⟩,
     ⟨(blockIndex 40), (blockIndex 108), mark40, mark108, template218, [
       (EN.Certificate.SharedKeys.v06826, maskMove26)]⟩,
     ⟨(blockIndex 40), (blockIndex 109), mark40, mark109, template218, [
       (EN.Certificate.SharedKeys.v06819, maskMove26)]⟩,
     ⟨(blockIndex 40), (blockIndex 110), mark40, mark110, template218, [
       (EN.Certificate.SharedKeys.v06832, maskMove26)]⟩,
     ⟨(blockIndex 40), (blockIndex 111), mark40, mark111, template218, [
       (EN.Certificate.SharedKeys.v06819, maskMove27)]⟩,
     ⟨(blockIndex 40), (blockIndex 112), mark40, mark112, template218, [
       (EN.Certificate.SharedKeys.v06845, maskMove26)]⟩,
     ⟨(blockIndex 40), (blockIndex 113), mark40, mark113, template218, [
       (EN.Certificate.SharedKeys.v06838, maskMove26)]⟩,
     ⟨(blockIndex 40), (blockIndex 114), mark40, mark114, template218, [
       (EN.Certificate.SharedKeys.v06838, maskMove27)]⟩,
     ⟨(blockIndex 40), (blockIndex 115), mark40, mark115, template218, [
       (EN.Certificate.SharedKeys.v06851, maskMove26)]⟩,
     ⟨(blockIndex 40), (blockIndex 116), mark40, mark116, template219, [
       (EN.Certificate.SharedKeys.v08396, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 117), mark40, mark117, template219, [
       (EN.Certificate.SharedKeys.v08355, maskMove28)]⟩,
     ⟨(blockIndex 40), (blockIndex 118), mark40, mark118, template219, [
       (EN.Certificate.SharedKeys.v08354, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 119), mark40, mark119, template219, [
       (EN.Certificate.SharedKeys.v08402, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 120), mark40, mark120, template219, [
       (EN.Certificate.SharedKeys.v08409, maskMove28)]⟩,
     ⟨(blockIndex 40), (blockIndex 121), mark40, mark121, template219, [
       (EN.Certificate.SharedKeys.v08408, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 122), mark40, mark122, template219, [
       (EN.Certificate.SharedKeys.v08416, maskMove28)]⟩,
     ⟨(blockIndex 40), (blockIndex 123), mark40, mark123, template219, [
       (EN.Certificate.SharedKeys.v08415, maskMove29)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6144
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6176


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 124), mark40, mark124, template220, [
      (EN.Certificate.SharedKeys.v08480, maskMove31)]⟩,
     ⟨(blockIndex 40), (blockIndex 125), mark40, mark125, template220, [
       (EN.Certificate.SharedKeys.v08492, maskMove30)]⟩,
     ⟨(blockIndex 40), (blockIndex 126), mark40, mark126, template220, [
       (EN.Certificate.SharedKeys.v08491, maskMove31)]⟩,
     ⟨(blockIndex 40), (blockIndex 127), mark40, mark127, template220, [
       (EN.Certificate.SharedKeys.v08496, maskMove31)]⟩,
     ⟨(blockIndex 40), (blockIndex 128), mark40, mark128, template220, [
       (EN.Certificate.SharedKeys.v08486, maskMove33)]⟩,
     ⟨(blockIndex 40), (blockIndex 129), mark40, mark129, template220, [
       (EN.Certificate.SharedKeys.v08503, maskMove30)]⟩,
     ⟨(blockIndex 40), (blockIndex 130), mark40, mark130, template220, [
       (EN.Certificate.SharedKeys.v08502, maskMove31)]⟩,
     ⟨(blockIndex 40), (blockIndex 131), mark40, mark131, template220, [
       (EN.Certificate.SharedKeys.v08510, maskMove30)]⟩,
     ⟨(blockIndex 40), (blockIndex 132), mark40, mark132, template220, [
       (EN.Certificate.SharedKeys.v08509, maskMove31)]⟩,
     ⟨(blockIndex 40), (blockIndex 133), mark40, mark133, template221, [
       (EN.Certificate.SharedKeys.v09180, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 134), mark40, mark134, template221, [
       (EN.Certificate.SharedKeys.v09187, maskMove38)]⟩,
     ⟨(blockIndex 40), (blockIndex 135), mark40, mark135, template221, [
       (EN.Certificate.SharedKeys.v09186, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 136), mark40, mark136, template221, [
       (EN.Certificate.SharedKeys.v09193, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 137), mark40, mark137, template221, [
       (EN.Certificate.SharedKeys.v09206, maskMove38)]⟩,
     ⟨(blockIndex 40), (blockIndex 138), mark40, mark138, template221, [
       (EN.Certificate.SharedKeys.v09205, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 139), mark40, mark139, template221, [
       (EN.Certificate.SharedKeys.v09199, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 140), mark40, mark140, template221, [
       (EN.Certificate.SharedKeys.v09213, maskMove38)]⟩,
     ⟨(blockIndex 40), (blockIndex 141), mark40, mark141, template221, [
       (EN.Certificate.SharedKeys.v09212, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 142), mark40, mark142, template222, [
       (EN.Certificate.SharedKeys.v09360, maskMove41)]⟩,
     ⟨(blockIndex 40), (blockIndex 143), mark40, mark143, template222, [
       (EN.Certificate.SharedKeys.v09372, maskMove40)]⟩,
     ⟨(blockIndex 40), (blockIndex 144), mark40, mark144, template222, [
       (EN.Certificate.SharedKeys.v09371, maskMove41)]⟩,
     ⟨(blockIndex 40), (blockIndex 145), mark40, mark145, template222, [
       (EN.Certificate.SharedKeys.v09378, maskMove41)]⟩,
     ⟨(blockIndex 40), (blockIndex 146), mark40, mark146, template222, [
       (EN.Certificate.SharedKeys.v09366, maskMove41)]⟩,
     ⟨(blockIndex 40), (blockIndex 147), mark40, mark147, template222, [
       (EN.Certificate.SharedKeys.v09391, maskMove40)]⟩,
     ⟨(blockIndex 40), (blockIndex 148), mark40, mark148, template222, [
       (EN.Certificate.SharedKeys.v09390, maskMove41)]⟩,
     ⟨(blockIndex 40), (blockIndex 149), mark40, mark149, template222, [
       (EN.Certificate.SharedKeys.v09384, maskMove41)]⟩,
     ⟨(blockIndex 40), (blockIndex 150), mark40, mark150, template222, [
       (EN.Certificate.SharedKeys.v09398, maskMove40)]⟩,
     ⟨(blockIndex 40), (blockIndex 151), mark40, mark151, template222, [
       (EN.Certificate.SharedKeys.v09397, maskMove41)]⟩,
     ⟨(blockIndex 40), (blockIndex 152), mark40, mark152, template223, [
       (EN.Certificate.SharedKeys.v01450, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 153), mark40, mark153, template224, [
       (EN.Certificate.SharedKeys.v07098, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 154), mark40, mark154, template223, [
       (EN.Certificate.SharedKeys.v01469, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 155), mark40, mark155, template224, [
       (EN.Certificate.SharedKeys.v07111, maskMove44)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6176
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6208


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 156), mark40, mark156, template223, [
      (EN.Certificate.SharedKeys.v01466, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 157), mark40, mark157, template224, [
       (EN.Certificate.SharedKeys.v07110, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 158), mark40, mark158, template223, [
       (EN.Certificate.SharedKeys.v01487, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 159), mark40, mark159, template224, [
       (EN.Certificate.SharedKeys.v07104, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 160), mark40, mark160, template223, [
       (EN.Certificate.SharedKeys.v01506, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 161), mark40, mark161, template224, [
       (EN.Certificate.SharedKeys.v07118, maskMove44)]⟩,
     ⟨(blockIndex 40), (blockIndex 162), mark40, mark162, template223, [
       (EN.Certificate.SharedKeys.v01503, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 163), mark40, mark163, template224, [
       (EN.Certificate.SharedKeys.v07117, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 164), mark40, mark164, template224, [
       (EN.Certificate.SharedKeys.v07124, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 165), mark40, mark165, template225, [
       (EN.Certificate.SharedKeys.v07298, maskMove48)]⟩,
     ⟨(blockIndex 40), (blockIndex 166), mark40, mark166, template225, [
       (EN.Certificate.SharedKeys.v07310, maskMove46)]⟩,
     ⟨(blockIndex 40), (blockIndex 167), mark40, mark167, template225, [
       (EN.Certificate.SharedKeys.v07309, maskMove48)]⟩,
     ⟨(blockIndex 40), (blockIndex 168), mark40, mark168, template225, [
       (EN.Certificate.SharedKeys.v07303, maskMove48)]⟩,
     ⟨(blockIndex 40), (blockIndex 169), mark40, mark169, template225, [
       (EN.Certificate.SharedKeys.v07303, maskMove49)]⟩,
     ⟨(blockIndex 40), (blockIndex 170), mark40, mark170, template225, [
       (EN.Certificate.SharedKeys.v07316, maskMove46)]⟩,
     ⟨(blockIndex 40), (blockIndex 171), mark40, mark171, template225, [
       (EN.Certificate.SharedKeys.v07315, maskMove48)]⟩,
     ⟨(blockIndex 40), (blockIndex 172), mark40, mark172, template225, [
       (EN.Certificate.SharedKeys.v07321, maskMove48)]⟩,
     ⟨(blockIndex 40), (blockIndex 173), mark40, mark173, template226, [
       (EN.Certificate.SharedKeys.v07628, maskMove51)]⟩,
     ⟨(blockIndex 40), (blockIndex 174), mark40, mark174, template226, [
       (EN.Certificate.SharedKeys.v07639, maskMove50)]⟩,
     ⟨(blockIndex 40), (blockIndex 175), mark40, mark175, template226, [
       (EN.Certificate.SharedKeys.v07638, maskMove51)]⟩,
     ⟨(blockIndex 40), (blockIndex 176), mark40, mark176, template226, [
       (EN.Certificate.SharedKeys.v07632, maskMove51)]⟩,
     ⟨(blockIndex 40), (blockIndex 177), mark40, mark177, template226, [
       (EN.Certificate.SharedKeys.v07639, maskMove52)]⟩,
     ⟨(blockIndex 40), (blockIndex 178), mark40, mark178, template226, [
       (EN.Certificate.SharedKeys.v07638, maskMove53)]⟩,
     ⟨(blockIndex 40), (blockIndex 179), mark40, mark179, template226, [
       (EN.Certificate.SharedKeys.v07632, maskMove53)]⟩,
     ⟨(blockIndex 40), (blockIndex 180), mark40, mark180, template226, [
       (EN.Certificate.SharedKeys.v07645, maskMove51)]⟩,
     ⟨(blockIndex 40), (blockIndex 181), mark40, mark181, template227, [
       (EN.Certificate.SharedKeys.v07868, maskMove55)]⟩,
     ⟨(blockIndex 40), (blockIndex 182), mark40, mark182, template227, [
       (EN.Certificate.SharedKeys.v07887, maskMove54)]⟩,
     ⟨(blockIndex 40), (blockIndex 183), mark40, mark183, template227, [
       (EN.Certificate.SharedKeys.v07886, maskMove55)]⟩,
     ⟨(blockIndex 40), (blockIndex 184), mark40, mark184, template227, [
       (EN.Certificate.SharedKeys.v07880, maskMove55)]⟩,
     ⟨(blockIndex 40), (blockIndex 185), mark40, mark185, template227, [
       (EN.Certificate.SharedKeys.v07874, maskMove55)]⟩,
     ⟨(blockIndex 40), (blockIndex 186), mark40, mark186, template227, [
       (EN.Certificate.SharedKeys.v07900, maskMove54)]⟩,
     ⟨(blockIndex 40), (blockIndex 187), mark40, mark187, template227, [
       (EN.Certificate.SharedKeys.v07899, maskMove55)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6208
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6240


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 188), mark40, mark188, template227, [
      (EN.Certificate.SharedKeys.v07893, maskMove55)]⟩,
     ⟨(blockIndex 40), (blockIndex 189), mark40, mark189, template227, [
       (EN.Certificate.SharedKeys.v07906, maskMove55)]⟩,
     ⟨(blockIndex 40), (blockIndex 190), mark40, mark190, template228, [
       (EN.Certificate.SharedKeys.v09802, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 191), mark40, mark191, template228, [
       (EN.Certificate.SharedKeys.v09809, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 192), mark40, mark192, template228, [
       (EN.Certificate.SharedKeys.v09823, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 193), mark40, mark193, template228, [
       (EN.Certificate.SharedKeys.v09816, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 194), mark40, mark194, template228, [
       (EN.Certificate.SharedKeys.v09830, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 195), mark40, mark195, template228, [
       (EN.Certificate.SharedKeys.v09837, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 196), mark40, mark196, template228, [
       (EN.Certificate.SharedKeys.v09844, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 197), mark40, mark197, template228, [
       (EN.Certificate.SharedKeys.v09851, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 198), mark40, mark198, template229, [
       (EN.Certificate.SharedKeys.v10054, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 199), mark40, mark199, template229, [
       (EN.Certificate.SharedKeys.v10066, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 200), mark40, mark200, template229, [
       (EN.Certificate.SharedKeys.v10080, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 201), mark40, mark201, template229, [
       (EN.Certificate.SharedKeys.v10073, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 202), mark40, mark202, template229, [
       (EN.Certificate.SharedKeys.v10060, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 203), mark40, mark203, template229, [
       (EN.Certificate.SharedKeys.v10087, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 204), mark40, mark204, template229, [
       (EN.Certificate.SharedKeys.v10094, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 205), mark40, mark205, template229, [
       (EN.Certificate.SharedKeys.v10101, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 206), mark40, mark206, template229, [
       (EN.Certificate.SharedKeys.v10108, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 207), mark40, mark207, template230, [
       (EN.Certificate.SharedKeys.v10414, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 208), mark40, mark208, template230, [
       (EN.Certificate.SharedKeys.v10421, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 209), mark40, mark209, template230, [
       (EN.Certificate.SharedKeys.v10435, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 210), mark40, mark210, template230, [
       (EN.Certificate.SharedKeys.v10428, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 211), mark40, mark211, template230, [
       (EN.Certificate.SharedKeys.v10449, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 212), mark40, mark212, template230, [
       (EN.Certificate.SharedKeys.v10456, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 213), mark40, mark213, template230, [
       (EN.Certificate.SharedKeys.v10442, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 214), mark40, mark214, template230, [
       (EN.Certificate.SharedKeys.v10463, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 215), mark40, mark215, template230, [
       (EN.Certificate.SharedKeys.v10470, maskMove59)]⟩,
     ⟨(blockIndex 40), (blockIndex 216), mark40, mark216, template231, [
       (EN.Certificate.SharedKeys.v10729, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 217), mark40, mark217, template231, [
       (EN.Certificate.SharedKeys.v10741, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 218), mark40, mark218, template231, [
       (EN.Certificate.SharedKeys.v10755, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 219), mark40, mark219, template231, [
       (EN.Certificate.SharedKeys.v10748, maskMove60)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6240
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6272


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 220), mark40, mark220, template231, [
      (EN.Certificate.SharedKeys.v10735, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 221), mark40, mark221, template231, [
       (EN.Certificate.SharedKeys.v10769, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 222), mark40, mark222, template231, [
       (EN.Certificate.SharedKeys.v10776, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 223), mark40, mark223, template231, [
       (EN.Certificate.SharedKeys.v10762, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 224), mark40, mark224, template231, [
       (EN.Certificate.SharedKeys.v10783, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 225), mark40, mark225, template231, [
       (EN.Certificate.SharedKeys.v10790, maskMove60)]⟩,
     ⟨(blockIndex 40), (blockIndex 226), mark40, mark226, template232, [
       (EN.Certificate.SharedKeys.v09800, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 227), mark40, mark227, template232, [
       (EN.Certificate.SharedKeys.v09821, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 228), mark40, mark228, template232, [
       (EN.Certificate.SharedKeys.v09807, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 229), mark40, mark229, template232, [
       (EN.Certificate.SharedKeys.v09814, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 230), mark40, mark230, template232, [
       (EN.Certificate.SharedKeys.v09835, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 231), mark40, mark231, template232, [
       (EN.Certificate.SharedKeys.v09828, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 232), mark40, mark232, template232, [
       (EN.Certificate.SharedKeys.v09842, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 233), mark40, mark233, template232, [
       (EN.Certificate.SharedKeys.v09849, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 234), mark40, mark234, template233, [
       (EN.Certificate.SharedKeys.v10052, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 235), mark40, mark235, template233, [
       (EN.Certificate.SharedKeys.v10078, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 236), mark40, mark236, template233, [
       (EN.Certificate.SharedKeys.v10064, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 237), mark40, mark237, template233, [
       (EN.Certificate.SharedKeys.v10071, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 238), mark40, mark238, template233, [
       (EN.Certificate.SharedKeys.v10059, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 239), mark40, mark239, template233, [
       (EN.Certificate.SharedKeys.v10092, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 240), mark40, mark240, template233, [
       (EN.Certificate.SharedKeys.v10085, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 241), mark40, mark241, template233, [
       (EN.Certificate.SharedKeys.v10099, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 242), mark40, mark242, template233, [
       (EN.Certificate.SharedKeys.v10106, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 243), mark40, mark243, template234, [
       (EN.Certificate.SharedKeys.v10412, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 244), mark40, mark244, template234, [
       (EN.Certificate.SharedKeys.v10433, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 245), mark40, mark245, template234, [
       (EN.Certificate.SharedKeys.v10419, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 246), mark40, mark246, template234, [
       (EN.Certificate.SharedKeys.v10426, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 247), mark40, mark247, template234, [
       (EN.Certificate.SharedKeys.v10454, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 248), mark40, mark248, template234, [
       (EN.Certificate.SharedKeys.v10447, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 249), mark40, mark249, template234, [
       (EN.Certificate.SharedKeys.v10440, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 250), mark40, mark250, template234, [
       (EN.Certificate.SharedKeys.v10461, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 251), mark40, mark251, template234, [
       (EN.Certificate.SharedKeys.v10468, maskMove65)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6272
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6304


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 252), mark40, mark252, template235, [
      (EN.Certificate.SharedKeys.v10727, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 253), mark40, mark253, template235, [
       (EN.Certificate.SharedKeys.v10753, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 254), mark40, mark254, template235, [
       (EN.Certificate.SharedKeys.v10739, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 255), mark40, mark255, template235, [
       (EN.Certificate.SharedKeys.v10746, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 256), mark40, mark256, template235, [
       (EN.Certificate.SharedKeys.v10734, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 257), mark40, mark257, template235, [
       (EN.Certificate.SharedKeys.v10774, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 258), mark40, mark258, template235, [
       (EN.Certificate.SharedKeys.v10767, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 259), mark40, mark259, template235, [
       (EN.Certificate.SharedKeys.v10760, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 260), mark40, mark260, template235, [
       (EN.Certificate.SharedKeys.v10781, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 261), mark40, mark261, template235, [
       (EN.Certificate.SharedKeys.v10788, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 262), mark40, mark262, template236, [
       (EN.Certificate.SharedKeys.v11078, maskMove69)]⟩,
     ⟨(blockIndex 40), (blockIndex 263), mark40, mark263, template236, [
       (EN.Certificate.SharedKeys.v11085, maskMove68)]⟩,
     ⟨(blockIndex 40), (blockIndex 264), mark40, mark264, template236, [
       (EN.Certificate.SharedKeys.v11084, maskMove69)]⟩,
     ⟨(blockIndex 40), (blockIndex 265), mark40, mark265, template236, [
       (EN.Certificate.SharedKeys.v11091, maskMove69)]⟩,
     ⟨(blockIndex 40), (blockIndex 266), mark40, mark266, template236, [
       (EN.Certificate.SharedKeys.v11111, maskMove68)]⟩,
     ⟨(blockIndex 40), (blockIndex 267), mark40, mark267, template236, [
       (EN.Certificate.SharedKeys.v11110, maskMove69)]⟩,
     ⟨(blockIndex 40), (blockIndex 268), mark40, mark268, template236, [
       (EN.Certificate.SharedKeys.v11098, maskMove68)]⟩,
     ⟨(blockIndex 40), (blockIndex 269), mark40, mark269, template236, [
       (EN.Certificate.SharedKeys.v11097, maskMove69)]⟩,
     ⟨(blockIndex 40), (blockIndex 270), mark40, mark270, template236, [
       (EN.Certificate.SharedKeys.v11104, maskMove69)]⟩,
     ⟨(blockIndex 40), (blockIndex 271), mark40, mark271, template237, [
       (EN.Certificate.SharedKeys.v11303, maskMove71)]⟩,
     ⟨(blockIndex 40), (blockIndex 272), mark40, mark272, template237, [
       (EN.Certificate.SharedKeys.v11310, maskMove70)]⟩,
     ⟨(blockIndex 40), (blockIndex 273), mark40, mark273, template237, [
       (EN.Certificate.SharedKeys.v11309, maskMove71)]⟩,
     ⟨(blockIndex 40), (blockIndex 274), mark40, mark274, template237, [
       (EN.Certificate.SharedKeys.v11316, maskMove71)]⟩,
     ⟨(blockIndex 40), (blockIndex 275), mark40, mark275, template237, [
       (EN.Certificate.SharedKeys.v11264, maskMove71)]⟩,
     ⟨(blockIndex 40), (blockIndex 276), mark40, mark276, template237, [
       (EN.Certificate.SharedKeys.v11336, maskMove70)]⟩,
     ⟨(blockIndex 40), (blockIndex 277), mark40, mark277, template237, [
       (EN.Certificate.SharedKeys.v11335, maskMove71)]⟩,
     ⟨(blockIndex 40), (blockIndex 278), mark40, mark278, template237, [
       (EN.Certificate.SharedKeys.v11323, maskMove70)]⟩,
     ⟨(blockIndex 40), (blockIndex 279), mark40, mark279, template237, [
       (EN.Certificate.SharedKeys.v11322, maskMove71)]⟩,
     ⟨(blockIndex 40), (blockIndex 280), mark40, mark280, template237, [
       (EN.Certificate.SharedKeys.v11329, maskMove71)]⟩,
     ⟨(blockIndex 40), (blockIndex 281), mark40, mark281, template238, [
       (EN.Certificate.SharedKeys.v11483, maskMove73)]⟩,
     ⟨(blockIndex 40), (blockIndex 282), mark40, mark282, template238, [
       (EN.Certificate.SharedKeys.v11490, maskMove72)]⟩,
     ⟨(blockIndex 40), (blockIndex 283), mark40, mark283, template238, [
       (EN.Certificate.SharedKeys.v11489, maskMove73)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6304
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6336


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 284), mark40, mark284, template238, [
      (EN.Certificate.SharedKeys.v11496, maskMove73)]⟩,
     ⟨(blockIndex 40), (blockIndex 285), mark40, mark285, template238, [
       (EN.Certificate.SharedKeys.v11521, maskMove72)]⟩,
     ⟨(blockIndex 40), (blockIndex 286), mark40, mark286, template238, [
       (EN.Certificate.SharedKeys.v11520, maskMove73)]⟩,
     ⟨(blockIndex 40), (blockIndex 287), mark40, mark287, template238, [
       (EN.Certificate.SharedKeys.v11502, maskMove73)]⟩,
     ⟨(blockIndex 40), (blockIndex 288), mark40, mark288, template238, [
       (EN.Certificate.SharedKeys.v11508, maskMove72)]⟩,
     ⟨(blockIndex 40), (blockIndex 289), mark40, mark289, template238, [
       (EN.Certificate.SharedKeys.v11507, maskMove73)]⟩,
     ⟨(blockIndex 40), (blockIndex 290), mark40, mark290, template238, [
       (EN.Certificate.SharedKeys.v11514, maskMove73)]⟩,
     ⟨(blockIndex 40), (blockIndex 291), mark40, mark291, template239, [
       (EN.Certificate.SharedKeys.v11638, maskMove77)]⟩,
     ⟨(blockIndex 40), (blockIndex 292), mark40, mark292, template239, [
       (EN.Certificate.SharedKeys.v11645, maskMove76)]⟩,
     ⟨(blockIndex 40), (blockIndex 293), mark40, mark293, template239, [
       (EN.Certificate.SharedKeys.v11644, maskMove77)]⟩,
     ⟨(blockIndex 40), (blockIndex 294), mark40, mark294, template239, [
       (EN.Certificate.SharedKeys.v11651, maskMove77)]⟩,
     ⟨(blockIndex 40), (blockIndex 295), mark40, mark295, template239, [
       (EN.Certificate.SharedKeys.v11613, maskMove77)]⟩,
     ⟨(blockIndex 40), (blockIndex 296), mark40, mark296, template239, [
       (EN.Certificate.SharedKeys.v11676, maskMove76)]⟩,
     ⟨(blockIndex 40), (blockIndex 297), mark40, mark297, template239, [
       (EN.Certificate.SharedKeys.v11675, maskMove77)]⟩,
     ⟨(blockIndex 40), (blockIndex 298), mark40, mark298, template239, [
       (EN.Certificate.SharedKeys.v11657, maskMove77)]⟩,
     ⟨(blockIndex 40), (blockIndex 299), mark40, mark299, template239, [
       (EN.Certificate.SharedKeys.v11663, maskMove76)]⟩,
     ⟨(blockIndex 40), (blockIndex 300), mark40, mark300, template239, [
       (EN.Certificate.SharedKeys.v11662, maskMove77)]⟩,
     ⟨(blockIndex 40), (blockIndex 301), mark40, mark301, template239, [
       (EN.Certificate.SharedKeys.v11669, maskMove77)]⟩,
     ⟨(blockIndex 41), (blockIndex 41), mark41, mark41, template240, [
       (EN.Certificate.SharedKeys.v16456, maskMove139), (EN.Certificate.SharedKeys.v22108,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 42), mark41, mark42, template241, [
       (EN.Certificate.SharedKeys.v05225, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 43), mark41, mark43, template240, [
       (EN.Certificate.SharedKeys.v16440, maskMove139), (EN.Certificate.SharedKeys.v22109,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 44), mark41, mark44, template241, [
       (EN.Certificate.SharedKeys.v05274, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 45), mark41, mark45, template240, [
       (EN.Certificate.SharedKeys.v16457, maskMove139), (EN.Certificate.SharedKeys.v22110,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 46), mark41, mark46, template241, [
       (EN.Certificate.SharedKeys.v05281, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 47), mark41, mark47, template240, [
       (EN.Certificate.SharedKeys.v16458, maskMove139), (EN.Certificate.SharedKeys.v22111,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 48), mark41, mark48, template241, [
       (EN.Certificate.SharedKeys.v05288, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 49), mark41, mark49, template240, [
       (EN.Certificate.SharedKeys.v16446, maskMove139), (EN.Certificate.SharedKeys.v22112,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 50), mark41, mark50, template241, [
       (EN.Certificate.SharedKeys.v05302, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 51), mark41, mark51, template240, [
       (EN.Certificate.SharedKeys.v16459, maskMove139), (EN.Certificate.SharedKeys.v22113,
       maskMove883)]⟩,
     ⟨(blockIndex 41), (blockIndex 52), mark41, mark52, template240, [
       (EN.Certificate.SharedKeys.v16452, maskMove140), (EN.Certificate.SharedKeys.v22114,
       maskMove884)]⟩,
     ⟨(blockIndex 41), (blockIndex 53), mark41, mark53, template242, [
       (EN.Certificate.SharedKeys.v16978, maskMove141), (EN.Certificate.SharedKeys.v22271,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 54), mark41, mark54, template242, [
       (EN.Certificate.SharedKeys.v16970, maskMove141), (EN.Certificate.SharedKeys.v22272,
       maskMove885)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6336
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6368


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 55), mark41, mark55, template242, [
      (EN.Certificate.SharedKeys.v16979, maskMove141), (EN.Certificate.SharedKeys.v22274,
      maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 56), mark41, mark56, template242, [
       (EN.Certificate.SharedKeys.v16981, maskMove141), (EN.Certificate.SharedKeys.v22275,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 57), mark41, mark57, template242, [
       (EN.Certificate.SharedKeys.v16980, maskMove141), (EN.Certificate.SharedKeys.v22273,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 58), mark41, mark58, template242, [
       (EN.Certificate.SharedKeys.v16982, maskMove141), (EN.Certificate.SharedKeys.v22276,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 59), mark41, mark59, template242, [
       (EN.Certificate.SharedKeys.v16985, maskMove141), (EN.Certificate.SharedKeys.v22277,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 60), mark41, mark60, template242, [
       (EN.Certificate.SharedKeys.v16983, maskMove141), (EN.Certificate.SharedKeys.v22278,
       maskMove885)]⟩,
     ⟨(blockIndex 41), (blockIndex 61), mark41, mark61, template243, [
       (EN.Certificate.SharedKeys.v18411, maskMove144), (EN.Certificate.SharedKeys.v22754,
       maskMove888)]⟩,
     ⟨(blockIndex 41), (blockIndex 62), mark41, mark62, template243, [
       (EN.Certificate.SharedKeys.v18407, maskMove144), (EN.Certificate.SharedKeys.v22755,
       maskMove888)]⟩,
     ⟨(blockIndex 41), (blockIndex 63), mark41, mark63, template243, [
       (EN.Certificate.SharedKeys.v18412, maskMove144), (EN.Certificate.SharedKeys.v22756,
       maskMove888)]⟩,
     ⟨(blockIndex 41), (blockIndex 64), mark41, mark64, template243, [
       (EN.Certificate.SharedKeys.v18413, maskMove144), (EN.Certificate.SharedKeys.v22757,
       maskMove888)]⟩,
     ⟨(blockIndex 41), (blockIndex 65), mark41, mark65, template243, [
       (EN.Certificate.SharedKeys.v18414, maskMove144), (EN.Certificate.SharedKeys.v22758,
       maskMove888)]⟩,
     ⟨(blockIndex 41), (blockIndex 66), mark41, mark66, template243, [
       (EN.Certificate.SharedKeys.v18418, maskMove144), (EN.Certificate.SharedKeys.v22760,
       maskMove888)]⟩,
     ⟨(blockIndex 41), (blockIndex 67), mark41, mark67, template243, [
       (EN.Certificate.SharedKeys.v18417, maskMove144), (EN.Certificate.SharedKeys.v22759,
       maskMove888)]⟩,
     ⟨(blockIndex 41), (blockIndex 68), mark41, mark68, template243, [
       (EN.Certificate.SharedKeys.v18415, maskMove144), (EN.Certificate.SharedKeys.v22761,
       maskMove888)]⟩,
     ⟨(blockIndex 41), (blockIndex 69), mark41, mark69, template244, [
       (EN.Certificate.SharedKeys.v18567, maskMove148), (EN.Certificate.SharedKeys.v22843,
       maskMove890)]⟩,
     ⟨(blockIndex 41), (blockIndex 70), mark41, mark70, template244, [
       (EN.Certificate.SharedKeys.v18558, maskMove148), (EN.Certificate.SharedKeys.v22844,
       maskMove890)]⟩,
     ⟨(blockIndex 41), (blockIndex 71), mark41, mark71, template244, [
       (EN.Certificate.SharedKeys.v18569, maskMove148), (EN.Certificate.SharedKeys.v22845,
       maskMove890)]⟩,
     ⟨(blockIndex 41), (blockIndex 72), mark41, mark72, template244, [
       (EN.Certificate.SharedKeys.v18570, maskMove148), (EN.Certificate.SharedKeys.v22846,
       maskMove890)]⟩,
     ⟨(blockIndex 41), (blockIndex 73), mark41, mark73, template244, [
       (EN.Certificate.SharedKeys.v18568, maskMove148), (EN.Certificate.SharedKeys.v22844,
       maskMove891)]⟩,
     ⟨(blockIndex 41), (blockIndex 74), mark41, mark74, template244, [
       (EN.Certificate.SharedKeys.v18571, maskMove148), (EN.Certificate.SharedKeys.v22847,
       maskMove890)]⟩,
     ⟨(blockIndex 41), (blockIndex 75), mark41, mark75, template244, [
       (EN.Certificate.SharedKeys.v18575, maskMove148), (EN.Certificate.SharedKeys.v22848,
       maskMove890)]⟩,
     ⟨(blockIndex 41), (blockIndex 76), mark41, mark76, template244, [
       (EN.Certificate.SharedKeys.v18574, maskMove148), (EN.Certificate.SharedKeys.v22847,
       maskMove891)]⟩,
     ⟨(blockIndex 41), (blockIndex 77), mark41, mark77, template244, [
       (EN.Certificate.SharedKeys.v18572, maskMove148), (EN.Certificate.SharedKeys.v22849,
       maskMove890)]⟩,
     ⟨(blockIndex 41), (blockIndex 79), mark41, mark79, template245, [
       (EN.Certificate.SharedKeys.v17950, maskMove175), (EN.Certificate.SharedKeys.v25677,
       maskMove918)]⟩,
     ⟨(blockIndex 41), (blockIndex 80), mark41, mark80, template246, [
       (EN.Certificate.SharedKeys.v05223, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 81), mark41, mark81, template245, [
       (EN.Certificate.SharedKeys.v17944, maskMove175), (EN.Certificate.SharedKeys.v25670,
       maskMove918)]⟩,
     ⟨(blockIndex 41), (blockIndex 82), mark41, mark82, template246, [
       (EN.Certificate.SharedKeys.v05272, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 83), mark41, mark83, template245, [
       (EN.Certificate.SharedKeys.v17944, maskMove176), (EN.Certificate.SharedKeys.v25670,
       maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 84), mark41, mark84, template246, [
       (EN.Certificate.SharedKeys.v05279, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 85), mark41, mark85, template245, [
       (EN.Certificate.SharedKeys.v17951, maskMove175), (EN.Certificate.SharedKeys.v25678,
       maskMove918)]⟩,
     ⟨(blockIndex 41), (blockIndex 86), mark41, mark86, template246, [
       (EN.Certificate.SharedKeys.v05286, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 87), mark41, mark87, template245, [
       (EN.Certificate.SharedKeys.v17952, maskMove175), (EN.Certificate.SharedKeys.v25679,
       maskMove918)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6368
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6400


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 88), mark41, mark88, template246, [
      (EN.Certificate.SharedKeys.v05300, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 89), mark41, mark89, template245, [
       (EN.Certificate.SharedKeys.v17952, maskMove176), (EN.Certificate.SharedKeys.v25679,
       maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 90), mark41, mark90, template245, [
       (EN.Certificate.SharedKeys.v17953, maskMove176), (EN.Certificate.SharedKeys.v25680,
       maskMove919)]⟩,
     ⟨(blockIndex 41), (blockIndex 91), mark41, mark91, template247, [
       (EN.Certificate.SharedKeys.v18172, maskMove177), (EN.Certificate.SharedKeys.v25705,
       maskMove920)]⟩,
     ⟨(blockIndex 41), (blockIndex 92), mark41, mark92, template247, [
       (EN.Certificate.SharedKeys.v18157, maskMove177), (EN.Certificate.SharedKeys.v25698,
       maskMove921)]⟩,
     ⟨(blockIndex 41), (blockIndex 93), mark41, mark93, template247, [
       (EN.Certificate.SharedKeys.v18165, maskMove177), (EN.Certificate.SharedKeys.v25706,
       maskMove921)]⟩,
     ⟨(blockIndex 41), (blockIndex 94), mark41, mark94, template247, [
       (EN.Certificate.SharedKeys.v18174, maskMove177), (EN.Certificate.SharedKeys.v25707,
       maskMove920)]⟩,
     ⟨(blockIndex 41), (blockIndex 95), mark41, mark95, template247, [
       (EN.Certificate.SharedKeys.v18173, maskMove177), (EN.Certificate.SharedKeys.v25697,
       maskMove920)]⟩,
     ⟨(blockIndex 41), (blockIndex 96), mark41, mark96, template247, [
       (EN.Certificate.SharedKeys.v18175, maskMove177), (EN.Certificate.SharedKeys.v25710,
       maskMove920)]⟩,
     ⟨(blockIndex 41), (blockIndex 97), mark41, mark97, template247, [
       (EN.Certificate.SharedKeys.v18177, maskMove177), (EN.Certificate.SharedKeys.v25712,
       maskMove920)]⟩,
     ⟨(blockIndex 41), (blockIndex 98), mark41, mark98, template247, [
       (EN.Certificate.SharedKeys.v18178, maskMove177), (EN.Certificate.SharedKeys.v25708,
       maskMove920)]⟩,
     ⟨(blockIndex 41), (blockIndex 99), mark41, mark99, template248, [
       (EN.Certificate.SharedKeys.v21867, maskMove180), (EN.Certificate.SharedKeys.v26161,
       maskMove931)]⟩,
     ⟨(blockIndex 41), (blockIndex 100), mark41, mark100, template248, [
       (EN.Certificate.SharedKeys.v21859, maskMove180), (EN.Certificate.SharedKeys.v26162,
       maskMove931)]⟩,
     ⟨(blockIndex 41), (blockIndex 101), mark41, mark101, template248, [
       (EN.Certificate.SharedKeys.v21868, maskMove180), (EN.Certificate.SharedKeys.v26163,
       maskMove931)]⟩,
     ⟨(blockIndex 41), (blockIndex 102), mark41, mark102, template248, [
       (EN.Certificate.SharedKeys.v21869, maskMove180), (EN.Certificate.SharedKeys.v26164,
       maskMove931)]⟩,
     ⟨(blockIndex 41), (blockIndex 103), mark41, mark103, template248, [
       (EN.Certificate.SharedKeys.v21870, maskMove180), (EN.Certificate.SharedKeys.v26168,
       maskMove931)]⟩,
     ⟨(blockIndex 41), (blockIndex 104), mark41, mark104, template248, [
       (EN.Certificate.SharedKeys.v21872, maskMove180), (EN.Certificate.SharedKeys.v26169,
       maskMove931)]⟩,
     ⟨(blockIndex 41), (blockIndex 105), mark41, mark105, template248, [
       (EN.Certificate.SharedKeys.v21873, maskMove180), (EN.Certificate.SharedKeys.v26165,
       maskMove931)]⟩,
     ⟨(blockIndex 41), (blockIndex 106), mark41, mark106, template248, [
       (EN.Certificate.SharedKeys.v21874, maskMove180), (EN.Certificate.SharedKeys.v26167,
       maskMove931)]⟩,
     ⟨(blockIndex 41), (blockIndex 107), mark41, mark107, template249, [
       (EN.Certificate.SharedKeys.v21997, maskMove182), (EN.Certificate.SharedKeys.v26227,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 108), mark41, mark108, template249, [
       (EN.Certificate.SharedKeys.v21990, maskMove182), (EN.Certificate.SharedKeys.v26228,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 109), mark41, mark109, template249, [
       (EN.Certificate.SharedKeys.v21998, maskMove182), (EN.Certificate.SharedKeys.v26229,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 110), mark41, mark110, template249, [
       (EN.Certificate.SharedKeys.v21999, maskMove182), (EN.Certificate.SharedKeys.v26230,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 111), mark41, mark111, template249, [
       (EN.Certificate.SharedKeys.v21998, maskMove183), (EN.Certificate.SharedKeys.v26217,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 112), mark41, mark112, template249, [
       (EN.Certificate.SharedKeys.v22000, maskMove182), (EN.Certificate.SharedKeys.v26234,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 113), mark41, mark113, template249, [
       (EN.Certificate.SharedKeys.v22002, maskMove182), (EN.Certificate.SharedKeys.v26235,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 114), mark41, mark114, template249, [
       (EN.Certificate.SharedKeys.v22002, maskMove183), (EN.Certificate.SharedKeys.v26231,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 115), mark41, mark115, template249, [
       (EN.Certificate.SharedKeys.v22003, maskMove182), (EN.Certificate.SharedKeys.v26233,
       maskMove933)]⟩,
     ⟨(blockIndex 41), (blockIndex 116), mark41, mark116, template250, [
       (EN.Certificate.SharedKeys.v18502, maskMove234), (EN.Certificate.SharedKeys.v25884,
       maskMove979)]⟩,
     ⟨(blockIndex 41), (blockIndex 117), mark41, mark117, template250, [
       (EN.Certificate.SharedKeys.v18472, maskMove234), (EN.Certificate.SharedKeys.v25867,
       maskMove979)]⟩,
     ⟨(blockIndex 41), (blockIndex 118), mark41, mark118, template250, [
       (EN.Certificate.SharedKeys.v18498, maskMove234), (EN.Certificate.SharedKeys.v25876,
       maskMove979)]⟩,
     ⟨(blockIndex 41), (blockIndex 119), mark41, mark119, template250, [
       (EN.Certificate.SharedKeys.v18503, maskMove234), (EN.Certificate.SharedKeys.v25885,
       maskMove979)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6400
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6432


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 120), mark41, mark120, template250, [
      (EN.Certificate.SharedKeys.v18480, maskMove234), (EN.Certificate.SharedKeys.v25887,
      maskMove979)]⟩,
     ⟨(blockIndex 41), (blockIndex 121), mark41, mark121, template250, [
       (EN.Certificate.SharedKeys.v18504, maskMove234), (EN.Certificate.SharedKeys.v25891,
       maskMove979)]⟩,
     ⟨(blockIndex 41), (blockIndex 122), mark41, mark122, template250, [
       (EN.Certificate.SharedKeys.v18487, maskMove234), (EN.Certificate.SharedKeys.v25886,
       maskMove979)]⟩,
     ⟨(blockIndex 41), (blockIndex 123), mark41, mark123, template250, [
       (EN.Certificate.SharedKeys.v18505, maskMove234), (EN.Certificate.SharedKeys.v25889,
       maskMove979)]⟩,
     ⟨(blockIndex 41), (blockIndex 124), mark41, mark124, template251, [
       (EN.Certificate.SharedKeys.v18899, maskMove236), (EN.Certificate.SharedKeys.v25931,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 125), mark41, mark125, template251, [
       (EN.Certificate.SharedKeys.v18888, maskMove236), (EN.Certificate.SharedKeys.v25923,
       maskMove982)]⟩,
     ⟨(blockIndex 41), (blockIndex 126), mark41, mark126, template251, [
       (EN.Certificate.SharedKeys.v18894, maskMove236), (EN.Certificate.SharedKeys.v25932,
       maskMove982)]⟩,
     ⟨(blockIndex 41), (blockIndex 127), mark41, mark127, template251, [
       (EN.Certificate.SharedKeys.v18901, maskMove236), (EN.Certificate.SharedKeys.v25933,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 128), mark41, mark128, template251, [
       (EN.Certificate.SharedKeys.v18900, maskMove236), (EN.Certificate.SharedKeys.v25922,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 129), mark41, mark129, template251, [
       (EN.Certificate.SharedKeys.v18902, maskMove236), (EN.Certificate.SharedKeys.v25937,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 130), mark41, mark130, template251, [
       (EN.Certificate.SharedKeys.v18905, maskMove236), (EN.Certificate.SharedKeys.v25939,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 131), mark41, mark131, template251, [
       (EN.Certificate.SharedKeys.v18903, maskMove236), (EN.Certificate.SharedKeys.v25934,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 132), mark41, mark132, template251, [
       (EN.Certificate.SharedKeys.v18906, maskMove236), (EN.Certificate.SharedKeys.v25935,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 133), mark41, mark133, template252, [
       (EN.Certificate.SharedKeys.v22553, maskMove246), (EN.Certificate.SharedKeys.v26850,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 134), mark41, mark134, template252, [
       (EN.Certificate.SharedKeys.v22548, maskMove246), (EN.Certificate.SharedKeys.v26840,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 135), mark41, mark135, template252, [
       (EN.Certificate.SharedKeys.v22554, maskMove246), (EN.Certificate.SharedKeys.v26851,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 136), mark41, mark136, template252, [
       (EN.Certificate.SharedKeys.v22555, maskMove246), (EN.Certificate.SharedKeys.v26852,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 137), mark41, mark137, template252, [
       (EN.Certificate.SharedKeys.v22556, maskMove246), (EN.Certificate.SharedKeys.v26857,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 138), mark41, mark138, template252, [
       (EN.Certificate.SharedKeys.v22560, maskMove246), (EN.Certificate.SharedKeys.v26859,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 139), mark41, mark139, template252, [
       (EN.Certificate.SharedKeys.v22559, maskMove246), (EN.Certificate.SharedKeys.v26854,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 140), mark41, mark140, template252, [
       (EN.Certificate.SharedKeys.v22557, maskMove246), (EN.Certificate.SharedKeys.v26853,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 141), mark41, mark141, template252, [
       (EN.Certificate.SharedKeys.v22561, maskMove246), (EN.Certificate.SharedKeys.v26855,
       maskMove994)]⟩,
     ⟨(blockIndex 41), (blockIndex 142), mark41, mark142, template253, [
       (EN.Certificate.SharedKeys.v22620, maskMove249), (EN.Certificate.SharedKeys.v26928,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 143), mark41, mark143, template253, [
       (EN.Certificate.SharedKeys.v22613, maskMove249), (EN.Certificate.SharedKeys.v26918,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 144), mark41, mark144, template253, [
       (EN.Certificate.SharedKeys.v22622, maskMove249), (EN.Certificate.SharedKeys.v26929,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 145), mark41, mark145, template253, [
       (EN.Certificate.SharedKeys.v22623, maskMove249), (EN.Certificate.SharedKeys.v26930,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 146), mark41, mark146, template253, [
       (EN.Certificate.SharedKeys.v22621, maskMove249), (EN.Certificate.SharedKeys.v26907,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 147), mark41, mark147, template253, [
       (EN.Certificate.SharedKeys.v22624, maskMove249), (EN.Certificate.SharedKeys.v26935,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 148), mark41, mark148, template253, [
       (EN.Certificate.SharedKeys.v22628, maskMove249), (EN.Certificate.SharedKeys.v26937,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 149), mark41, mark149, template253, [
       (EN.Certificate.SharedKeys.v22627, maskMove249), (EN.Certificate.SharedKeys.v26932,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 150), mark41, mark150, template253, [
       (EN.Certificate.SharedKeys.v22625, maskMove249), (EN.Certificate.SharedKeys.v26931,
       maskMove997)]⟩,
     ⟨(blockIndex 41), (blockIndex 151), mark41, mark151, template253, [
       (EN.Certificate.SharedKeys.v22629, maskMove249), (EN.Certificate.SharedKeys.v26933,
       maskMove997)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6432
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6464


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 152), mark41, mark152, template254, [
      (EN.Certificate.SharedKeys.v05263, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 153), mark41, mark153, template255, [
       (EN.Certificate.SharedKeys.v21852, maskMove330), (EN.Certificate.SharedKeys.v27510,
       maskMove1080)]⟩,
     ⟨(blockIndex 41), (blockIndex 154), mark41, mark154, template254, [
       (EN.Certificate.SharedKeys.v05221, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 155), mark41, mark155, template255, [
       (EN.Certificate.SharedKeys.v21827, maskMove330), (EN.Certificate.SharedKeys.v27511,
       maskMove1080)]⟩,
     ⟨(blockIndex 41), (blockIndex 156), mark41, mark156, template254, [
       (EN.Certificate.SharedKeys.v05270, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 157), mark41, mark157, template255, [
       (EN.Certificate.SharedKeys.v21853, maskMove330), (EN.Certificate.SharedKeys.v27512,
       maskMove1080)]⟩,
     ⟨(blockIndex 41), (blockIndex 158), mark41, mark158, template254, [
       (EN.Certificate.SharedKeys.v05277, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 159), mark41, mark159, template255, [
       (EN.Certificate.SharedKeys.v21845, maskMove330), (EN.Certificate.SharedKeys.v27513,
       maskMove1080)]⟩,
     ⟨(blockIndex 41), (blockIndex 160), mark41, mark160, template254, [
       (EN.Certificate.SharedKeys.v05284, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 161), mark41, mark161, template255, [
       (EN.Certificate.SharedKeys.v21834, maskMove330), (EN.Certificate.SharedKeys.v27516,
       maskMove1080)]⟩,
     ⟨(blockIndex 41), (blockIndex 162), mark41, mark162, template254, [
       (EN.Certificate.SharedKeys.v05298, maskMove16)]⟩,
     ⟨(blockIndex 41), (blockIndex 163), mark41, mark163, template255, [
       (EN.Certificate.SharedKeys.v21854, maskMove330), (EN.Certificate.SharedKeys.v27517,
       maskMove1080)]⟩,
     ⟨(blockIndex 41), (blockIndex 164), mark41, mark164, template255, [
       (EN.Certificate.SharedKeys.v21849, maskMove330), (EN.Certificate.SharedKeys.v27515,
       maskMove1080)]⟩,
     ⟨(blockIndex 41), (blockIndex 165), mark41, mark165, template256, [
       (EN.Certificate.SharedKeys.v24196, maskMove333), (EN.Certificate.SharedKeys.v27565,
       maskMove1082)]⟩,
     ⟨(blockIndex 41), (blockIndex 166), mark41, mark166, template256, [
       (EN.Certificate.SharedKeys.v24178, maskMove333), (EN.Certificate.SharedKeys.v27566,
       maskMove1082)]⟩,
     ⟨(blockIndex 41), (blockIndex 167), mark41, mark167, template256, [
       (EN.Certificate.SharedKeys.v24198, maskMove333), (EN.Certificate.SharedKeys.v27567,
       maskMove1082)]⟩,
     ⟨(blockIndex 41), (blockIndex 168), mark41, mark168, template256, [
       (EN.Certificate.SharedKeys.v24197, maskMove333), (EN.Certificate.SharedKeys.v27568,
       maskMove1082)]⟩,
     ⟨(blockIndex 41), (blockIndex 169), mark41, mark169, template256, [
       (EN.Certificate.SharedKeys.v24197, maskMove334), (EN.Certificate.SharedKeys.v27556,
       maskMove1082)]⟩,
     ⟨(blockIndex 41), (blockIndex 170), mark41, mark170, template256, [
       (EN.Certificate.SharedKeys.v24185, maskMove333), (EN.Certificate.SharedKeys.v27571,
       maskMove1082)]⟩,
     ⟨(blockIndex 41), (blockIndex 171), mark41, mark171, template256, [
       (EN.Certificate.SharedKeys.v24199, maskMove333), (EN.Certificate.SharedKeys.v27572,
       maskMove1082)]⟩,
     ⟨(blockIndex 41), (blockIndex 172), mark41, mark172, template256, [
       (EN.Certificate.SharedKeys.v24200, maskMove333), (EN.Certificate.SharedKeys.v27570,
       maskMove1082)]⟩,
     ⟨(blockIndex 41), (blockIndex 173), mark41, mark173, template257, [
       (EN.Certificate.SharedKeys.v24648, maskMove348), (EN.Certificate.SharedKeys.v27813,
       maskMove1089)]⟩,
     ⟨(blockIndex 41), (blockIndex 174), mark41, mark174, template257, [
       (EN.Certificate.SharedKeys.v24649, maskMove348), (EN.Certificate.SharedKeys.v27814,
       maskMove1089)]⟩,
     ⟨(blockIndex 41), (blockIndex 175), mark41, mark175, template257, [
       (EN.Certificate.SharedKeys.v24651, maskMove348), (EN.Certificate.SharedKeys.v27815,
       maskMove1089)]⟩,
     ⟨(blockIndex 41), (blockIndex 176), mark41, mark176, template257, [
       (EN.Certificate.SharedKeys.v24650, maskMove348), (EN.Certificate.SharedKeys.v27816,
       maskMove1089)]⟩,
     ⟨(blockIndex 41), (blockIndex 177), mark41, mark177, template257, [
       (EN.Certificate.SharedKeys.v24649, maskMove349), (EN.Certificate.SharedKeys.v27820,
       maskMove1089)]⟩,
     ⟨(blockIndex 41), (blockIndex 178), mark41, mark178, template257, [
       (EN.Certificate.SharedKeys.v24651, maskMove349), (EN.Certificate.SharedKeys.v27821,
       maskMove1089)]⟩,
     ⟨(blockIndex 41), (blockIndex 179), mark41, mark179, template257, [
       (EN.Certificate.SharedKeys.v24650, maskMove349), (EN.Certificate.SharedKeys.v27817,
       maskMove1089)]⟩,
     ⟨(blockIndex 41), (blockIndex 180), mark41, mark180, template257, [
       (EN.Certificate.SharedKeys.v24653, maskMove348), (EN.Certificate.SharedKeys.v27819,
       maskMove1089)]⟩,
     ⟨(blockIndex 41), (blockIndex 181), mark41, mark181, template258, [
       (EN.Certificate.SharedKeys.v24801, maskMove351), (EN.Certificate.SharedKeys.v27879,
       maskMove1091)]⟩,
     ⟨(blockIndex 41), (blockIndex 182), mark41, mark182, template258, [
       (EN.Certificate.SharedKeys.v24802, maskMove351), (EN.Certificate.SharedKeys.v27880,
       maskMove1091)]⟩,
     ⟨(blockIndex 41), (blockIndex 183), mark41, mark183, template258, [
       (EN.Certificate.SharedKeys.v24805, maskMove351), (EN.Certificate.SharedKeys.v27881,
       maskMove1091)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6464
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6496


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 184), mark41, mark184, template258, [
      (EN.Certificate.SharedKeys.v24804, maskMove351), (EN.Certificate.SharedKeys.v27882,
      maskMove1091)]⟩,
     ⟨(blockIndex 41), (blockIndex 185), mark41, mark185, template258, [
       (EN.Certificate.SharedKeys.v24803, maskMove351), (EN.Certificate.SharedKeys.v27869,
       maskMove1091)]⟩,
     ⟨(blockIndex 41), (blockIndex 186), mark41, mark186, template258, [
       (EN.Certificate.SharedKeys.v24806, maskMove351), (EN.Certificate.SharedKeys.v27886,
       maskMove1091)]⟩,
     ⟨(blockIndex 41), (blockIndex 187), mark41, mark187, template258, [
       (EN.Certificate.SharedKeys.v24808, maskMove351), (EN.Certificate.SharedKeys.v27887,
       maskMove1091)]⟩,
     ⟨(blockIndex 41), (blockIndex 188), mark41, mark188, template258, [
       (EN.Certificate.SharedKeys.v24807, maskMove351), (EN.Certificate.SharedKeys.v27883,
       maskMove1091)]⟩,
     ⟨(blockIndex 41), (blockIndex 189), mark41, mark189, template258, [
       (EN.Certificate.SharedKeys.v24810, maskMove351), (EN.Certificate.SharedKeys.v27885,
       maskMove1091)]⟩,
     ⟨(blockIndex 41), (blockIndex 190), mark41, mark190, template259, [
       (EN.Certificate.SharedKeys.v22265, maskMove381), (EN.Certificate.SharedKeys.v28312,
       maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 191), mark41, mark191, template259, [
       (EN.Certificate.SharedKeys.v22232, maskMove381), (EN.Certificate.SharedKeys.v28313,
       maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 192), mark41, mark192, template259, [
       (EN.Certificate.SharedKeys.v22266, maskMove381), (EN.Certificate.SharedKeys.v28314,
       maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 193), mark41, mark193, template259, [
       (EN.Certificate.SharedKeys.v22258, maskMove381), (EN.Certificate.SharedKeys.v28315,
       maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 194), mark41, mark194, template259, [
       (EN.Certificate.SharedKeys.v22240, maskMove381), (EN.Certificate.SharedKeys.v28319,
       maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 195), mark41, mark195, template259, [
       (EN.Certificate.SharedKeys.v22267, maskMove381), (EN.Certificate.SharedKeys.v28320,
       maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 196), mark41, mark196, template259, [
       (EN.Certificate.SharedKeys.v22247, maskMove381), (EN.Certificate.SharedKeys.v28316,
       maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 197), mark41, mark197, template259, [
       (EN.Certificate.SharedKeys.v22262, maskMove381), (EN.Certificate.SharedKeys.v28318,
       maskMove1130)]⟩,
     ⟨(blockIndex 41), (blockIndex 198), mark41, mark198, template260, [
       (EN.Certificate.SharedKeys.v24256, maskMove383), (EN.Certificate.SharedKeys.v28378,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 199), mark41, mark199, template260, [
       (EN.Certificate.SharedKeys.v24240, maskMove383), (EN.Certificate.SharedKeys.v28379,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 200), mark41, mark200, template260, [
       (EN.Certificate.SharedKeys.v24259, maskMove383), (EN.Certificate.SharedKeys.v28380,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 201), mark41, mark201, template260, [
       (EN.Certificate.SharedKeys.v24258, maskMove383), (EN.Certificate.SharedKeys.v28381,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 202), mark41, mark202, template260, [
       (EN.Certificate.SharedKeys.v24257, maskMove383), (EN.Certificate.SharedKeys.v28368,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 203), mark41, mark203, template260, [
       (EN.Certificate.SharedKeys.v24246, maskMove383), (EN.Certificate.SharedKeys.v28385,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 204), mark41, mark204, template260, [
       (EN.Certificate.SharedKeys.v24260, maskMove383), (EN.Certificate.SharedKeys.v28386,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 205), mark41, mark205, template260, [
       (EN.Certificate.SharedKeys.v24247, maskMove384), (EN.Certificate.SharedKeys.v28382,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 206), mark41, mark206, template260, [
       (EN.Certificate.SharedKeys.v24261, maskMove383), (EN.Certificate.SharedKeys.v28384,
       maskMove1132)]⟩,
     ⟨(blockIndex 41), (blockIndex 207), mark41, mark207, template261, [
       (EN.Certificate.SharedKeys.v25817, maskMove392), (EN.Certificate.SharedKeys.v29003,
       maskMove1143)]⟩,
     ⟨(blockIndex 41), (blockIndex 208), mark41, mark208, template261, [
       (EN.Certificate.SharedKeys.v25787, maskMove392), (EN.Certificate.SharedKeys.v29004,
       maskMove1143)]⟩,
     ⟨(blockIndex 41), (blockIndex 209), mark41, mark209, template261, [
       (EN.Certificate.SharedKeys.v25819, maskMove392), (EN.Certificate.SharedKeys.v29005,
       maskMove1143)]⟩,
     ⟨(blockIndex 41), (blockIndex 210), mark41, mark210, template261, [
       (EN.Certificate.SharedKeys.v25818, maskMove392), (EN.Certificate.SharedKeys.v29006,
       maskMove1143)]⟩,
     ⟨(blockIndex 41), (blockIndex 211), mark41, mark211, template261, [
       (EN.Certificate.SharedKeys.v25796, maskMove392), (EN.Certificate.SharedKeys.v29011,
       maskMove1143)]⟩,
     ⟨(blockIndex 41), (blockIndex 212), mark41, mark212, template261, [
       (EN.Certificate.SharedKeys.v25821, maskMove392), (EN.Certificate.SharedKeys.v29012,
       maskMove1143)]⟩,
     ⟨(blockIndex 41), (blockIndex 213), mark41, mark213, template261, [
       (EN.Certificate.SharedKeys.v25820, maskMove392), (EN.Certificate.SharedKeys.v29007,
       maskMove1143)]⟩,
     ⟨(blockIndex 41), (blockIndex 214), mark41, mark214, template261, [
       (EN.Certificate.SharedKeys.v25804, maskMove392), (EN.Certificate.SharedKeys.v29008,
       maskMove1143)]⟩,
     ⟨(blockIndex 41), (blockIndex 215), mark41, mark215, template261, [
       (EN.Certificate.SharedKeys.v25822, maskMove392), (EN.Certificate.SharedKeys.v29010,
       maskMove1143)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6496
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6528


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 216), mark41, mark216, template262, [
      (EN.Certificate.SharedKeys.v26481, maskMove395), (EN.Certificate.SharedKeys.v29046,
      maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 217), mark41, mark217, template262, [
       (EN.Certificate.SharedKeys.v26462, maskMove395), (EN.Certificate.SharedKeys.v29047,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 218), mark41, mark218, template262, [
       (EN.Certificate.SharedKeys.v26484, maskMove395), (EN.Certificate.SharedKeys.v29048,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 219), mark41, mark219, template262, [
       (EN.Certificate.SharedKeys.v26483, maskMove395), (EN.Certificate.SharedKeys.v29049,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 220), mark41, mark220, template262, [
       (EN.Certificate.SharedKeys.v26482, maskMove395), (EN.Certificate.SharedKeys.v29040,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 221), mark41, mark221, template262, [
       (EN.Certificate.SharedKeys.v26469, maskMove395), (EN.Certificate.SharedKeys.v29054,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 222), mark41, mark222, template262, [
       (EN.Certificate.SharedKeys.v26486, maskMove395), (EN.Certificate.SharedKeys.v29055,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 223), mark41, mark223, template262, [
       (EN.Certificate.SharedKeys.v26485, maskMove395), (EN.Certificate.SharedKeys.v29050,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 224), mark41, mark224, template262, [
       (EN.Certificate.SharedKeys.v26470, maskMove396), (EN.Certificate.SharedKeys.v29051,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 225), mark41, mark225, template262, [
       (EN.Certificate.SharedKeys.v26487, maskMove395), (EN.Certificate.SharedKeys.v29053,
       maskMove1146)]⟩,
     ⟨(blockIndex 41), (blockIndex 226), mark41, mark226, template263, [
       (EN.Certificate.SharedKeys.v26017, maskMove502), (EN.Certificate.SharedKeys.v29116,
       maskMove1246)]⟩,
     ⟨(blockIndex 41), (blockIndex 227), mark41, mark227, template263, [
       (EN.Certificate.SharedKeys.v25987, maskMove502), (EN.Certificate.SharedKeys.v29110,
       maskMove1246)]⟩,
     ⟨(blockIndex 41), (blockIndex 228), mark41, mark228, template263, [
       (EN.Certificate.SharedKeys.v26008, maskMove502), (EN.Certificate.SharedKeys.v29117,
       maskMove1246)]⟩,
     ⟨(blockIndex 41), (blockIndex 229), mark41, mark229, template263, [
       (EN.Certificate.SharedKeys.v26013, maskMove502), (EN.Certificate.SharedKeys.v29118,
       maskMove1246)]⟩,
     ⟨(blockIndex 41), (blockIndex 230), mark41, mark230, template263, [
       (EN.Certificate.SharedKeys.v25995, maskMove502), (EN.Certificate.SharedKeys.v29119,
       maskMove1246)]⟩,
     ⟨(blockIndex 41), (blockIndex 231), mark41, mark231, template263, [
       (EN.Certificate.SharedKeys.v26019, maskMove502), (EN.Certificate.SharedKeys.v29121,
       maskMove1246)]⟩,
     ⟨(blockIndex 41), (blockIndex 232), mark41, mark232, template263, [
       (EN.Certificate.SharedKeys.v26018, maskMove502), (EN.Certificate.SharedKeys.v29086,
       maskMove1246)]⟩,
     ⟨(blockIndex 41), (blockIndex 233), mark41, mark233, template263, [
       (EN.Certificate.SharedKeys.v26020, maskMove502), (EN.Certificate.SharedKeys.v29103,
       maskMove1246)]⟩,
     ⟨(blockIndex 41), (blockIndex 234), mark41, mark234, template264, [
       (EN.Certificate.SharedKeys.v26582, maskMove504), (EN.Certificate.SharedKeys.v29182,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 235), mark41, mark235, template264, [
       (EN.Certificate.SharedKeys.v26547, maskMove504), (EN.Certificate.SharedKeys.v29176,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 236), mark41, mark236, template264, [
       (EN.Certificate.SharedKeys.v26577, maskMove504), (EN.Certificate.SharedKeys.v29183,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 237), mark41, mark237, template264, [
       (EN.Certificate.SharedKeys.v26583, maskMove504), (EN.Certificate.SharedKeys.v29184,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 238), mark41, mark238, template264, [
       (EN.Certificate.SharedKeys.v26571, maskMove504), (EN.Certificate.SharedKeys.v29142,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 239), mark41, mark239, template264, [
       (EN.Certificate.SharedKeys.v26556, maskMove504), (EN.Certificate.SharedKeys.v29185,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 240), mark41, mark240, template264, [
       (EN.Certificate.SharedKeys.v26586, maskMove504), (EN.Certificate.SharedKeys.v29187,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 241), mark41, mark241, template264, [
       (EN.Certificate.SharedKeys.v26584, maskMove504), (EN.Certificate.SharedKeys.v29152,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 242), mark41, mark242, template264, [
       (EN.Certificate.SharedKeys.v26585, maskMove504), (EN.Certificate.SharedKeys.v29169,
       maskMove1249)]⟩,
     ⟨(blockIndex 41), (blockIndex 243), mark41, mark243, template265, [
       (EN.Certificate.SharedKeys.v28145, maskMove513), (EN.Certificate.SharedKeys.v29392,
       maskMove1256)]⟩,
     ⟨(blockIndex 41), (blockIndex 244), mark41, mark244, template265, [
       (EN.Certificate.SharedKeys.v28136, maskMove513), (EN.Certificate.SharedKeys.v29386,
       maskMove1256)]⟩,
     ⟨(blockIndex 41), (blockIndex 245), mark41, mark245, template265, [
       (EN.Certificate.SharedKeys.v28146, maskMove513), (EN.Certificate.SharedKeys.v29393,
       maskMove1256)]⟩,
     ⟨(blockIndex 41), (blockIndex 246), mark41, mark246, template265, [
       (EN.Certificate.SharedKeys.v28147, maskMove513), (EN.Certificate.SharedKeys.v29394,
       maskMove1256)]⟩,
     ⟨(blockIndex 41), (blockIndex 247), mark41, mark247, template265, [
       (EN.Certificate.SharedKeys.v28151, maskMove513), (EN.Certificate.SharedKeys.v29395,
       maskMove1256)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6528
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6560


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 248), mark41, mark248, template265, [
      (EN.Certificate.SharedKeys.v28153, maskMove513), (EN.Certificate.SharedKeys.v29397,
      maskMove1256)]⟩,
     ⟨(blockIndex 41), (blockIndex 249), mark41, mark249, template265, [
       (EN.Certificate.SharedKeys.v28148, maskMove513), (EN.Certificate.SharedKeys.v29352,
       maskMove1256)]⟩,
     ⟨(blockIndex 41), (blockIndex 250), mark41, mark250, template265, [
       (EN.Certificate.SharedKeys.v28149, maskMove513), (EN.Certificate.SharedKeys.v29362,
       maskMove1256)]⟩,
     ⟨(blockIndex 41), (blockIndex 251), mark41, mark251, template265, [
       (EN.Certificate.SharedKeys.v28150, maskMove513), (EN.Certificate.SharedKeys.v29379,
       maskMove1256)]⟩,
     ⟨(blockIndex 41), (blockIndex 252), mark41, mark252, template266, [
       (EN.Certificate.SharedKeys.v28211, maskMove515), (EN.Certificate.SharedKeys.v29470,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 253), mark41, mark253, template266, [
       (EN.Certificate.SharedKeys.v28202, maskMove515), (EN.Certificate.SharedKeys.v29464,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 254), mark41, mark254, template266, [
       (EN.Certificate.SharedKeys.v28212, maskMove515), (EN.Certificate.SharedKeys.v29471,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 255), mark41, mark255, template266, [
       (EN.Certificate.SharedKeys.v28213, maskMove515), (EN.Certificate.SharedKeys.v29472,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 256), mark41, mark256, template266, [
       (EN.Certificate.SharedKeys.v28192, maskMove515), (EN.Certificate.SharedKeys.v29419,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 257), mark41, mark257, template266, [
       (EN.Certificate.SharedKeys.v28217, maskMove515), (EN.Certificate.SharedKeys.v29473,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 258), mark41, mark258, template266, [
       (EN.Certificate.SharedKeys.v28219, maskMove515), (EN.Certificate.SharedKeys.v29475,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 259), mark41, mark259, template266, [
       (EN.Certificate.SharedKeys.v28214, maskMove515), (EN.Certificate.SharedKeys.v29430,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 260), mark41, mark260, template266, [
       (EN.Certificate.SharedKeys.v28215, maskMove515), (EN.Certificate.SharedKeys.v29440,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 261), mark41, mark261, template266, [
       (EN.Certificate.SharedKeys.v28216, maskMove515), (EN.Certificate.SharedKeys.v29457,
       maskMove1258)]⟩,
     ⟨(blockIndex 41), (blockIndex 262), mark41, mark262, template267, [
       (EN.Certificate.SharedKeys.v26151, maskMove551), (EN.Certificate.SharedKeys.v29248,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 263), mark41, mark263, template267, [
       (EN.Certificate.SharedKeys.v26112, maskMove551), (EN.Certificate.SharedKeys.v29242,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 264), mark41, mark264, template267, [
       (EN.Certificate.SharedKeys.v26142, maskMove551), (EN.Certificate.SharedKeys.v29249,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 265), mark41, mark265, template267, [
       (EN.Certificate.SharedKeys.v26147, maskMove551), (EN.Certificate.SharedKeys.v29250,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 266), mark41, mark266, template267, [
       (EN.Certificate.SharedKeys.v26129, maskMove551), (EN.Certificate.SharedKeys.v29251,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 267), mark41, mark267, template267, [
       (EN.Certificate.SharedKeys.v26153, maskMove551), (EN.Certificate.SharedKeys.v29253,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 268), mark41, mark268, template267, [
       (EN.Certificate.SharedKeys.v26121, maskMove551), (EN.Certificate.SharedKeys.v29208,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 269), mark41, mark269, template267, [
       (EN.Certificate.SharedKeys.v26152, maskMove551), (EN.Certificate.SharedKeys.v29218,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 270), mark41, mark270, template267, [
       (EN.Certificate.SharedKeys.v26154, maskMove551), (EN.Certificate.SharedKeys.v29235,
       maskMove1320)]⟩,
     ⟨(blockIndex 41), (blockIndex 271), mark41, mark271, template268, [
       (EN.Certificate.SharedKeys.v26703, maskMove553), (EN.Certificate.SharedKeys.v29326,
       maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 272), mark41, mark272, template268, [
       (EN.Certificate.SharedKeys.v26658, maskMove553), (EN.Certificate.SharedKeys.v29320,
       maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 273), mark41, mark273, template268, [
       (EN.Certificate.SharedKeys.v26698, maskMove553), (EN.Certificate.SharedKeys.v29327,
       maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 274), mark41, mark274, template268, [
       (EN.Certificate.SharedKeys.v26704, maskMove553), (EN.Certificate.SharedKeys.v29328,
       maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 275), mark41, mark275, template268, [
       (EN.Certificate.SharedKeys.v26692, maskMove553), (EN.Certificate.SharedKeys.v29275,
       maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 276), mark41, mark276, template268, [
       (EN.Certificate.SharedKeys.v26677, maskMove553), (EN.Certificate.SharedKeys.v29329,
       maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 277), mark41, mark277, template268, [
       (EN.Certificate.SharedKeys.v26707, maskMove553), (EN.Certificate.SharedKeys.v29331,
       maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 278), mark41, mark278, template268, [
       (EN.Certificate.SharedKeys.v26668, maskMove553), (EN.Certificate.SharedKeys.v29286,
       maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 279), mark41, mark279, template268, [
       (EN.Certificate.SharedKeys.v26705, maskMove553), (EN.Certificate.SharedKeys.v29296,
       maskMove1322)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6560
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6592


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 280), mark41, mark280, template268, [
      (EN.Certificate.SharedKeys.v26706, maskMove553), (EN.Certificate.SharedKeys.v29313,
      maskMove1322)]⟩,
     ⟨(blockIndex 41), (blockIndex 281), mark41, mark281, template269, [
       (EN.Certificate.SharedKeys.v28930, maskMove560), (EN.Certificate.SharedKeys.v29548,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 282), mark41, mark282, template269, [
       (EN.Certificate.SharedKeys.v28920, maskMove560), (EN.Certificate.SharedKeys.v29542,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 283), mark41, mark283, template269, [
       (EN.Certificate.SharedKeys.v28931, maskMove560), (EN.Certificate.SharedKeys.v29549,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 284), mark41, mark284, template269, [
       (EN.Certificate.SharedKeys.v28932, maskMove560), (EN.Certificate.SharedKeys.v29550,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 285), mark41, mark285, template269, [
       (EN.Certificate.SharedKeys.v28936, maskMove560), (EN.Certificate.SharedKeys.v29551,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 286), mark41, mark286, template269, [
       (EN.Certificate.SharedKeys.v28938, maskMove560), (EN.Certificate.SharedKeys.v29553,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 287), mark41, mark287, template269, [
       (EN.Certificate.SharedKeys.v28933, maskMove560), (EN.Certificate.SharedKeys.v29508,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 288), mark41, mark288, template269, [
       (EN.Certificate.SharedKeys.v28924, maskMove561), (EN.Certificate.SharedKeys.v29497,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 289), mark41, mark289, template269, [
       (EN.Certificate.SharedKeys.v28934, maskMove560), (EN.Certificate.SharedKeys.v29518,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 290), mark41, mark290, template269, [
       (EN.Certificate.SharedKeys.v28935, maskMove560), (EN.Certificate.SharedKeys.v29535,
       maskMove1330)]⟩,
     ⟨(blockIndex 41), (blockIndex 291), mark41, mark291, template270, [
       (EN.Certificate.SharedKeys.v28976, maskMove563), (EN.Certificate.SharedKeys.v29639,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 292), mark41, mark292, template270, [
       (EN.Certificate.SharedKeys.v28966, maskMove563), (EN.Certificate.SharedKeys.v29633,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 293), mark41, mark293, template270, [
       (EN.Certificate.SharedKeys.v28977, maskMove563), (EN.Certificate.SharedKeys.v29640,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 294), mark41, mark294, template270, [
       (EN.Certificate.SharedKeys.v28978, maskMove563), (EN.Certificate.SharedKeys.v29641,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 295), mark41, mark295, template270, [
       (EN.Certificate.SharedKeys.v28959, maskMove563), (EN.Certificate.SharedKeys.v29576,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 296), mark41, mark296, template270, [
       (EN.Certificate.SharedKeys.v28982, maskMove563), (EN.Certificate.SharedKeys.v29642,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 297), mark41, mark297, template270, [
       (EN.Certificate.SharedKeys.v28984, maskMove563), (EN.Certificate.SharedKeys.v29644,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 298), mark41, mark298, template270, [
       (EN.Certificate.SharedKeys.v28979, maskMove563), (EN.Certificate.SharedKeys.v29599,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 299), mark41, mark299, template270, [
       (EN.Certificate.SharedKeys.v28970, maskMove564), (EN.Certificate.SharedKeys.v29588,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 300), mark41, mark300, template270, [
       (EN.Certificate.SharedKeys.v28980, maskMove563), (EN.Certificate.SharedKeys.v29609,
       maskMove1335)]⟩,
     ⟨(blockIndex 41), (blockIndex 301), mark41, mark301, template270, [
       (EN.Certificate.SharedKeys.v28981, maskMove563), (EN.Certificate.SharedKeys.v29626,
       maskMove1335)]⟩,
     ⟨(blockIndex 42), (blockIndex 42), mark42, mark42, template209, [
       (EN.Certificate.SharedKeys.v01529, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 43), mark42, mark43, template210, [
       (EN.Certificate.SharedKeys.v05218, maskMove16)]⟩,
     ⟨(blockIndex 42), (blockIndex 44), mark42, mark44, template209, [
       (EN.Certificate.SharedKeys.v01546, maskMove1)]⟩,
     ⟨(blockIndex 42), (blockIndex 45), mark42, mark45, template210, [
       (EN.Certificate.SharedKeys.v05232, maskMove16)]⟩,
     ⟨(blockIndex 42), (blockIndex 46), mark42, mark46, template209, [
       (EN.Certificate.SharedKeys.v01566, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 47), mark42, mark47, template210, [
       (EN.Certificate.SharedKeys.v05239, maskMove16)]⟩,
     ⟨(blockIndex 42), (blockIndex 48), mark42, mark48, template209, [
       (EN.Certificate.SharedKeys.v01587, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 49), mark42, mark49, template210, [
       (EN.Certificate.SharedKeys.v05246, maskMove16)]⟩,
     ⟨(blockIndex 42), (blockIndex 50), mark42, mark50, template209, [
       (EN.Certificate.SharedKeys.v01608, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 51), mark42, mark51, template210, [
       (EN.Certificate.SharedKeys.v05260, maskMove16)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6592
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6624


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 52), mark42, mark52, template210, [
      (EN.Certificate.SharedKeys.v05253, maskMove16)]⟩,
     ⟨(blockIndex 42), (blockIndex 53), mark42, mark53, template211, [
       (EN.Certificate.SharedKeys.v05696, maskMove17)]⟩,
     ⟨(blockIndex 42), (blockIndex 54), mark42, mark54, template211, [
       (EN.Certificate.SharedKeys.v05691, maskMove18)]⟩,
     ⟨(blockIndex 42), (blockIndex 55), mark42, mark55, template211, [
       (EN.Certificate.SharedKeys.v05703, maskMove18)]⟩,
     ⟨(blockIndex 42), (blockIndex 56), mark42, mark56, template211, [
       (EN.Certificate.SharedKeys.v05717, maskMove18)]⟩,
     ⟨(blockIndex 42), (blockIndex 57), mark42, mark57, template211, [
       (EN.Certificate.SharedKeys.v05710, maskMove18)]⟩,
     ⟨(blockIndex 42), (blockIndex 58), mark42, mark58, template211, [
       (EN.Certificate.SharedKeys.v05724, maskMove18)]⟩,
     ⟨(blockIndex 42), (blockIndex 59), mark42, mark59, template211, [
       (EN.Certificate.SharedKeys.v05738, maskMove18)]⟩,
     ⟨(blockIndex 42), (blockIndex 60), mark42, mark60, template211, [
       (EN.Certificate.SharedKeys.v05731, maskMove18)]⟩,
     ⟨(blockIndex 42), (blockIndex 61), mark42, mark61, template212, [
       (EN.Certificate.SharedKeys.v06414, maskMove19)]⟩,
     ⟨(blockIndex 42), (blockIndex 62), mark42, mark62, template212, [
       (EN.Certificate.SharedKeys.v06463, maskMove19)]⟩,
     ⟨(blockIndex 42), (blockIndex 63), mark42, mark63, template212, [
       (EN.Certificate.SharedKeys.v06470, maskMove19)]⟩,
     ⟨(blockIndex 42), (blockIndex 64), mark42, mark64, template212, [
       (EN.Certificate.SharedKeys.v06477, maskMove19)]⟩,
     ⟨(blockIndex 42), (blockIndex 65), mark42, mark65, template212, [
       (EN.Certificate.SharedKeys.v06484, maskMove19)]⟩,
     ⟨(blockIndex 42), (blockIndex 66), mark42, mark66, template212, [
       (EN.Certificate.SharedKeys.v06498, maskMove19)]⟩,
     ⟨(blockIndex 42), (blockIndex 67), mark42, mark67, template212, [
       (EN.Certificate.SharedKeys.v06491, maskMove19)]⟩,
     ⟨(blockIndex 42), (blockIndex 68), mark42, mark68, template212, [
       (EN.Certificate.SharedKeys.v06505, maskMove19)]⟩,
     ⟨(blockIndex 42), (blockIndex 69), mark42, mark69, template213, [
       (EN.Certificate.SharedKeys.v06821, maskMove20)]⟩,
     ⟨(blockIndex 42), (blockIndex 70), mark42, mark70, template213, [
       (EN.Certificate.SharedKeys.v06859, maskMove20)]⟩,
     ⟨(blockIndex 42), (blockIndex 71), mark42, mark71, template213, [
       (EN.Certificate.SharedKeys.v06872, maskMove20)]⟩,
     ⟨(blockIndex 42), (blockIndex 72), mark42, mark72, template213, [
       (EN.Certificate.SharedKeys.v06879, maskMove20)]⟩,
     ⟨(blockIndex 42), (blockIndex 73), mark42, mark73, template213, [
       (EN.Certificate.SharedKeys.v06865, maskMove21)]⟩,
     ⟨(blockIndex 42), (blockIndex 74), mark42, mark74, template213, [
       (EN.Certificate.SharedKeys.v06886, maskMove20)]⟩,
     ⟨(blockIndex 42), (blockIndex 75), mark42, mark75, template213, [
       (EN.Certificate.SharedKeys.v06900, maskMove20)]⟩,
     ⟨(blockIndex 42), (blockIndex 76), mark42, mark76, template213, [
       (EN.Certificate.SharedKeys.v06893, maskMove20)]⟩,
     ⟨(blockIndex 42), (blockIndex 77), mark42, mark77, template213, [
       (EN.Certificate.SharedKeys.v06907, maskMove20)]⟩,
     ⟨(blockIndex 42), (blockIndex 80), mark42, mark80, template214, [
       (EN.Certificate.SharedKeys.v01528, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 81), mark42, mark81, template215, [
       (EN.Certificate.SharedKeys.v05307, maskMove22)]⟩,
     ⟨(blockIndex 42), (blockIndex 82), mark42, mark82, template214, [
       (EN.Certificate.SharedKeys.v01547, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 83), mark42, mark83, template215, [
       (EN.Certificate.SharedKeys.v05230, maskMove22)]⟩,
     ⟨(blockIndex 42), (blockIndex 84), mark42, mark84, template214, [
       (EN.Certificate.SharedKeys.v01565, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 85), mark42, mark85, template215, [
       (EN.Certificate.SharedKeys.v05314, maskMove22)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6624
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6656


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 86), mark42, mark86, template214, [
      (EN.Certificate.SharedKeys.v01586, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 87), mark42, mark87, template215, [
       (EN.Certificate.SharedKeys.v05335, maskMove22)]⟩,
     ⟨(blockIndex 42), (blockIndex 88), mark42, mark88, template214, [
       (EN.Certificate.SharedKeys.v01607, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 89), mark42, mark89, template215, [
       (EN.Certificate.SharedKeys.v05321, maskMove22)]⟩,
     ⟨(blockIndex 42), (blockIndex 90), mark42, mark90, template215, [
       (EN.Certificate.SharedKeys.v05328, maskMove22)]⟩,
     ⟨(blockIndex 42), (blockIndex 91), mark42, mark91, template216, [
       (EN.Certificate.SharedKeys.v05707, maskMove23)]⟩,
     ⟨(blockIndex 42), (blockIndex 92), mark42, mark92, template216, [
       (EN.Certificate.SharedKeys.v05743, maskMove24)]⟩,
     ⟨(blockIndex 42), (blockIndex 93), mark42, mark93, template216, [
       (EN.Certificate.SharedKeys.v05701, maskMove24)]⟩,
     ⟨(blockIndex 42), (blockIndex 94), mark42, mark94, template216, [
       (EN.Certificate.SharedKeys.v05755, maskMove24)]⟩,
     ⟨(blockIndex 42), (blockIndex 95), mark42, mark95, template216, [
       (EN.Certificate.SharedKeys.v05749, maskMove23)]⟩,
     ⟨(blockIndex 42), (blockIndex 96), mark42, mark96, template216, [
       (EN.Certificate.SharedKeys.v05776, maskMove24)]⟩,
     ⟨(blockIndex 42), (blockIndex 97), mark42, mark97, template216, [
       (EN.Certificate.SharedKeys.v05762, maskMove24)]⟩,
     ⟨(blockIndex 42), (blockIndex 98), mark42, mark98, template216, [
       (EN.Certificate.SharedKeys.v05769, maskMove24)]⟩,
     ⟨(blockIndex 42), (blockIndex 99), mark42, mark99, template217, [
       (EN.Certificate.SharedKeys.v06419, maskMove25)]⟩,
     ⟨(blockIndex 42), (blockIndex 100), mark42, mark100, template217, [
       (EN.Certificate.SharedKeys.v06510, maskMove25)]⟩,
     ⟨(blockIndex 42), (blockIndex 101), mark42, mark101, template217, [
       (EN.Certificate.SharedKeys.v06468, maskMove25)]⟩,
     ⟨(blockIndex 42), (blockIndex 102), mark42, mark102, template217, [
       (EN.Certificate.SharedKeys.v06517, maskMove25)]⟩,
     ⟨(blockIndex 42), (blockIndex 103), mark42, mark103, template217, [
       (EN.Certificate.SharedKeys.v06538, maskMove25)]⟩,
     ⟨(blockIndex 42), (blockIndex 104), mark42, mark104, template217, [
       (EN.Certificate.SharedKeys.v06524, maskMove25)]⟩,
     ⟨(blockIndex 42), (blockIndex 105), mark42, mark105, template217, [
       (EN.Certificate.SharedKeys.v06531, maskMove25)]⟩,
     ⟨(blockIndex 42), (blockIndex 106), mark42, mark106, template217, [
       (EN.Certificate.SharedKeys.v06545, maskMove25)]⟩,
     ⟨(blockIndex 42), (blockIndex 107), mark42, mark107, template218, [
       (EN.Certificate.SharedKeys.v06826, maskMove26)]⟩,
     ⟨(blockIndex 42), (blockIndex 108), mark42, mark108, template218, [
       (EN.Certificate.SharedKeys.v06912, maskMove26)]⟩,
     ⟨(blockIndex 42), (blockIndex 109), mark42, mark109, template218, [
       (EN.Certificate.SharedKeys.v06870, maskMove26)]⟩,
     ⟨(blockIndex 42), (blockIndex 110), mark42, mark110, template218, [
       (EN.Certificate.SharedKeys.v06918, maskMove26)]⟩,
     ⟨(blockIndex 42), (blockIndex 111), mark42, mark111, template218, [
       (EN.Certificate.SharedKeys.v06870, maskMove27)]⟩,
     ⟨(blockIndex 42), (blockIndex 112), mark42, mark112, template218, [
       (EN.Certificate.SharedKeys.v06931, maskMove26)]⟩,
     ⟨(blockIndex 42), (blockIndex 113), mark42, mark113, template218, [
       (EN.Certificate.SharedKeys.v06924, maskMove26)]⟩,
     ⟨(blockIndex 42), (blockIndex 114), mark42, mark114, template218, [
       (EN.Certificate.SharedKeys.v06924, maskMove27)]⟩,
     ⟨(blockIndex 42), (blockIndex 115), mark42, mark115, template218, [
       (EN.Certificate.SharedKeys.v06937, maskMove26)]⟩,
     ⟨(blockIndex 42), (blockIndex 116), mark42, mark116, template219, [
       (EN.Certificate.SharedKeys.v08355, maskMove28)]⟩,
     ⟨(blockIndex 42), (blockIndex 117), mark42, mark117, template219, [
       (EN.Certificate.SharedKeys.v08342, maskMove28)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6656
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6688


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 118), mark42, mark118, template219, [
      (EN.Certificate.SharedKeys.v08348, maskMove29)]⟩,
     ⟨(blockIndex 42), (blockIndex 119), mark42, mark119, template219, [
       (EN.Certificate.SharedKeys.v08362, maskMove28)]⟩,
     ⟨(blockIndex 42), (blockIndex 120), mark42, mark120, template219, [
       (EN.Certificate.SharedKeys.v08369, maskMove28)]⟩,
     ⟨(blockIndex 42), (blockIndex 121), mark42, mark121, template219, [
       (EN.Certificate.SharedKeys.v08383, maskMove28)]⟩,
     ⟨(blockIndex 42), (blockIndex 122), mark42, mark122, template219, [
       (EN.Certificate.SharedKeys.v08376, maskMove28)]⟩,
     ⟨(blockIndex 42), (blockIndex 123), mark42, mark123, template219, [
       (EN.Certificate.SharedKeys.v08390, maskMove28)]⟩,
     ⟨(blockIndex 42), (blockIndex 124), mark42, mark124, template220, [
       (EN.Certificate.SharedKeys.v08492, maskMove30)]⟩,
     ⟨(blockIndex 42), (blockIndex 125), mark42, mark125, template220, [
       (EN.Certificate.SharedKeys.v08482, maskMove34)]⟩,
     ⟨(blockIndex 42), (blockIndex 126), mark42, mark126, template220, [
       (EN.Certificate.SharedKeys.v08487, maskMove35)]⟩,
     ⟨(blockIndex 42), (blockIndex 127), mark42, mark127, template220, [
       (EN.Certificate.SharedKeys.v08498, maskMove34)]⟩,
     ⟨(blockIndex 42), (blockIndex 128), mark42, mark128, template220, [
       (EN.Certificate.SharedKeys.v08492, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 129), mark42, mark129, template220, [
       (EN.Certificate.SharedKeys.v08505, maskMove34)]⟩,
     ⟨(blockIndex 42), (blockIndex 130), mark42, mark130, template220, [
       (EN.Certificate.SharedKeys.v08512, maskMove34)]⟩,
     ⟨(blockIndex 42), (blockIndex 131), mark42, mark131, template220, [
       (EN.Certificate.SharedKeys.v08505, maskMove36)]⟩,
     ⟨(blockIndex 42), (blockIndex 132), mark42, mark132, template220, [
       (EN.Certificate.SharedKeys.v08512, maskMove36)]⟩,
     ⟨(blockIndex 42), (blockIndex 133), mark42, mark133, template221, [
       (EN.Certificate.SharedKeys.v09187, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 134), mark42, mark134, template221, [
       (EN.Certificate.SharedKeys.v09220, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 135), mark42, mark135, template221, [
       (EN.Certificate.SharedKeys.v09226, maskMove39)]⟩,
     ⟨(blockIndex 42), (blockIndex 136), mark42, mark136, template221, [
       (EN.Certificate.SharedKeys.v09233, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 137), mark42, mark137, template221, [
       (EN.Certificate.SharedKeys.v09247, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 138), mark42, mark138, template221, [
       (EN.Certificate.SharedKeys.v09254, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 139), mark42, mark139, template221, [
       (EN.Certificate.SharedKeys.v09240, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 140), mark42, mark140, template221, [
       (EN.Certificate.SharedKeys.v09261, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 141), mark42, mark141, template221, [
       (EN.Certificate.SharedKeys.v09268, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 142), mark42, mark142, template222, [
       (EN.Certificate.SharedKeys.v09372, maskMove40)]⟩,
     ⟨(blockIndex 42), (blockIndex 143), mark42, mark143, template222, [
       (EN.Certificate.SharedKeys.v09405, maskMove40)]⟩,
     ⟨(blockIndex 42), (blockIndex 144), mark42, mark144, template222, [
       (EN.Certificate.SharedKeys.v09410, maskMove41)]⟩,
     ⟨(blockIndex 42), (blockIndex 145), mark42, mark145, template222, [
       (EN.Certificate.SharedKeys.v09416, maskMove40)]⟩,
     ⟨(blockIndex 42), (blockIndex 146), mark42, mark146, template222, [
       (EN.Certificate.SharedKeys.v09372, maskMove42)]⟩,
     ⟨(blockIndex 42), (blockIndex 147), mark42, mark147, template222, [
       (EN.Certificate.SharedKeys.v09428, maskMove40)]⟩,
     ⟨(blockIndex 42), (blockIndex 148), mark42, mark148, template222, [
       (EN.Certificate.SharedKeys.v09435, maskMove40)]⟩,
     ⟨(blockIndex 42), (blockIndex 149), mark42, mark149, template222, [
       (EN.Certificate.SharedKeys.v09422, maskMove40)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6688
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6720


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 150), mark42, mark150, template222, [
      (EN.Certificate.SharedKeys.v09428, maskMove42)]⟩,
     ⟨(blockIndex 42), (blockIndex 151), mark42, mark151, template222, [
       (EN.Certificate.SharedKeys.v09435, maskMove42)]⟩,
     ⟨(blockIndex 42), (blockIndex 152), mark42, mark152, template223, [
       (EN.Certificate.SharedKeys.v01469, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 153), mark42, mark153, template224, [
       (EN.Certificate.SharedKeys.v07111, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 154), mark42, mark154, template223, [
       (EN.Certificate.SharedKeys.v01527, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 155), mark42, mark155, template224, [
       (EN.Certificate.SharedKeys.v07157, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 156), mark42, mark156, template223, [
       (EN.Certificate.SharedKeys.v01545, maskMove1)]⟩,
     ⟨(blockIndex 42), (blockIndex 157), mark42, mark157, template224, [
       (EN.Certificate.SharedKeys.v07163, maskMove45)]⟩,
     ⟨(blockIndex 42), (blockIndex 158), mark42, mark158, template223, [
       (EN.Certificate.SharedKeys.v01564, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 159), mark42, mark159, template224, [
       (EN.Certificate.SharedKeys.v07137, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 160), mark42, mark160, template223, [
       (EN.Certificate.SharedKeys.v01585, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 161), mark42, mark161, template224, [
       (EN.Certificate.SharedKeys.v07170, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 162), mark42, mark162, template223, [
       (EN.Certificate.SharedKeys.v01606, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 163), mark42, mark163, template224, [
       (EN.Certificate.SharedKeys.v07177, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 164), mark42, mark164, template224, [
       (EN.Certificate.SharedKeys.v07184, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 165), mark42, mark165, template225, [
       (EN.Certificate.SharedKeys.v07310, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 166), mark42, mark166, template225, [
       (EN.Certificate.SharedKeys.v07358, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 167), mark42, mark167, template225, [
       (EN.Certificate.SharedKeys.v07363, maskMove48)]⟩,
     ⟨(blockIndex 42), (blockIndex 168), mark42, mark168, template225, [
       (EN.Certificate.SharedKeys.v07338, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 169), mark42, mark169, template225, [
       (EN.Certificate.SharedKeys.v07338, maskMove47)]⟩,
     ⟨(blockIndex 42), (blockIndex 170), mark42, mark170, template225, [
       (EN.Certificate.SharedKeys.v07369, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 171), mark42, mark171, template225, [
       (EN.Certificate.SharedKeys.v07375, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 172), mark42, mark172, template225, [
       (EN.Certificate.SharedKeys.v07381, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 173), mark42, mark173, template226, [
       (EN.Certificate.SharedKeys.v07639, maskMove50)]⟩,
     ⟨(blockIndex 42), (blockIndex 174), mark42, mark174, template226, [
       (EN.Certificate.SharedKeys.v07680, maskMove50)]⟩,
     ⟨(blockIndex 42), (blockIndex 175), mark42, mark175, template226, [
       (EN.Certificate.SharedKeys.v07686, maskMove51)]⟩,
     ⟨(blockIndex 42), (blockIndex 176), mark42, mark176, template226, [
       (EN.Certificate.SharedKeys.v07656, maskMove50)]⟩,
     ⟨(blockIndex 42), (blockIndex 177), mark42, mark177, template226, [
       (EN.Certificate.SharedKeys.v07693, maskMove50)]⟩,
     ⟨(blockIndex 42), (blockIndex 178), mark42, mark178, template226, [
       (EN.Certificate.SharedKeys.v07697, maskMove53)]⟩,
     ⟨(blockIndex 42), (blockIndex 179), mark42, mark179, template226, [
       (EN.Certificate.SharedKeys.v07667, maskMove52)]⟩,
     ⟨(blockIndex 42), (blockIndex 180), mark42, mark180, template226, [
       (EN.Certificate.SharedKeys.v07702, maskMove50)]⟩,
     ⟨(blockIndex 42), (blockIndex 181), mark42, mark181, template227, [
       (EN.Certificate.SharedKeys.v07887, maskMove54)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6720
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6752


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 182), mark42, mark182, template227, [
      (EN.Certificate.SharedKeys.v07983, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 183), mark42, mark183, template227, [
       (EN.Certificate.SharedKeys.v07989, maskMove55)]⟩,
     ⟨(blockIndex 42), (blockIndex 184), mark42, mark184, template227, [
       (EN.Certificate.SharedKeys.v07957, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 185), mark42, mark185, template227, [
       (EN.Certificate.SharedKeys.v07925, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 186), mark42, mark186, template227, [
       (EN.Certificate.SharedKeys.v08003, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 187), mark42, mark187, template227, [
       (EN.Certificate.SharedKeys.v08010, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 188), mark42, mark188, template227, [
       (EN.Certificate.SharedKeys.v07996, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 189), mark42, mark189, template227, [
       (EN.Certificate.SharedKeys.v08017, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 190), mark42, mark190, template228, [
       (EN.Certificate.SharedKeys.v09809, maskMove56)]⟩,
     ⟨(blockIndex 42), (blockIndex 191), mark42, mark191, template228, [
       (EN.Certificate.SharedKeys.v09858, maskMove56)]⟩,
     ⟨(blockIndex 42), (blockIndex 192), mark42, mark192, template228, [
       (EN.Certificate.SharedKeys.v09872, maskMove56)]⟩,
     ⟨(blockIndex 42), (blockIndex 193), mark42, mark193, template228, [
       (EN.Certificate.SharedKeys.v09865, maskMove56)]⟩,
     ⟨(blockIndex 42), (blockIndex 194), mark42, mark194, template228, [
       (EN.Certificate.SharedKeys.v09879, maskMove56)]⟩,
     ⟨(blockIndex 42), (blockIndex 195), mark42, mark195, template228, [
       (EN.Certificate.SharedKeys.v09886, maskMove56)]⟩,
     ⟨(blockIndex 42), (blockIndex 196), mark42, mark196, template228, [
       (EN.Certificate.SharedKeys.v09893, maskMove56)]⟩,
     ⟨(blockIndex 42), (blockIndex 197), mark42, mark197, template228, [
       (EN.Certificate.SharedKeys.v09900, maskMove56)]⟩,
     ⟨(blockIndex 42), (blockIndex 198), mark42, mark198, template229, [
       (EN.Certificate.SharedKeys.v10066, maskMove57)]⟩,
     ⟨(blockIndex 42), (blockIndex 199), mark42, mark199, template229, [
       (EN.Certificate.SharedKeys.v10114, maskMove57)]⟩,
     ⟨(blockIndex 42), (blockIndex 200), mark42, mark200, template229, [
       (EN.Certificate.SharedKeys.v10120, maskMove58)]⟩,
     ⟨(blockIndex 42), (blockIndex 201), mark42, mark201, template229, [
       (EN.Certificate.SharedKeys.v10120, maskMove57)]⟩,
     ⟨(blockIndex 42), (blockIndex 202), mark42, mark202, template229, [
       (EN.Certificate.SharedKeys.v10066, maskMove58)]⟩,
     ⟨(blockIndex 42), (blockIndex 203), mark42, mark203, template229, [
       (EN.Certificate.SharedKeys.v10127, maskMove57)]⟩,
     ⟨(blockIndex 42), (blockIndex 204), mark42, mark204, template229, [
       (EN.Certificate.SharedKeys.v10134, maskMove57)]⟩,
     ⟨(blockIndex 42), (blockIndex 205), mark42, mark205, template229, [
       (EN.Certificate.SharedKeys.v10127, maskMove58)]⟩,
     ⟨(blockIndex 42), (blockIndex 206), mark42, mark206, template229, [
       (EN.Certificate.SharedKeys.v10134, maskMove58)]⟩,
     ⟨(blockIndex 42), (blockIndex 207), mark42, mark207, template230, [
       (EN.Certificate.SharedKeys.v10421, maskMove59)]⟩,
     ⟨(blockIndex 42), (blockIndex 208), mark42, mark208, template230, [
       (EN.Certificate.SharedKeys.v10477, maskMove59)]⟩,
     ⟨(blockIndex 42), (blockIndex 209), mark42, mark209, template230, [
       (EN.Certificate.SharedKeys.v10491, maskMove59)]⟩,
     ⟨(blockIndex 42), (blockIndex 210), mark42, mark210, template230, [
       (EN.Certificate.SharedKeys.v10484, maskMove59)]⟩,
     ⟨(blockIndex 42), (blockIndex 211), mark42, mark211, template230, [
       (EN.Certificate.SharedKeys.v10505, maskMove59)]⟩,
     ⟨(blockIndex 42), (blockIndex 212), mark42, mark212, template230, [
       (EN.Certificate.SharedKeys.v10512, maskMove59)]⟩,
     ⟨(blockIndex 42), (blockIndex 213), mark42, mark213, template230, [
       (EN.Certificate.SharedKeys.v10498, maskMove59)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6752
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives6784


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 214), mark42, mark214, template230, [
      (EN.Certificate.SharedKeys.v10519, maskMove59)]⟩,
     ⟨(blockIndex 42), (blockIndex 215), mark42, mark215, template230, [
       (EN.Certificate.SharedKeys.v10526, maskMove59)]⟩,
     ⟨(blockIndex 42), (blockIndex 216), mark42, mark216, template231, [
       (EN.Certificate.SharedKeys.v10741, maskMove60)]⟩,
     ⟨(blockIndex 42), (blockIndex 217), mark42, mark217, template231, [
       (EN.Certificate.SharedKeys.v10796, maskMove60)]⟩,
     ⟨(blockIndex 42), (blockIndex 218), mark42, mark218, template231, [
       (EN.Certificate.SharedKeys.v10802, maskMove61)]⟩,
     ⟨(blockIndex 42), (blockIndex 219), mark42, mark219, template231, [
       (EN.Certificate.SharedKeys.v10802, maskMove60)]⟩,
     ⟨(blockIndex 42), (blockIndex 220), mark42, mark220, template231, [
       (EN.Certificate.SharedKeys.v10741, maskMove61)]⟩,
     ⟨(blockIndex 42), (blockIndex 221), mark42, mark221, template231, [
       (EN.Certificate.SharedKeys.v10814, maskMove60)]⟩,
     ⟨(blockIndex 42), (blockIndex 222), mark42, mark222, template231, [
       (EN.Certificate.SharedKeys.v10821, maskMove60)]⟩,
     ⟨(blockIndex 42), (blockIndex 223), mark42, mark223, template231, [
       (EN.Certificate.SharedKeys.v10808, maskMove60)]⟩,
     ⟨(blockIndex 42), (blockIndex 224), mark42, mark224, template231, [
       (EN.Certificate.SharedKeys.v10814, maskMove61)]⟩,
     ⟨(blockIndex 42), (blockIndex 225), mark42, mark225, template231, [
       (EN.Certificate.SharedKeys.v10821, maskMove61)]⟩,
     ⟨(blockIndex 42), (blockIndex 226), mark42, mark226, template232, [
       (EN.Certificate.SharedKeys.v09821, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 227), mark42, mark227, template232, [
       (EN.Certificate.SharedKeys.v09947, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 228), mark42, mark228, template232, [
       (EN.Certificate.SharedKeys.v09870, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 229), mark42, mark229, template232, [
       (EN.Certificate.SharedKeys.v09912, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 230), mark42, mark230, template232, [
       (EN.Certificate.SharedKeys.v09961, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 231), mark42, mark231, template232, [
       (EN.Certificate.SharedKeys.v09954, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 232), mark42, mark232, template232, [
       (EN.Certificate.SharedKeys.v09968, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 233), mark42, mark233, template232, [
       (EN.Certificate.SharedKeys.v09975, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 234), mark42, mark234, template233, [
       (EN.Certificate.SharedKeys.v10078, maskMove63)]⟩,
     ⟨(blockIndex 42), (blockIndex 235), mark42, mark235, template233, [
       (EN.Certificate.SharedKeys.v10140, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 236), mark42, mark236, template233, [
       (EN.Certificate.SharedKeys.v10119, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 237), mark42, mark237, template233, [
       (EN.Certificate.SharedKeys.v10146, maskMove63)]⟩,
     ⟨(blockIndex 42), (blockIndex 238), mark42, mark238, template233, [
       (EN.Certificate.SharedKeys.v10072, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 239), mark42, mark239, template233, [
       (EN.Certificate.SharedKeys.v10173, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 240), mark42, mark240, template233, [
       (EN.Certificate.SharedKeys.v10166, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 241), mark42, mark241, template233, [
       (EN.Certificate.SharedKeys.v10152, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 242), mark42, mark242, template233, [
       (EN.Certificate.SharedKeys.v10159, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 243), mark42, mark243, template234, [
       (EN.Certificate.SharedKeys.v10433, maskMove65)]⟩,
     ⟨(blockIndex 42), (blockIndex 244), mark42, mark244, template234, [
       (EN.Certificate.SharedKeys.v10580, maskMove65)]⟩,
     ⟨(blockIndex 42), (blockIndex 245), mark42, mark245, template234, [
       (EN.Certificate.SharedKeys.v10489, maskMove65)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives6784
end
end
end
end
