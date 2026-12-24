/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock313.B0000.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block313.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock313MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P055

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
noncomputable section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives1088


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 76), mark7, mark76, template77, [
      (EN.Certificate.SharedKeys.v16270, maskMove171), (EN.Certificate.SharedKeys.v17066,
      maskMove829)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), mark7, mark77, template78, [
       (EN.Certificate.SharedKeys.v16306, maskMove173), (EN.Certificate.SharedKeys.v17088,
       maskMove831)]⟩,
     ⟨(blockIndex 7), (blockIndex 78), mark7, mark78, template78, [
       (EN.Certificate.SharedKeys.v16317, maskMove173), (EN.Certificate.SharedKeys.v17093,
       maskMove831)]⟩,
     ⟨(blockIndex 7), (blockIndex 79), mark7, mark79, template78, [
       (EN.Certificate.SharedKeys.v16318, maskMove173), (EN.Certificate.SharedKeys.v17095,
       maskMove831)]⟩,
     ⟨(blockIndex 7), (blockIndex 80), mark7, mark80, template78, [
       (EN.Certificate.SharedKeys.v16312, maskMove173), (EN.Certificate.SharedKeys.v17082,
       maskMove831)]⟩,
     ⟨(blockIndex 7), (blockIndex 81), mark7, mark81, template78, [
       (EN.Certificate.SharedKeys.v16320, maskMove173), (EN.Certificate.SharedKeys.v17099,
       maskMove831)]⟩,
     ⟨(blockIndex 7), (blockIndex 82), mark7, mark82, template78, [
       (EN.Certificate.SharedKeys.v16319, maskMove173), (EN.Certificate.SharedKeys.v17096,
       maskMove831)]⟩,
     ⟨(blockIndex 7), (blockIndex 83), mark7, mark83, template78, [
       (EN.Certificate.SharedKeys.v16321, maskMove173), (EN.Certificate.SharedKeys.v17097,
       maskMove831)]⟩,
     ⟨(blockIndex 7), (blockIndex 84), mark7, mark84, template79, [
       (EN.Certificate.SharedKeys.v16334, maskMove216), (EN.Certificate.SharedKeys.v17112,
       maskMove860)]⟩,
     ⟨(blockIndex 7), (blockIndex 85), mark7, mark85, template79, [
       (EN.Certificate.SharedKeys.v16333, maskMove216), (EN.Certificate.SharedKeys.v17117,
       maskMove860)]⟩,
     ⟨(blockIndex 7), (blockIndex 86), mark7, mark86, template79, [
       (EN.Certificate.SharedKeys.v16335, maskMove216), (EN.Certificate.SharedKeys.v17119,
       maskMove860)]⟩,
     ⟨(blockIndex 7), (blockIndex 87), mark7, mark87, template79, [
       (EN.Certificate.SharedKeys.v16337, maskMove216), (EN.Certificate.SharedKeys.v17123,
       maskMove860)]⟩,
     ⟨(blockIndex 7), (blockIndex 88), mark7, mark88, template79, [
       (EN.Certificate.SharedKeys.v16336, maskMove216), (EN.Certificate.SharedKeys.v17120,
       maskMove860)]⟩,
     ⟨(blockIndex 7), (blockIndex 89), mark7, mark89, template79, [
       (EN.Certificate.SharedKeys.v16338, maskMove216), (EN.Certificate.SharedKeys.v17121,
       maskMove860)]⟩,
     ⟨(blockIndex 7), (blockIndex 90), mark7, mark90, template80, [
       (EN.Certificate.SharedKeys.v16355, maskMove218), (EN.Certificate.SharedKeys.v17143,
       maskMove862)]⟩,
     ⟨(blockIndex 7), (blockIndex 91), mark7, mark91, template80, [
       (EN.Certificate.SharedKeys.v16360, maskMove218), (EN.Certificate.SharedKeys.v17148,
       maskMove862)]⟩,
     ⟨(blockIndex 7), (blockIndex 92), mark7, mark92, template80, [
       (EN.Certificate.SharedKeys.v16361, maskMove218), (EN.Certificate.SharedKeys.v17150,
       maskMove862)]⟩,
     ⟨(blockIndex 7), (blockIndex 93), mark7, mark93, template80, [
       (EN.Certificate.SharedKeys.v16349, maskMove218), (EN.Certificate.SharedKeys.v17137,
       maskMove862)]⟩,
     ⟨(blockIndex 7), (blockIndex 94), mark7, mark94, template80, [
       (EN.Certificate.SharedKeys.v16364, maskMove218), (EN.Certificate.SharedKeys.v17154,
       maskMove862)]⟩,
     ⟨(blockIndex 7), (blockIndex 95), mark7, mark95, template80, [
       (EN.Certificate.SharedKeys.v16362, maskMove218), (EN.Certificate.SharedKeys.v17151,
       maskMove862)]⟩,
     ⟨(blockIndex 7), (blockIndex 96), mark7, mark96, template80, [
       (EN.Certificate.SharedKeys.v16363, maskMove218), (EN.Certificate.SharedKeys.v17152,
       maskMove862)]⟩,
     ⟨(blockIndex 7), (blockIndex 97), mark7, mark97, template81, [
       (EN.Certificate.SharedKeys.v16551, maskMove226), (EN.Certificate.SharedKeys.v17322,
       maskMove870)]⟩,
     ⟨(blockIndex 7), (blockIndex 98), mark7, mark98, template81, [
       (EN.Certificate.SharedKeys.v16557, maskMove226), (EN.Certificate.SharedKeys.v17328,
       maskMove870)]⟩,
     ⟨(blockIndex 7), (blockIndex 99), mark7, mark99, template81, [
       (EN.Certificate.SharedKeys.v16558, maskMove226), (EN.Certificate.SharedKeys.v17330,
       maskMove870)]⟩,
     ⟨(blockIndex 7), (blockIndex 100), mark7, mark100, template81, [
       (EN.Certificate.SharedKeys.v16562, maskMove226), (EN.Certificate.SharedKeys.v17335,
       maskMove870)]⟩,
     ⟨(blockIndex 7), (blockIndex 101), mark7, mark101, template81, [
       (EN.Certificate.SharedKeys.v16559, maskMove226), (EN.Certificate.SharedKeys.v17331,
       maskMove870)]⟩,
     ⟨(blockIndex 7), (blockIndex 102), mark7, mark102, template81, [
       (EN.Certificate.SharedKeys.v16560, maskMove226), (EN.Certificate.SharedKeys.v17332,
       maskMove870)]⟩,
     ⟨(blockIndex 7), (blockIndex 103), mark7, mark103, template81, [
       (EN.Certificate.SharedKeys.v16561, maskMove226), (EN.Certificate.SharedKeys.v17333,
       maskMove870)]⟩,
     ⟨(blockIndex 7), (blockIndex 104), mark7, mark104, template82, [
       (EN.Certificate.SharedKeys.v16588, maskMove228), (EN.Certificate.SharedKeys.v17361,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 105), mark7, mark105, template82, [
       (EN.Certificate.SharedKeys.v16594, maskMove228), (EN.Certificate.SharedKeys.v17367,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 106), mark7, mark106, template82, [
       (EN.Certificate.SharedKeys.v16595, maskMove228), (EN.Certificate.SharedKeys.v17369,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 107), mark7, mark107, template82, [
       (EN.Certificate.SharedKeys.v16581, maskMove228), (EN.Certificate.SharedKeys.v17354,
       maskMove872)]⟩] (by checked_rfl)

end Representatives1088

namespace Representatives1120


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 108), mark7, mark108, template82, [
      (EN.Certificate.SharedKeys.v16599, maskMove228), (EN.Certificate.SharedKeys.v17374,
      maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 109), mark7, mark109, template82, [
       (EN.Certificate.SharedKeys.v16596, maskMove228), (EN.Certificate.SharedKeys.v17370,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 110), mark7, mark110, template82, [
       (EN.Certificate.SharedKeys.v16597, maskMove228), (EN.Certificate.SharedKeys.v17371,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 111), mark7, mark111, template82, [
       (EN.Certificate.SharedKeys.v16598, maskMove228), (EN.Certificate.SharedKeys.v17372,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 112), mark7, mark112, template100, [
       (EN.Certificate.SharedKeys.v03801, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 113), mark7, mark113, template101, [
       (EN.Certificate.SharedKeys.v16178, maskMove312), (EN.Certificate.SharedKeys.v16775,
       maskMove966)]⟩,
     ⟨(blockIndex 7), (blockIndex 114), mark7, mark114, template100, [
       (EN.Certificate.SharedKeys.v03812, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 115), mark7, mark115, template101, [
       (EN.Certificate.SharedKeys.v16181, maskMove312), (EN.Certificate.SharedKeys.v16784,
       maskMove966)]⟩,
     ⟨(blockIndex 7), (blockIndex 116), mark7, mark116, template100, [
       (EN.Certificate.SharedKeys.v03819, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 117), mark7, mark117, template101, [
       (EN.Certificate.SharedKeys.v16178, maskMove313), (EN.Certificate.SharedKeys.v16780,
       maskMove966)]⟩,
     ⟨(blockIndex 7), (blockIndex 118), mark7, mark118, template100, [
       (EN.Certificate.SharedKeys.v03824, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 119), mark7, mark119, template101, [
       (EN.Certificate.SharedKeys.v16183, maskMove312), (EN.Certificate.SharedKeys.v16786,
       maskMove966)]⟩,
     ⟨(blockIndex 7), (blockIndex 120), mark7, mark120, template101, [
       (EN.Certificate.SharedKeys.v16183, maskMove313), (EN.Certificate.SharedKeys.v16785,
       maskMove966)]⟩,
     ⟨(blockIndex 7), (blockIndex 121), mark7, mark121, template102, [
       (EN.Certificate.SharedKeys.v16188, maskMove314), (EN.Certificate.SharedKeys.v16799,
       maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 122), mark7, mark122, template102, [
       (EN.Certificate.SharedKeys.v16196, maskMove314), (EN.Certificate.SharedKeys.v16808,
       maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 123), mark7, mark123, template102, [
       (EN.Certificate.SharedKeys.v16193, maskMove314), (EN.Certificate.SharedKeys.v16804,
       maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 124), mark7, mark124, template102, [
       (EN.Certificate.SharedKeys.v16193, maskMove315), (EN.Certificate.SharedKeys.v16794,
       maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 125), mark7, mark125, template102, [
       (EN.Certificate.SharedKeys.v16198, maskMove314), (EN.Certificate.SharedKeys.v16810,
       maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 126), mark7, mark126, template102, [
       (EN.Certificate.SharedKeys.v16199, maskMove314), (EN.Certificate.SharedKeys.v16809,
       maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 127), mark7, mark127, template103, [
       (EN.Certificate.SharedKeys.v16262, maskMove322), (EN.Certificate.SharedKeys.v17058,
       maskMove972)]⟩,
     ⟨(blockIndex 7), (blockIndex 128), mark7, mark128, template103, [
       (EN.Certificate.SharedKeys.v16271, maskMove322), (EN.Certificate.SharedKeys.v17069,
       maskMove972)]⟩,
     ⟨(blockIndex 7), (blockIndex 129), mark7, mark129, template103, [
       (EN.Certificate.SharedKeys.v16267, maskMove322), (EN.Certificate.SharedKeys.v17064,
       maskMove972)]⟩,
     ⟨(blockIndex 7), (blockIndex 130), mark7, mark130, template103, [
       (EN.Certificate.SharedKeys.v16274, maskMove322), (EN.Certificate.SharedKeys.v17072,
       maskMove972)]⟩,
     ⟨(blockIndex 7), (blockIndex 131), mark7, mark131, template103, [
       (EN.Certificate.SharedKeys.v16273, maskMove322), (EN.Certificate.SharedKeys.v17070,
       maskMove972)]⟩,
     ⟨(blockIndex 7), (blockIndex 132), mark7, mark132, template103, [
       (EN.Certificate.SharedKeys.v16275, maskMove322), (EN.Certificate.SharedKeys.v17071,
       maskMove972)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), mark7, mark133, template104, [
       (EN.Certificate.SharedKeys.v16307, maskMove323), (EN.Certificate.SharedKeys.v17089,
       maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 134), mark7, mark134, template104, [
       (EN.Certificate.SharedKeys.v16322, maskMove323), (EN.Certificate.SharedKeys.v17100,
       maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 135), mark7, mark135, template104, [
       (EN.Certificate.SharedKeys.v16318, maskMove323), (EN.Certificate.SharedKeys.v17095,
       maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), mark7, mark136, template104, [
       (EN.Certificate.SharedKeys.v16313, maskMove323), (EN.Certificate.SharedKeys.v17083,
       maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 137), mark7, mark137, template104, [
       (EN.Certificate.SharedKeys.v16325, maskMove323), (EN.Certificate.SharedKeys.v17103,
       maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), mark7, mark138, template104, [
       (EN.Certificate.SharedKeys.v16324, maskMove323), (EN.Certificate.SharedKeys.v17101,
       maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), mark7, mark139, template104, [
       (EN.Certificate.SharedKeys.v16326, maskMove323), (EN.Certificate.SharedKeys.v17102,
       maskMove973)]⟩] (by checked_rfl)

end Representatives1120

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10880


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 203), mark87, mark203, template480, [
      (EN.Certificate.SharedKeys.v27843, maskMove631), (EN.Certificate.SharedKeys.v29165,
      maskMove1311)]⟩,
     ⟨(blockIndex 87), (blockIndex 204), mark87, mark204, template480, [
       (EN.Certificate.SharedKeys.v27828, maskMove631), (EN.Certificate.SharedKeys.v29156,
       maskMove1311)]⟩,
     ⟨(blockIndex 87), (blockIndex 205), mark87, mark205, template480, [
       (EN.Certificate.SharedKeys.v27836, maskMove631), (EN.Certificate.SharedKeys.v29173,
       maskMove1311)]⟩,
     ⟨(blockIndex 87), (blockIndex 206), mark87, mark206, template480, [
       (EN.Certificate.SharedKeys.v27819, maskMove631), (EN.Certificate.SharedKeys.v29146,
       maskMove1311)]⟩,
     ⟨(blockIndex 87), (blockIndex 207), mark87, mark207, template480, [
       (EN.Certificate.SharedKeys.v27858, maskMove631), (EN.Certificate.SharedKeys.v29200,
       maskMove1311)]⟩,
     ⟨(blockIndex 87), (blockIndex 208), mark87, mark208, template480, [
       (EN.Certificate.SharedKeys.v27849, maskMove631), (EN.Certificate.SharedKeys.v29180,
       maskMove1311)]⟩,
     ⟨(blockIndex 87), (blockIndex 209), mark87, mark209, template480, [
       (EN.Certificate.SharedKeys.v27859, maskMove631), (EN.Certificate.SharedKeys.v29191,
       maskMove1311)]⟩,
     ⟨(blockIndex 87), (blockIndex 210), mark87, mark210, template480, [
       (EN.Certificate.SharedKeys.v27860, maskMove631), (EN.Certificate.SharedKeys.v29195,
       maskMove1311)]⟩,
     ⟨(blockIndex 87), (blockIndex 211), mark87, mark211, template481, [
       (EN.Certificate.SharedKeys.v29742, maskMove639), (EN.Certificate.SharedKeys.v29850,
       maskMove1319)]⟩,
     ⟨(blockIndex 87), (blockIndex 212), mark87, mark212, template481, [
       (EN.Certificate.SharedKeys.v29737, maskMove639), (EN.Certificate.SharedKeys.v29849,
       maskMove1320)]⟩,
     ⟨(blockIndex 87), (blockIndex 213), mark87, mark213, template481, [
       (EN.Certificate.SharedKeys.v29746, maskMove639), (EN.Certificate.SharedKeys.v29853,
       maskMove1320)]⟩,
     ⟨(blockIndex 87), (blockIndex 214), mark87, mark214, template481, [
       (EN.Certificate.SharedKeys.v29751, maskMove639), (EN.Certificate.SharedKeys.v29856,
       maskMove1320)]⟩,
     ⟨(blockIndex 87), (blockIndex 215), mark87, mark215, template481, [
       (EN.Certificate.SharedKeys.v29724, maskMove639), (EN.Certificate.SharedKeys.v29839,
       maskMove1319)]⟩,
     ⟨(blockIndex 87), (blockIndex 216), mark87, mark216, template481, [
       (EN.Certificate.SharedKeys.v29707, maskMove639), (EN.Certificate.SharedKeys.v29829,
       maskMove1320)]⟩,
     ⟨(blockIndex 87), (blockIndex 217), mark87, mark217, template481, [
       (EN.Certificate.SharedKeys.v29716, maskMove639), (EN.Certificate.SharedKeys.v29838,
       maskMove1320)]⟩,
     ⟨(blockIndex 87), (blockIndex 218), mark87, mark218, template481, [
       (EN.Certificate.SharedKeys.v29731, maskMove639), (EN.Certificate.SharedKeys.v29844,
       maskMove1320)]⟩,
     ⟨(blockIndex 87), (blockIndex 219), mark87, mark219, template482, [
       (EN.Certificate.SharedKeys.v29808, maskMove642), (EN.Certificate.SharedKeys.v29896,
       maskMove1322)]⟩,
     ⟨(blockIndex 87), (blockIndex 220), mark87, mark220, template482, [
       (EN.Certificate.SharedKeys.v29803, maskMove642), (EN.Certificate.SharedKeys.v29895,
       maskMove1323)]⟩,
     ⟨(blockIndex 87), (blockIndex 221), mark87, mark221, template482, [
       (EN.Certificate.SharedKeys.v29812, maskMove642), (EN.Certificate.SharedKeys.v29899,
       maskMove1323)]⟩,
     ⟨(blockIndex 87), (blockIndex 222), mark87, mark222, template482, [
       (EN.Certificate.SharedKeys.v29763, maskMove642), (EN.Certificate.SharedKeys.v29865,
       maskMove1323)]⟩,
     ⟨(blockIndex 87), (blockIndex 223), mark87, mark223, template482, [
       (EN.Certificate.SharedKeys.v29817, maskMove642), (EN.Certificate.SharedKeys.v29902,
       maskMove1323)]⟩,
     ⟨(blockIndex 87), (blockIndex 224), mark87, mark224, template482, [
       (EN.Certificate.SharedKeys.v29790, maskMove642), (EN.Certificate.SharedKeys.v29885,
       maskMove1322)]⟩,
     ⟨(blockIndex 87), (blockIndex 225), mark87, mark225, template482, [
       (EN.Certificate.SharedKeys.v29773, maskMove642), (EN.Certificate.SharedKeys.v29875,
       maskMove1323)]⟩,
     ⟨(blockIndex 87), (blockIndex 226), mark87, mark226, template482, [
       (EN.Certificate.SharedKeys.v29782, maskMove642), (EN.Certificate.SharedKeys.v29884,
       maskMove1323)]⟩,
     ⟨(blockIndex 87), (blockIndex 227), mark87, mark227, template482, [
       (EN.Certificate.SharedKeys.v29797, maskMove642), (EN.Certificate.SharedKeys.v29890,
       maskMove1323)]⟩,
     ⟨(blockIndex 88), (blockIndex 88), mark88, mark88, template467, [
       (EN.Certificate.SharedKeys.v18978, maskMove297), (EN.Certificate.SharedKeys.v22904,
       maskMove950)]⟩,
     ⟨(blockIndex 88), (blockIndex 89), mark88, mark89, template467, [
       (EN.Certificate.SharedKeys.v18981, maskMove297), (EN.Certificate.SharedKeys.v22908,
       maskMove950)]⟩,
     ⟨(blockIndex 88), (blockIndex 90), mark88, mark90, template468, [
       (EN.Certificate.SharedKeys.v19118, maskMove299), (EN.Certificate.SharedKeys.v22977,
       maskMove952)]⟩,
     ⟨(blockIndex 88), (blockIndex 91), mark88, mark91, template468, [
       (EN.Certificate.SharedKeys.v19103, maskMove299), (EN.Certificate.SharedKeys.v22969,
       maskMove952)]⟩,
     ⟨(blockIndex 88), (blockIndex 92), mark88, mark92, template468, [
       (EN.Certificate.SharedKeys.v19124, maskMove299), (EN.Certificate.SharedKeys.v22984,
       maskMove952)]⟩,
     ⟨(blockIndex 88), (blockIndex 93), mark88, mark93, template468, [
       (EN.Certificate.SharedKeys.v19111, maskMove299), (EN.Certificate.SharedKeys.v22960,
       maskMove952)]⟩,
     ⟨(blockIndex 88), (blockIndex 94), mark88, mark94, template468, [
       (EN.Certificate.SharedKeys.v19134, maskMove299), (EN.Certificate.SharedKeys.v22996,
       maskMove952)]⟩] (by checked_rfl)

end Representatives10880

namespace Representatives10912


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 95), mark88, mark95, template468, [
      (EN.Certificate.SharedKeys.v19129, maskMove299), (EN.Certificate.SharedKeys.v22990,
      maskMove952)]⟩,
     ⟨(blockIndex 88), (blockIndex 96), mark88, mark96, template468, [
       (EN.Certificate.SharedKeys.v19135, maskMove299), (EN.Certificate.SharedKeys.v22998,
       maskMove952)]⟩,
     ⟨(blockIndex 88), (blockIndex 97), mark88, mark97, template469, [
       (EN.Certificate.SharedKeys.v26073, maskMove302), (EN.Certificate.SharedKeys.v26990,
       maskMove955)]⟩,
     ⟨(blockIndex 88), (blockIndex 98), mark88, mark98, template469, [
       (EN.Certificate.SharedKeys.v26065, maskMove302), (EN.Certificate.SharedKeys.v26990,
       maskMove956)]⟩,
     ⟨(blockIndex 88), (blockIndex 99), mark88, mark99, template469, [
       (EN.Certificate.SharedKeys.v26080, maskMove302), (EN.Certificate.SharedKeys.v26996,
       maskMove956)]⟩,
     ⟨(blockIndex 88), (blockIndex 100), mark88, mark100, template469, [
       (EN.Certificate.SharedKeys.v26092, maskMove302), (EN.Certificate.SharedKeys.v27011,
       maskMove956)]⟩,
     ⟨(blockIndex 88), (blockIndex 101), mark88, mark101, template469, [
       (EN.Certificate.SharedKeys.v26094, maskMove302), (EN.Certificate.SharedKeys.v27007,
       maskMove955)]⟩,
     ⟨(blockIndex 88), (blockIndex 102), mark88, mark102, template469, [
       (EN.Certificate.SharedKeys.v26086, maskMove302), (EN.Certificate.SharedKeys.v27002,
       maskMove956)]⟩,
     ⟨(blockIndex 88), (blockIndex 103), mark88, mark103, template469, [
       (EN.Certificate.SharedKeys.v26093, maskMove302), (EN.Certificate.SharedKeys.v27007,
       maskMove956)]⟩,
     ⟨(blockIndex 88), (blockIndex 104), mark88, mark104, template470, [
       (EN.Certificate.SharedKeys.v26183, maskMove305), (EN.Certificate.SharedKeys.v27028,
       maskMove958)]⟩,
     ⟨(blockIndex 88), (blockIndex 105), mark88, mark105, template470, [
       (EN.Certificate.SharedKeys.v26175, maskMove305), (EN.Certificate.SharedKeys.v27028,
       maskMove959)]⟩,
     ⟨(blockIndex 88), (blockIndex 106), mark88, mark106, template470, [
       (EN.Certificate.SharedKeys.v26190, maskMove305), (EN.Certificate.SharedKeys.v27034,
       maskMove959)]⟩,
     ⟨(blockIndex 88), (blockIndex 107), mark88, mark107, template470, [
       (EN.Certificate.SharedKeys.v26166, maskMove305), (EN.Certificate.SharedKeys.v27019,
       maskMove959)]⟩,
     ⟨(blockIndex 88), (blockIndex 108), mark88, mark108, template470, [
       (EN.Certificate.SharedKeys.v26202, maskMove305), (EN.Certificate.SharedKeys.v27049,
       maskMove959)]⟩,
     ⟨(blockIndex 88), (blockIndex 109), mark88, mark109, template470, [
       (EN.Certificate.SharedKeys.v26204, maskMove305), (EN.Certificate.SharedKeys.v27045,
       maskMove958)]⟩,
     ⟨(blockIndex 88), (blockIndex 110), mark88, mark110, template470, [
       (EN.Certificate.SharedKeys.v26196, maskMove305), (EN.Certificate.SharedKeys.v27040,
       maskMove959)]⟩,
     ⟨(blockIndex 88), (blockIndex 111), mark88, mark111, template470, [
       (EN.Certificate.SharedKeys.v26203, maskMove305), (EN.Certificate.SharedKeys.v27045,
       maskMove959)]⟩,
     ⟨(blockIndex 88), (blockIndex 144), mark88, mark144, template471, [
       (EN.Certificate.SharedKeys.v24857, maskMove440), (EN.Certificate.SharedKeys.v27297,
       maskMove1075)]⟩,
     ⟨(blockIndex 88), (blockIndex 145), mark88, mark145, template471, [
       (EN.Certificate.SharedKeys.v24862, maskMove440), (EN.Certificate.SharedKeys.v27299,
       maskMove1075)]⟩,
     ⟨(blockIndex 88), (blockIndex 146), mark88, mark146, template472, [
       (EN.Certificate.SharedKeys.v24912, maskMove441), (EN.Certificate.SharedKeys.v27315,
       maskMove1076)]⟩,
     ⟨(blockIndex 88), (blockIndex 147), mark88, mark147, template472, [
       (EN.Certificate.SharedKeys.v24899, maskMove441), (EN.Certificate.SharedKeys.v27315,
       maskMove1077)]⟩,
     ⟨(blockIndex 88), (blockIndex 148), mark88, mark148, template472, [
       (EN.Certificate.SharedKeys.v24906, maskMove441), (EN.Certificate.SharedKeys.v27321,
       maskMove1077)]⟩,
     ⟨(blockIndex 88), (blockIndex 149), mark88, mark149, template472, [
       (EN.Certificate.SharedKeys.v24891, maskMove441), (EN.Certificate.SharedKeys.v27307,
       maskMove1077)]⟩,
     ⟨(blockIndex 88), (blockIndex 150), mark88, mark150, template472, [
       (EN.Certificate.SharedKeys.v24922, maskMove441), (EN.Certificate.SharedKeys.v27333,
       maskMove1077)]⟩,
     ⟨(blockIndex 88), (blockIndex 151), mark88, mark151, template472, [
       (EN.Certificate.SharedKeys.v24917, maskMove441), (EN.Certificate.SharedKeys.v27326,
       maskMove1077)]⟩,
     ⟨(blockIndex 88), (blockIndex 152), mark88, mark152, template472, [
       (EN.Certificate.SharedKeys.v24923, maskMove441), (EN.Certificate.SharedKeys.v27330,
       maskMove1077)]⟩,
     ⟨(blockIndex 88), (blockIndex 153), mark88, mark153, template473, [
       (EN.Certificate.SharedKeys.v28439, maskMove444), (EN.Certificate.SharedKeys.v29089,
       maskMove1080)]⟩,
     ⟨(blockIndex 88), (blockIndex 154), mark88, mark154, template473, [
       (EN.Certificate.SharedKeys.v28447, maskMove444), (EN.Certificate.SharedKeys.v29098,
       maskMove1080)]⟩,
     ⟨(blockIndex 88), (blockIndex 155), mark88, mark155, template473, [
       (EN.Certificate.SharedKeys.v28454, maskMove444), (EN.Certificate.SharedKeys.v29106,
       maskMove1080)]⟩,
     ⟨(blockIndex 88), (blockIndex 156), mark88, mark156, template473, [
       (EN.Certificate.SharedKeys.v28474, maskMove444), (EN.Certificate.SharedKeys.v29133,
       maskMove1080)]⟩,
     ⟨(blockIndex 88), (blockIndex 157), mark88, mark157, template473, [
       (EN.Certificate.SharedKeys.v28465, maskMove444), (EN.Certificate.SharedKeys.v29124,
       maskMove1080)]⟩,
     ⟨(blockIndex 88), (blockIndex 158), mark88, mark158, template473, [
       (EN.Certificate.SharedKeys.v28460, maskMove444), (EN.Certificate.SharedKeys.v29119,
       maskMove1080)]⟩] (by checked_rfl)

end Representatives10912

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives10944


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 159), mark88, mark159, template473, [
      (EN.Certificate.SharedKeys.v28469, maskMove444), (EN.Certificate.SharedKeys.v29128,
      maskMove1080)]⟩,
     ⟨(blockIndex 88), (blockIndex 160), mark88, mark160, template474, [
       (EN.Certificate.SharedKeys.v28494, maskMove446), (EN.Certificate.SharedKeys.v29155,
       maskMove1082)]⟩,
     ⟨(blockIndex 88), (blockIndex 161), mark88, mark161, template474, [
       (EN.Certificate.SharedKeys.v28502, maskMove446), (EN.Certificate.SharedKeys.v29164,
       maskMove1082)]⟩,
     ⟨(blockIndex 88), (blockIndex 162), mark88, mark162, template474, [
       (EN.Certificate.SharedKeys.v28509, maskMove446), (EN.Certificate.SharedKeys.v29172,
       maskMove1082)]⟩,
     ⟨(blockIndex 88), (blockIndex 163), mark88, mark163, template474, [
       (EN.Certificate.SharedKeys.v28485, maskMove446), (EN.Certificate.SharedKeys.v29145,
       maskMove1082)]⟩,
     ⟨(blockIndex 88), (blockIndex 164), mark88, mark164, template474, [
       (EN.Certificate.SharedKeys.v28529, maskMove446), (EN.Certificate.SharedKeys.v29199,
       maskMove1082)]⟩,
     ⟨(blockIndex 88), (blockIndex 165), mark88, mark165, template474, [
       (EN.Certificate.SharedKeys.v28520, maskMove446), (EN.Certificate.SharedKeys.v29190,
       maskMove1082)]⟩,
     ⟨(blockIndex 88), (blockIndex 166), mark88, mark166, template474, [
       (EN.Certificate.SharedKeys.v28515, maskMove446), (EN.Certificate.SharedKeys.v29185,
       maskMove1082)]⟩,
     ⟨(blockIndex 88), (blockIndex 167), mark88, mark167, template474, [
       (EN.Certificate.SharedKeys.v28524, maskMove446), (EN.Certificate.SharedKeys.v29194,
       maskMove1082)]⟩,
     ⟨(blockIndex 88), (blockIndex 168), mark88, mark168, template475, [
       (EN.Certificate.SharedKeys.v27457, maskMove578), (EN.Certificate.SharedKeys.v28447,
       maskMove1263)]⟩,
     ⟨(blockIndex 88), (blockIndex 169), mark88, mark169, template475, [
       (EN.Certificate.SharedKeys.v27447, maskMove578), (EN.Certificate.SharedKeys.v28439,
       maskMove1263)]⟩,
     ⟨(blockIndex 88), (blockIndex 170), mark88, mark170, template475, [
       (EN.Certificate.SharedKeys.v27451, maskMove578), (EN.Certificate.SharedKeys.v28454,
       maskMove1263)]⟩,
     ⟨(blockIndex 88), (blockIndex 171), mark88, mark171, template475, [
       (EN.Certificate.SharedKeys.v27462, maskMove579), (EN.Certificate.SharedKeys.v28473,
       maskMove1263)]⟩,
     ⟨(blockIndex 88), (blockIndex 172), mark88, mark172, template475, [
       (EN.Certificate.SharedKeys.v27452, maskMove579), (EN.Certificate.SharedKeys.v28465,
       maskMove1263)]⟩,
     ⟨(blockIndex 88), (blockIndex 173), mark88, mark173, template475, [
       (EN.Certificate.SharedKeys.v27463, maskMove578), (EN.Certificate.SharedKeys.v28469,
       maskMove1263)]⟩,
     ⟨(blockIndex 88), (blockIndex 174), mark88, mark174, template476, [
       (EN.Certificate.SharedKeys.v27535, maskMove582), (EN.Certificate.SharedKeys.v28502,
       maskMove1265)]⟩,
     ⟨(blockIndex 88), (blockIndex 175), mark88, mark175, template476, [
       (EN.Certificate.SharedKeys.v27522, maskMove582), (EN.Certificate.SharedKeys.v28494,
       maskMove1265)]⟩,
     ⟨(blockIndex 88), (blockIndex 176), mark88, mark176, template476, [
       (EN.Certificate.SharedKeys.v27529, maskMove582), (EN.Certificate.SharedKeys.v28509,
       maskMove1265)]⟩,
     ⟨(blockIndex 88), (blockIndex 177), mark88, mark177, template476, [
       (EN.Certificate.SharedKeys.v27514, maskMove582), (EN.Certificate.SharedKeys.v28485,
       maskMove1265)]⟩,
     ⟨(blockIndex 88), (blockIndex 178), mark88, mark178, template476, [
       (EN.Certificate.SharedKeys.v27541, maskMove582), (EN.Certificate.SharedKeys.v28528,
       maskMove1265)]⟩,
     ⟨(blockIndex 88), (blockIndex 179), mark88, mark179, template476, [
       (EN.Certificate.SharedKeys.v27542, maskMove582), (EN.Certificate.SharedKeys.v28520,
       maskMove1265)]⟩,
     ⟨(blockIndex 88), (blockIndex 180), mark88, mark180, template476, [
       (EN.Certificate.SharedKeys.v27543, maskMove582), (EN.Certificate.SharedKeys.v28524,
       maskMove1265)]⟩,
     ⟨(blockIndex 88), (blockIndex 181), mark88, mark181, template477, [
       (EN.Certificate.SharedKeys.v29666, maskMove589), (EN.Certificate.SharedKeys.v29736,
       maskMove1271)]⟩,
     ⟨(blockIndex 88), (blockIndex 182), mark88, mark182, template477, [
       (EN.Certificate.SharedKeys.v29666, maskMove590), (EN.Certificate.SharedKeys.v29741,
       maskMove1271)]⟩,
     ⟨(blockIndex 88), (blockIndex 183), mark88, mark183, template477, [
       (EN.Certificate.SharedKeys.v29671, maskMove590), (EN.Certificate.SharedKeys.v29745,
       maskMove1271)]⟩,
     ⟨(blockIndex 88), (blockIndex 184), mark88, mark184, template477, [
       (EN.Certificate.SharedKeys.v29674, maskMove590), (EN.Certificate.SharedKeys.v29750,
       maskMove1271)]⟩,
     ⟨(blockIndex 88), (blockIndex 185), mark88, mark185, template477, [
       (EN.Certificate.SharedKeys.v29666, maskMove591), (EN.Certificate.SharedKeys.v29715,
       maskMove1271)]⟩,
     ⟨(blockIndex 88), (blockIndex 186), mark88, mark186, template477, [
       (EN.Certificate.SharedKeys.v29666, maskMove592), (EN.Certificate.SharedKeys.v29723,
       maskMove1271)]⟩,
     ⟨(blockIndex 88), (blockIndex 187), mark88, mark187, template477, [
       (EN.Certificate.SharedKeys.v29671, maskMove592), (EN.Certificate.SharedKeys.v29730,
       maskMove1271)]⟩,
     ⟨(blockIndex 88), (blockIndex 188), mark88, mark188, template478, [
       (EN.Certificate.SharedKeys.v29688, maskMove594), (EN.Certificate.SharedKeys.v29802,
       maskMove1274)]⟩,
     ⟨(blockIndex 88), (blockIndex 189), mark88, mark189, template478, [
       (EN.Certificate.SharedKeys.v29688, maskMove595), (EN.Certificate.SharedKeys.v29807,
       maskMove1274)]⟩,
     ⟨(blockIndex 88), (blockIndex 190), mark88, mark190, template478, [
       (EN.Certificate.SharedKeys.v29693, maskMove595), (EN.Certificate.SharedKeys.v29811,
       maskMove1274)]⟩] (by checked_rfl)

end Representatives10944

namespace Representatives10976


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 191), mark88, mark191, template478, [
      (EN.Certificate.SharedKeys.v29680, maskMove595), (EN.Certificate.SharedKeys.v29762,
      maskMove1274)]⟩,
     ⟨(blockIndex 88), (blockIndex 192), mark88, mark192, template478, [
       (EN.Certificate.SharedKeys.v29696, maskMove595), (EN.Certificate.SharedKeys.v29816,
       maskMove1274)]⟩,
     ⟨(blockIndex 88), (blockIndex 193), mark88, mark193, template478, [
       (EN.Certificate.SharedKeys.v29688, maskMove596), (EN.Certificate.SharedKeys.v29781,
       maskMove1274)]⟩,
     ⟨(blockIndex 88), (blockIndex 194), mark88, mark194, template478, [
       (EN.Certificate.SharedKeys.v29688, maskMove597), (EN.Certificate.SharedKeys.v29789,
       maskMove1274)]⟩,
     ⟨(blockIndex 88), (blockIndex 195), mark88, mark195, template478, [
       (EN.Certificate.SharedKeys.v29693, maskMove597), (EN.Certificate.SharedKeys.v29796,
       maskMove1274)]⟩,
     ⟨(blockIndex 88), (blockIndex 196), mark88, mark196, template479, [
       (EN.Certificate.SharedKeys.v27769, maskMove628), (EN.Certificate.SharedKeys.v29098,
       maskMove1309)]⟩,
     ⟨(blockIndex 88), (blockIndex 197), mark88, mark197, template479, [
       (EN.Certificate.SharedKeys.v27761, maskMove627), (EN.Certificate.SharedKeys.v29089,
       maskMove1309)]⟩,
     ⟨(blockIndex 88), (blockIndex 198), mark88, mark198, template479, [
       (EN.Certificate.SharedKeys.v27768, maskMove627), (EN.Certificate.SharedKeys.v29106,
       maskMove1309)]⟩,
     ⟨(blockIndex 88), (blockIndex 199), mark88, mark199, template479, [
       (EN.Certificate.SharedKeys.v27767, maskMove628), (EN.Certificate.SharedKeys.v29132,
       maskMove1309)]⟩,
     ⟨(blockIndex 88), (blockIndex 200), mark88, mark200, template479, [
       (EN.Certificate.SharedKeys.v27758, maskMove628), (EN.Certificate.SharedKeys.v29113,
       maskMove1309)]⟩,
     ⟨(blockIndex 88), (blockIndex 201), mark88, mark201, template479, [
       (EN.Certificate.SharedKeys.v27770, maskMove628), (EN.Certificate.SharedKeys.v29124,
       maskMove1309)]⟩,
     ⟨(blockIndex 88), (blockIndex 202), mark88, mark202, template479, [
       (EN.Certificate.SharedKeys.v27772, maskMove628), (EN.Certificate.SharedKeys.v29128,
       maskMove1309)]⟩,
     ⟨(blockIndex 88), (blockIndex 203), mark88, mark203, template480, [
       (EN.Certificate.SharedKeys.v27842, maskMove631), (EN.Certificate.SharedKeys.v29164,
       maskMove1311)]⟩,
     ⟨(blockIndex 88), (blockIndex 204), mark88, mark204, template480, [
       (EN.Certificate.SharedKeys.v27827, maskMove631), (EN.Certificate.SharedKeys.v29155,
       maskMove1311)]⟩,
     ⟨(blockIndex 88), (blockIndex 205), mark88, mark205, template480, [
       (EN.Certificate.SharedKeys.v27835, maskMove631), (EN.Certificate.SharedKeys.v29172,
       maskMove1311)]⟩,
     ⟨(blockIndex 88), (blockIndex 206), mark88, mark206, template480, [
       (EN.Certificate.SharedKeys.v27818, maskMove631), (EN.Certificate.SharedKeys.v29145,
       maskMove1311)]⟩,
     ⟨(blockIndex 88), (blockIndex 207), mark88, mark207, template480, [
       (EN.Certificate.SharedKeys.v27854, maskMove631), (EN.Certificate.SharedKeys.v29198,
       maskMove1311)]⟩,
     ⟨(blockIndex 88), (blockIndex 208), mark88, mark208, template480, [
       (EN.Certificate.SharedKeys.v27848, maskMove631), (EN.Certificate.SharedKeys.v29179,
       maskMove1311)]⟩,
     ⟨(blockIndex 88), (blockIndex 209), mark88, mark209, template480, [
       (EN.Certificate.SharedKeys.v27855, maskMove631), (EN.Certificate.SharedKeys.v29190,
       maskMove1311)]⟩,
     ⟨(blockIndex 88), (blockIndex 210), mark88, mark210, template480, [
       (EN.Certificate.SharedKeys.v27856, maskMove631), (EN.Certificate.SharedKeys.v29194,
       maskMove1311)]⟩,
     ⟨(blockIndex 88), (blockIndex 211), mark88, mark211, template481, [
       (EN.Certificate.SharedKeys.v29741, maskMove639), (EN.Certificate.SharedKeys.v29848,
       maskMove1319)]⟩,
     ⟨(blockIndex 88), (blockIndex 212), mark88, mark212, template481, [
       (EN.Certificate.SharedKeys.v29736, maskMove639), (EN.Certificate.SharedKeys.v29848,
       maskMove1320)]⟩,
     ⟨(blockIndex 88), (blockIndex 213), mark88, mark213, template481, [
       (EN.Certificate.SharedKeys.v29745, maskMove639), (EN.Certificate.SharedKeys.v29852,
       maskMove1320)]⟩,
     ⟨(blockIndex 88), (blockIndex 214), mark88, mark214, template481, [
       (EN.Certificate.SharedKeys.v29749, maskMove639), (EN.Certificate.SharedKeys.v29855,
       maskMove1320)]⟩,
     ⟨(blockIndex 88), (blockIndex 215), mark88, mark215, template481, [
       (EN.Certificate.SharedKeys.v29723, maskMove639), (EN.Certificate.SharedKeys.v29837,
       maskMove1319)]⟩,
     ⟨(blockIndex 88), (blockIndex 216), mark88, mark216, template481, [
       (EN.Certificate.SharedKeys.v29706, maskMove639), (EN.Certificate.SharedKeys.v29828,
       maskMove1320)]⟩,
     ⟨(blockIndex 88), (blockIndex 217), mark88, mark217, template481, [
       (EN.Certificate.SharedKeys.v29715, maskMove639), (EN.Certificate.SharedKeys.v29837,
       maskMove1320)]⟩,
     ⟨(blockIndex 88), (blockIndex 218), mark88, mark218, template481, [
       (EN.Certificate.SharedKeys.v29730, maskMove639), (EN.Certificate.SharedKeys.v29843,
       maskMove1320)]⟩,
     ⟨(blockIndex 88), (blockIndex 219), mark88, mark219, template482, [
       (EN.Certificate.SharedKeys.v29807, maskMove642), (EN.Certificate.SharedKeys.v29894,
       maskMove1322)]⟩,
     ⟨(blockIndex 88), (blockIndex 220), mark88, mark220, template482, [
       (EN.Certificate.SharedKeys.v29802, maskMove642), (EN.Certificate.SharedKeys.v29894,
       maskMove1323)]⟩,
     ⟨(blockIndex 88), (blockIndex 221), mark88, mark221, template482, [
       (EN.Certificate.SharedKeys.v29811, maskMove642), (EN.Certificate.SharedKeys.v29898,
       maskMove1323)]⟩,
     ⟨(blockIndex 88), (blockIndex 222), mark88, mark222, template482, [
       (EN.Certificate.SharedKeys.v29762, maskMove642), (EN.Certificate.SharedKeys.v29864,
       maskMove1323)]⟩] (by checked_rfl)

end Representatives10976

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11008


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 223), mark88, mark223, template482, [
      (EN.Certificate.SharedKeys.v29815, maskMove642), (EN.Certificate.SharedKeys.v29901,
      maskMove1323)]⟩,
     ⟨(blockIndex 88), (blockIndex 224), mark88, mark224, template482, [
       (EN.Certificate.SharedKeys.v29789, maskMove642), (EN.Certificate.SharedKeys.v29883,
       maskMove1322)]⟩,
     ⟨(blockIndex 88), (blockIndex 225), mark88, mark225, template482, [
       (EN.Certificate.SharedKeys.v29772, maskMove642), (EN.Certificate.SharedKeys.v29874,
       maskMove1323)]⟩,
     ⟨(blockIndex 88), (blockIndex 226), mark88, mark226, template482, [
       (EN.Certificate.SharedKeys.v29781, maskMove642), (EN.Certificate.SharedKeys.v29883,
       maskMove1323)]⟩,
     ⟨(blockIndex 88), (blockIndex 227), mark88, mark227, template482, [
       (EN.Certificate.SharedKeys.v29796, maskMove642), (EN.Certificate.SharedKeys.v29889,
       maskMove1323)]⟩,
     ⟨(blockIndex 89), (blockIndex 89), mark89, mark89, template467, [
       (EN.Certificate.SharedKeys.v18985, maskMove297), (EN.Certificate.SharedKeys.v22915,
       maskMove950)]⟩,
     ⟨(blockIndex 89), (blockIndex 90), mark89, mark90, template468, [
       (EN.Certificate.SharedKeys.v19121, maskMove299), (EN.Certificate.SharedKeys.v22981,
       maskMove952)]⟩,
     ⟨(blockIndex 89), (blockIndex 91), mark89, mark91, template468, [
       (EN.Certificate.SharedKeys.v19106, maskMove299), (EN.Certificate.SharedKeys.v22973,
       maskMove952)]⟩,
     ⟨(blockIndex 89), (blockIndex 92), mark89, mark92, template468, [
       (EN.Certificate.SharedKeys.v19127, maskMove299), (EN.Certificate.SharedKeys.v22988,
       maskMove952)]⟩,
     ⟨(blockIndex 89), (blockIndex 93), mark89, mark93, template468, [
       (EN.Certificate.SharedKeys.v19114, maskMove299), (EN.Certificate.SharedKeys.v22964,
       maskMove952)]⟩,
     ⟨(blockIndex 89), (blockIndex 94), mark89, mark94, template468, [
       (EN.Certificate.SharedKeys.v19139, maskMove299), (EN.Certificate.SharedKeys.v23003,
       maskMove952)]⟩,
     ⟨(blockIndex 89), (blockIndex 95), mark89, mark95, template468, [
       (EN.Certificate.SharedKeys.v19132, maskMove299), (EN.Certificate.SharedKeys.v22994,
       maskMove952)]⟩,
     ⟨(blockIndex 89), (blockIndex 96), mark89, mark96, template468, [
       (EN.Certificate.SharedKeys.v19141, maskMove299), (EN.Certificate.SharedKeys.v23008,
       maskMove952)]⟩,
     ⟨(blockIndex 89), (blockIndex 97), mark89, mark97, template469, [
       (EN.Certificate.SharedKeys.v26077, maskMove302), (EN.Certificate.SharedKeys.v26991,
       maskMove955)]⟩,
     ⟨(blockIndex 89), (blockIndex 98), mark89, mark98, template469, [
       (EN.Certificate.SharedKeys.v26069, maskMove302), (EN.Certificate.SharedKeys.v26992,
       maskMove956)]⟩,
     ⟨(blockIndex 89), (blockIndex 99), mark89, mark99, template469, [
       (EN.Certificate.SharedKeys.v26084, maskMove302), (EN.Certificate.SharedKeys.v26997,
       maskMove955)]⟩,
     ⟨(blockIndex 89), (blockIndex 100), mark89, mark100, template469, [
       (EN.Certificate.SharedKeys.v26099, maskMove302), (EN.Certificate.SharedKeys.v27013,
       maskMove956)]⟩,
     ⟨(blockIndex 89), (blockIndex 101), mark89, mark101, template469, [
       (EN.Certificate.SharedKeys.v26104, maskMove302), (EN.Certificate.SharedKeys.v27008,
       maskMove955)]⟩,
     ⟨(blockIndex 89), (blockIndex 102), mark89, mark102, template469, [
       (EN.Certificate.SharedKeys.v26090, maskMove302), (EN.Certificate.SharedKeys.v27004,
       maskMove956)]⟩,
     ⟨(blockIndex 89), (blockIndex 103), mark89, mark103, template469, [
       (EN.Certificate.SharedKeys.v26102, maskMove302), (EN.Certificate.SharedKeys.v27009,
       maskMove956)]⟩,
     ⟨(blockIndex 89), (blockIndex 104), mark89, mark104, template470, [
       (EN.Certificate.SharedKeys.v26187, maskMove305), (EN.Certificate.SharedKeys.v27029,
       maskMove958)]⟩,
     ⟨(blockIndex 89), (blockIndex 105), mark89, mark105, template470, [
       (EN.Certificate.SharedKeys.v26179, maskMove305), (EN.Certificate.SharedKeys.v27030,
       maskMove959)]⟩,
     ⟨(blockIndex 89), (blockIndex 106), mark89, mark106, template470, [
       (EN.Certificate.SharedKeys.v26194, maskMove305), (EN.Certificate.SharedKeys.v27035,
       maskMove958)]⟩,
     ⟨(blockIndex 89), (blockIndex 107), mark89, mark107, template470, [
       (EN.Certificate.SharedKeys.v26170, maskMove305), (EN.Certificate.SharedKeys.v27020,
       maskMove958)]⟩,
     ⟨(blockIndex 89), (blockIndex 108), mark89, mark108, template470, [
       (EN.Certificate.SharedKeys.v26209, maskMove305), (EN.Certificate.SharedKeys.v27051,
       maskMove959)]⟩,
     ⟨(blockIndex 89), (blockIndex 109), mark89, mark109, template470, [
       (EN.Certificate.SharedKeys.v26214, maskMove305), (EN.Certificate.SharedKeys.v27046,
       maskMove958)]⟩,
     ⟨(blockIndex 89), (blockIndex 110), mark89, mark110, template470, [
       (EN.Certificate.SharedKeys.v26200, maskMove305), (EN.Certificate.SharedKeys.v27042,
       maskMove959)]⟩,
     ⟨(blockIndex 89), (blockIndex 111), mark89, mark111, template470, [
       (EN.Certificate.SharedKeys.v26212, maskMove305), (EN.Certificate.SharedKeys.v27047,
       maskMove959)]⟩,
     ⟨(blockIndex 89), (blockIndex 145), mark89, mark145, template471, [
       (EN.Certificate.SharedKeys.v24868, maskMove438), (EN.Certificate.SharedKeys.v27301,
       maskMove1071)]⟩,
     ⟨(blockIndex 89), (blockIndex 146), mark89, mark146, template472, [
       (EN.Certificate.SharedKeys.v24915, maskMove441), (EN.Certificate.SharedKeys.v27316,
       maskMove1076)]⟩,
     ⟨(blockIndex 89), (blockIndex 147), mark89, mark147, template472, [
       (EN.Certificate.SharedKeys.v24902, maskMove441), (EN.Certificate.SharedKeys.v27317,
       maskMove1077)]⟩,
     ⟨(blockIndex 89), (blockIndex 148), mark89, mark148, template472, [
       (EN.Certificate.SharedKeys.v24909, maskMove441), (EN.Certificate.SharedKeys.v27322,
       maskMove1076)]⟩] (by checked_rfl)

end Representatives11008

namespace Representatives11040


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 149), mark89, mark149, template472, [
      (EN.Certificate.SharedKeys.v24894, maskMove441), (EN.Certificate.SharedKeys.v27308,
      maskMove1076)]⟩,
     ⟨(blockIndex 89), (blockIndex 150), mark89, mark150, template472, [
       (EN.Certificate.SharedKeys.v24927, maskMove441), (EN.Certificate.SharedKeys.v27335,
       maskMove1077)]⟩,
     ⟨(blockIndex 89), (blockIndex 151), mark89, mark151, template472, [
       (EN.Certificate.SharedKeys.v24920, maskMove441), (EN.Certificate.SharedKeys.v27328,
       maskMove1077)]⟩,
     ⟨(blockIndex 89), (blockIndex 152), mark89, mark152, template472, [
       (EN.Certificate.SharedKeys.v24929, maskMove441), (EN.Certificate.SharedKeys.v27331,
       maskMove1076)]⟩,
     ⟨(blockIndex 89), (blockIndex 153), mark89, mark153, template473, [
       (EN.Certificate.SharedKeys.v28440, maskMove444), (EN.Certificate.SharedKeys.v29090,
       maskMove1080)]⟩,
     ⟨(blockIndex 89), (blockIndex 154), mark89, mark154, template473, [
       (EN.Certificate.SharedKeys.v28448, maskMove444), (EN.Certificate.SharedKeys.v29099,
       maskMove1080)]⟩,
     ⟨(blockIndex 89), (blockIndex 155), mark89, mark155, template473, [
       (EN.Certificate.SharedKeys.v28455, maskMove444), (EN.Certificate.SharedKeys.v29107,
       maskMove1080)]⟩,
     ⟨(blockIndex 89), (blockIndex 156), mark89, mark156, template473, [
       (EN.Certificate.SharedKeys.v28476, maskMove444), (EN.Certificate.SharedKeys.v29135,
       maskMove1080)]⟩,
     ⟨(blockIndex 89), (blockIndex 157), mark89, mark157, template473, [
       (EN.Certificate.SharedKeys.v28466, maskMove444), (EN.Certificate.SharedKeys.v29125,
       maskMove1080)]⟩,
     ⟨(blockIndex 89), (blockIndex 158), mark89, mark158, template473, [
       (EN.Certificate.SharedKeys.v28461, maskMove444), (EN.Certificate.SharedKeys.v29120,
       maskMove1080)]⟩,
     ⟨(blockIndex 89), (blockIndex 159), mark89, mark159, template473, [
       (EN.Certificate.SharedKeys.v28470, maskMove444), (EN.Certificate.SharedKeys.v29129,
       maskMove1080)]⟩,
     ⟨(blockIndex 89), (blockIndex 160), mark89, mark160, template474, [
       (EN.Certificate.SharedKeys.v28495, maskMove446), (EN.Certificate.SharedKeys.v29156,
       maskMove1082)]⟩,
     ⟨(blockIndex 89), (blockIndex 161), mark89, mark161, template474, [
       (EN.Certificate.SharedKeys.v28503, maskMove446), (EN.Certificate.SharedKeys.v29165,
       maskMove1082)]⟩,
     ⟨(blockIndex 89), (blockIndex 162), mark89, mark162, template474, [
       (EN.Certificate.SharedKeys.v28510, maskMove446), (EN.Certificate.SharedKeys.v29173,
       maskMove1082)]⟩,
     ⟨(blockIndex 89), (blockIndex 163), mark89, mark163, template474, [
       (EN.Certificate.SharedKeys.v28486, maskMove446), (EN.Certificate.SharedKeys.v29146,
       maskMove1082)]⟩,
     ⟨(blockIndex 89), (blockIndex 164), mark89, mark164, template474, [
       (EN.Certificate.SharedKeys.v28531, maskMove446), (EN.Certificate.SharedKeys.v29201,
       maskMove1082)]⟩,
     ⟨(blockIndex 89), (blockIndex 165), mark89, mark165, template474, [
       (EN.Certificate.SharedKeys.v28521, maskMove446), (EN.Certificate.SharedKeys.v29191,
       maskMove1082)]⟩,
     ⟨(blockIndex 89), (blockIndex 166), mark89, mark166, template474, [
       (EN.Certificate.SharedKeys.v28516, maskMove446), (EN.Certificate.SharedKeys.v29186,
       maskMove1082)]⟩,
     ⟨(blockIndex 89), (blockIndex 167), mark89, mark167, template474, [
       (EN.Certificate.SharedKeys.v28525, maskMove446), (EN.Certificate.SharedKeys.v29195,
       maskMove1082)]⟩,
     ⟨(blockIndex 89), (blockIndex 168), mark89, mark168, template475, [
       (EN.Certificate.SharedKeys.v27460, maskMove579), (EN.Certificate.SharedKeys.v28449,
       maskMove1263)]⟩,
     ⟨(blockIndex 89), (blockIndex 169), mark89, mark169, template475, [
       (EN.Certificate.SharedKeys.v27446, maskMove579), (EN.Certificate.SharedKeys.v28441,
       maskMove1263)]⟩,
     ⟨(blockIndex 89), (blockIndex 170), mark89, mark170, template475, [
       (EN.Certificate.SharedKeys.v27455, maskMove578), (EN.Certificate.SharedKeys.v28456,
       maskMove1263)]⟩,
     ⟨(blockIndex 89), (blockIndex 171), mark89, mark171, template475, [
       (EN.Certificate.SharedKeys.v27457, maskMove579), (EN.Certificate.SharedKeys.v28476,
       maskMove1263)]⟩,
     ⟨(blockIndex 89), (blockIndex 172), mark89, mark172, template475, [
       (EN.Certificate.SharedKeys.v27450, maskMove579), (EN.Certificate.SharedKeys.v28467,
       maskMove1263)]⟩,
     ⟨(blockIndex 89), (blockIndex 173), mark89, mark173, template475, [
       (EN.Certificate.SharedKeys.v27459, maskMove579), (EN.Certificate.SharedKeys.v28471,
       maskMove1263)]⟩,
     ⟨(blockIndex 89), (blockIndex 174), mark89, mark174, template476, [
       (EN.Certificate.SharedKeys.v27539, maskMove582), (EN.Certificate.SharedKeys.v28504,
       maskMove1265)]⟩,
     ⟨(blockIndex 89), (blockIndex 175), mark89, mark175, template476, [
       (EN.Certificate.SharedKeys.v27526, maskMove582), (EN.Certificate.SharedKeys.v28496,
       maskMove1265)]⟩,
     ⟨(blockIndex 89), (blockIndex 176), mark89, mark176, template476, [
       (EN.Certificate.SharedKeys.v27533, maskMove582), (EN.Certificate.SharedKeys.v28511,
       maskMove1265)]⟩,
     ⟨(blockIndex 89), (blockIndex 177), mark89, mark177, template476, [
       (EN.Certificate.SharedKeys.v27518, maskMove582), (EN.Certificate.SharedKeys.v28487,
       maskMove1265)]⟩,
     ⟨(blockIndex 89), (blockIndex 178), mark89, mark178, template476, [
       (EN.Certificate.SharedKeys.v27548, maskMove582), (EN.Certificate.SharedKeys.v28531,
       maskMove1265)]⟩,
     ⟨(blockIndex 89), (blockIndex 179), mark89, mark179, template476, [
       (EN.Certificate.SharedKeys.v27551, maskMove582), (EN.Certificate.SharedKeys.v28522,
       maskMove1265)]⟩,
     ⟨(blockIndex 89), (blockIndex 180), mark89, mark180, template476, [
       (EN.Certificate.SharedKeys.v27553, maskMove582), (EN.Certificate.SharedKeys.v28526,
       maskMove1265)]⟩] (by checked_rfl)

end Representatives11040

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11072


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 181), mark89, mark181, template477, [
      (EN.Certificate.SharedKeys.v29667, maskMove589), (EN.Certificate.SharedKeys.v29737,
      maskMove1271)]⟩,
     ⟨(blockIndex 89), (blockIndex 182), mark89, mark182, template477, [
       (EN.Certificate.SharedKeys.v29668, maskMove590), (EN.Certificate.SharedKeys.v29742,
       maskMove1271)]⟩,
     ⟨(blockIndex 89), (blockIndex 183), mark89, mark183, template477, [
       (EN.Certificate.SharedKeys.v29672, maskMove589), (EN.Certificate.SharedKeys.v29746,
       maskMove1271)]⟩,
     ⟨(blockIndex 89), (blockIndex 184), mark89, mark184, template477, [
       (EN.Certificate.SharedKeys.v29676, maskMove590), (EN.Certificate.SharedKeys.v29752,
       maskMove1271)]⟩,
     ⟨(blockIndex 89), (blockIndex 185), mark89, mark185, template477, [
       (EN.Certificate.SharedKeys.v29667, maskMove591), (EN.Certificate.SharedKeys.v29716,
       maskMove1271)]⟩,
     ⟨(blockIndex 89), (blockIndex 186), mark89, mark186, template477, [
       (EN.Certificate.SharedKeys.v29668, maskMove592), (EN.Certificate.SharedKeys.v29724,
       maskMove1271)]⟩,
     ⟨(blockIndex 89), (blockIndex 187), mark89, mark187, template477, [
       (EN.Certificate.SharedKeys.v29672, maskMove591), (EN.Certificate.SharedKeys.v29731,
       maskMove1271)]⟩,
     ⟨(blockIndex 89), (blockIndex 188), mark89, mark188, template478, [
       (EN.Certificate.SharedKeys.v29689, maskMove594), (EN.Certificate.SharedKeys.v29803,
       maskMove1274)]⟩,
     ⟨(blockIndex 89), (blockIndex 189), mark89, mark189, template478, [
       (EN.Certificate.SharedKeys.v29690, maskMove595), (EN.Certificate.SharedKeys.v29808,
       maskMove1274)]⟩,
     ⟨(blockIndex 89), (blockIndex 190), mark89, mark190, template478, [
       (EN.Certificate.SharedKeys.v29694, maskMove594), (EN.Certificate.SharedKeys.v29812,
       maskMove1274)]⟩,
     ⟨(blockIndex 89), (blockIndex 191), mark89, mark191, template478, [
       (EN.Certificate.SharedKeys.v29681, maskMove594), (EN.Certificate.SharedKeys.v29763,
       maskMove1274)]⟩,
     ⟨(blockIndex 89), (blockIndex 192), mark89, mark192, template478, [
       (EN.Certificate.SharedKeys.v29698, maskMove595), (EN.Certificate.SharedKeys.v29818,
       maskMove1274)]⟩,
     ⟨(blockIndex 89), (blockIndex 193), mark89, mark193, template478, [
       (EN.Certificate.SharedKeys.v29689, maskMove596), (EN.Certificate.SharedKeys.v29782,
       maskMove1274)]⟩,
     ⟨(blockIndex 89), (blockIndex 194), mark89, mark194, template478, [
       (EN.Certificate.SharedKeys.v29690, maskMove597), (EN.Certificate.SharedKeys.v29790,
       maskMove1274)]⟩,
     ⟨(blockIndex 89), (blockIndex 195), mark89, mark195, template478, [
       (EN.Certificate.SharedKeys.v29694, maskMove596), (EN.Certificate.SharedKeys.v29797,
       maskMove1274)]⟩,
     ⟨(blockIndex 89), (blockIndex 196), mark89, mark196, template479, [
       (EN.Certificate.SharedKeys.v27777, maskMove627), (EN.Certificate.SharedKeys.v29100,
       maskMove1309)]⟩,
     ⟨(blockIndex 89), (blockIndex 197), mark89, mark197, template479, [
       (EN.Certificate.SharedKeys.v27765, maskMove627), (EN.Certificate.SharedKeys.v29091,
       maskMove1309)]⟩,
     ⟨(blockIndex 89), (blockIndex 198), mark89, mark198, template479, [
       (EN.Certificate.SharedKeys.v27772, maskMove627), (EN.Certificate.SharedKeys.v29108,
       maskMove1309)]⟩,
     ⟨(blockIndex 89), (blockIndex 199), mark89, mark199, template479, [
       (EN.Certificate.SharedKeys.v27776, maskMove628), (EN.Certificate.SharedKeys.v29135,
       maskMove1309)]⟩,
     ⟨(blockIndex 89), (blockIndex 200), mark89, mark200, template479, [
       (EN.Certificate.SharedKeys.v27764, maskMove628), (EN.Certificate.SharedKeys.v29115,
       maskMove1309)]⟩,
     ⟨(blockIndex 89), (blockIndex 201), mark89, mark201, template479, [
       (EN.Certificate.SharedKeys.v27779, maskMove628), (EN.Certificate.SharedKeys.v29126,
       maskMove1309)]⟩,
     ⟨(blockIndex 89), (blockIndex 202), mark89, mark202, template479, [
       (EN.Certificate.SharedKeys.v27781, maskMove627), (EN.Certificate.SharedKeys.v29130,
       maskMove1309)]⟩,
     ⟨(blockIndex 89), (blockIndex 203), mark89, mark203, template480, [
       (EN.Certificate.SharedKeys.v27846, maskMove631), (EN.Certificate.SharedKeys.v29166,
       maskMove1311)]⟩,
     ⟨(blockIndex 89), (blockIndex 204), mark89, mark204, template480, [
       (EN.Certificate.SharedKeys.v27831, maskMove631), (EN.Certificate.SharedKeys.v29157,
       maskMove1311)]⟩,
     ⟨(blockIndex 89), (blockIndex 205), mark89, mark205, template480, [
       (EN.Certificate.SharedKeys.v27839, maskMove631), (EN.Certificate.SharedKeys.v29174,
       maskMove1311)]⟩,
     ⟨(blockIndex 89), (blockIndex 206), mark89, mark206, template480, [
       (EN.Certificate.SharedKeys.v27822, maskMove631), (EN.Certificate.SharedKeys.v29147,
       maskMove1311)]⟩,
     ⟨(blockIndex 89), (blockIndex 207), mark89, mark207, template480, [
       (EN.Certificate.SharedKeys.v27861, maskMove631), (EN.Certificate.SharedKeys.v29201,
       maskMove1311)]⟩,
     ⟨(blockIndex 89), (blockIndex 208), mark89, mark208, template480, [
       (EN.Certificate.SharedKeys.v27852, maskMove631), (EN.Certificate.SharedKeys.v29181,
       maskMove1311)]⟩,
     ⟨(blockIndex 89), (blockIndex 209), mark89, mark209, template480, [
       (EN.Certificate.SharedKeys.v27864, maskMove631), (EN.Certificate.SharedKeys.v29192,
       maskMove1311)]⟩,
     ⟨(blockIndex 89), (blockIndex 210), mark89, mark210, template480, [
       (EN.Certificate.SharedKeys.v27866, maskMove631), (EN.Certificate.SharedKeys.v29196,
       maskMove1311)]⟩,
     ⟨(blockIndex 89), (blockIndex 211), mark89, mark211, template481, [
       (EN.Certificate.SharedKeys.v29743, maskMove639), (EN.Certificate.SharedKeys.v29849,
       maskMove1319)]⟩,
     ⟨(blockIndex 89), (blockIndex 212), mark89, mark212, template481, [
       (EN.Certificate.SharedKeys.v29738, maskMove639), (EN.Certificate.SharedKeys.v29850,
       maskMove1320)]⟩] (by checked_rfl)

end Representatives11072

namespace Representatives11104


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 89), (blockIndex 213), mark89, mark213, template481, [
      (EN.Certificate.SharedKeys.v29747, maskMove639), (EN.Certificate.SharedKeys.v29853,
      maskMove1319)]⟩,
     ⟨(blockIndex 89), (blockIndex 214), mark89, mark214, template481, [
       (EN.Certificate.SharedKeys.v29752, maskMove639), (EN.Certificate.SharedKeys.v29857,
       maskMove1320)]⟩,
     ⟨(blockIndex 89), (blockIndex 215), mark89, mark215, template481, [
       (EN.Certificate.SharedKeys.v29725, maskMove639), (EN.Certificate.SharedKeys.v29838,
       maskMove1319)]⟩,
     ⟨(blockIndex 89), (blockIndex 216), mark89, mark216, template481, [
       (EN.Certificate.SharedKeys.v29708, maskMove639), (EN.Certificate.SharedKeys.v29830,
       maskMove1320)]⟩,
     ⟨(blockIndex 89), (blockIndex 217), mark89, mark217, template481, [
       (EN.Certificate.SharedKeys.v29717, maskMove639), (EN.Certificate.SharedKeys.v29839,
       maskMove1320)]⟩,
     ⟨(blockIndex 89), (blockIndex 218), mark89, mark218, template481, [
       (EN.Certificate.SharedKeys.v29732, maskMove639), (EN.Certificate.SharedKeys.v29844,
       maskMove1319)]⟩,
     ⟨(blockIndex 89), (blockIndex 219), mark89, mark219, template482, [
       (EN.Certificate.SharedKeys.v29809, maskMove642), (EN.Certificate.SharedKeys.v29895,
       maskMove1322)]⟩,
     ⟨(blockIndex 89), (blockIndex 220), mark89, mark220, template482, [
       (EN.Certificate.SharedKeys.v29804, maskMove642), (EN.Certificate.SharedKeys.v29896,
       maskMove1323)]⟩,
     ⟨(blockIndex 89), (blockIndex 221), mark89, mark221, template482, [
       (EN.Certificate.SharedKeys.v29813, maskMove642), (EN.Certificate.SharedKeys.v29899,
       maskMove1322)]⟩,
     ⟨(blockIndex 89), (blockIndex 222), mark89, mark222, template482, [
       (EN.Certificate.SharedKeys.v29764, maskMove642), (EN.Certificate.SharedKeys.v29865,
       maskMove1322)]⟩,
     ⟨(blockIndex 89), (blockIndex 223), mark89, mark223, template482, [
       (EN.Certificate.SharedKeys.v29818, maskMove642), (EN.Certificate.SharedKeys.v29903,
       maskMove1323)]⟩,
     ⟨(blockIndex 89), (blockIndex 224), mark89, mark224, template482, [
       (EN.Certificate.SharedKeys.v29791, maskMove642), (EN.Certificate.SharedKeys.v29884,
       maskMove1322)]⟩,
     ⟨(blockIndex 89), (blockIndex 225), mark89, mark225, template482, [
       (EN.Certificate.SharedKeys.v29774, maskMove642), (EN.Certificate.SharedKeys.v29876,
       maskMove1323)]⟩,
     ⟨(blockIndex 89), (blockIndex 226), mark89, mark226, template482, [
       (EN.Certificate.SharedKeys.v29783, maskMove642), (EN.Certificate.SharedKeys.v29885,
       maskMove1323)]⟩,
     ⟨(blockIndex 89), (blockIndex 227), mark89, mark227, template482, [
       (EN.Certificate.SharedKeys.v29798, maskMove642), (EN.Certificate.SharedKeys.v29890,
       maskMove1322)]⟩,
     ⟨(blockIndex 90), (blockIndex 90), mark90, mark90, template483, [
       (EN.Certificate.SharedKeys.v19275, maskMove300), (EN.Certificate.SharedKeys.v23094,
       maskMove953)]⟩,
     ⟨(blockIndex 90), (blockIndex 91), mark90, mark91, template483, [
       (EN.Certificate.SharedKeys.v19261, maskMove300), (EN.Certificate.SharedKeys.v23088,
       maskMove953)]⟩,
     ⟨(blockIndex 90), (blockIndex 92), mark90, mark92, template483, [
       (EN.Certificate.SharedKeys.v19276, maskMove300), (EN.Certificate.SharedKeys.v23095,
       maskMove953)]⟩,
     ⟨(blockIndex 90), (blockIndex 93), mark90, mark93, template483, [
       (EN.Certificate.SharedKeys.v19268, maskMove301), (EN.Certificate.SharedKeys.v23079,
       maskMove954)]⟩,
     ⟨(blockIndex 90), (blockIndex 94), mark90, mark94, template483, [
       (EN.Certificate.SharedKeys.v19278, maskMove300), (EN.Certificate.SharedKeys.v23097,
       maskMove953)]⟩,
     ⟨(blockIndex 90), (blockIndex 95), mark90, mark95, template483, [
       (EN.Certificate.SharedKeys.v19277, maskMove301), (EN.Certificate.SharedKeys.v23096,
       maskMove954)]⟩,
     ⟨(blockIndex 90), (blockIndex 96), mark90, mark96, template483, [
       (EN.Certificate.SharedKeys.v19279, maskMove301), (EN.Certificate.SharedKeys.v23099,
       maskMove954)]⟩,
     ⟨(blockIndex 90), (blockIndex 97), mark90, mark97, template484, [
       (EN.Certificate.SharedKeys.v26292, maskMove303), (EN.Certificate.SharedKeys.v27063,
       maskMove957)]⟩,
     ⟨(blockIndex 90), (blockIndex 98), mark90, mark98, template484, [
       (EN.Certificate.SharedKeys.v26284, maskMove303), (EN.Certificate.SharedKeys.v27064,
       maskMove957)]⟩,
     ⟨(blockIndex 90), (blockIndex 99), mark90, mark99, template484, [
       (EN.Certificate.SharedKeys.v26293, maskMove303), (EN.Certificate.SharedKeys.v27065,
       maskMove957)]⟩,
     ⟨(blockIndex 90), (blockIndex 100), mark90, mark100, template484, [
       (EN.Certificate.SharedKeys.v26296, maskMove303), (EN.Certificate.SharedKeys.v27072,
       maskMove957)]⟩,
     ⟨(blockIndex 90), (blockIndex 101), mark90, mark101, template484, [
       (EN.Certificate.SharedKeys.v26296, maskMove304), (EN.Certificate.SharedKeys.v27068,
       maskMove957)]⟩,
     ⟨(blockIndex 90), (blockIndex 102), mark90, mark102, template484, [
       (EN.Certificate.SharedKeys.v26294, maskMove303), (EN.Certificate.SharedKeys.v27067,
       maskMove957)]⟩,
     ⟨(blockIndex 90), (blockIndex 103), mark90, mark103, template484, [
       (EN.Certificate.SharedKeys.v26295, maskMove304), (EN.Certificate.SharedKeys.v27069,
       maskMove957)]⟩,
     ⟨(blockIndex 90), (blockIndex 104), mark90, mark104, template485, [
       (EN.Certificate.SharedKeys.v26346, maskMove306), (EN.Certificate.SharedKeys.v27141,
       maskMove960)]⟩,
     ⟨(blockIndex 90), (blockIndex 105), mark90, mark105, template485, [
       (EN.Certificate.SharedKeys.v26338, maskMove306), (EN.Certificate.SharedKeys.v27142,
       maskMove960)]⟩,
     ⟨(blockIndex 90), (blockIndex 106), mark90, mark106, template485, [
       (EN.Certificate.SharedKeys.v26347, maskMove306), (EN.Certificate.SharedKeys.v27143,
       maskMove960)]⟩] (by checked_rfl)

end Representatives11104

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11136


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 107), mark90, mark107, template485, [
      (EN.Certificate.SharedKeys.v26319, maskMove306), (EN.Certificate.SharedKeys.v27120,
      maskMove960)]⟩,
     ⟨(blockIndex 90), (blockIndex 108), mark90, mark108, template485, [
       (EN.Certificate.SharedKeys.v26352, maskMove306), (EN.Certificate.SharedKeys.v27150,
       maskMove960)]⟩,
     ⟨(blockIndex 90), (blockIndex 109), mark90, mark109, template485, [
       (EN.Certificate.SharedKeys.v26350, maskMove306), (EN.Certificate.SharedKeys.v27146,
       maskMove960)]⟩,
     ⟨(blockIndex 90), (blockIndex 110), mark90, mark110, template485, [
       (EN.Certificate.SharedKeys.v26348, maskMove306), (EN.Certificate.SharedKeys.v27145,
       maskMove960)]⟩,
     ⟨(blockIndex 90), (blockIndex 111), mark90, mark111, template485, [
       (EN.Certificate.SharedKeys.v26349, maskMove306), (EN.Certificate.SharedKeys.v27147,
       maskMove960)]⟩,
     ⟨(blockIndex 90), (blockIndex 146), mark90, mark146, template486, [
       (EN.Certificate.SharedKeys.v25004, maskMove443), (EN.Certificate.SharedKeys.v27347,
       maskMove1079)]⟩,
     ⟨(blockIndex 90), (blockIndex 147), mark90, mark147, template486, [
       (EN.Certificate.SharedKeys.v24998, maskMove442), (EN.Certificate.SharedKeys.v27348,
       maskMove1078)]⟩,
     ⟨(blockIndex 90), (blockIndex 148), mark90, mark148, template486, [
       (EN.Certificate.SharedKeys.v24998, maskMove443), (EN.Certificate.SharedKeys.v27348,
       maskMove1079)]⟩,
     ⟨(blockIndex 90), (blockIndex 149), mark90, mark149, template486, [
       (EN.Certificate.SharedKeys.v24990, maskMove442), (EN.Certificate.SharedKeys.v27338,
       maskMove1078)]⟩,
     ⟨(blockIndex 90), (blockIndex 150), mark90, mark150, template486, [
       (EN.Certificate.SharedKeys.v25006, maskMove443), (EN.Certificate.SharedKeys.v27352,
       maskMove1079)]⟩,
     ⟨(blockIndex 90), (blockIndex 151), mark90, mark151, template486, [
       (EN.Certificate.SharedKeys.v25005, maskMove442), (EN.Certificate.SharedKeys.v27350,
       maskMove1078)]⟩,
     ⟨(blockIndex 90), (blockIndex 152), mark90, mark152, template486, [
       (EN.Certificate.SharedKeys.v25007, maskMove442), (EN.Certificate.SharedKeys.v27351,
       maskMove1078)]⟩,
     ⟨(blockIndex 90), (blockIndex 153), mark90, mark153, template487, [
       (EN.Certificate.SharedKeys.v28543, maskMove445), (EN.Certificate.SharedKeys.v29214,
       maskMove1081)]⟩,
     ⟨(blockIndex 90), (blockIndex 154), mark90, mark154, template487, [
       (EN.Certificate.SharedKeys.v28544, maskMove445), (EN.Certificate.SharedKeys.v29215,
       maskMove1081)]⟩,
     ⟨(blockIndex 90), (blockIndex 155), mark90, mark155, template487, [
       (EN.Certificate.SharedKeys.v28545, maskMove445), (EN.Certificate.SharedKeys.v29216,
       maskMove1081)]⟩,
     ⟨(blockIndex 90), (blockIndex 156), mark90, mark156, template487, [
       (EN.Certificate.SharedKeys.v28551, maskMove445), (EN.Certificate.SharedKeys.v29223,
       maskMove1081)]⟩,
     ⟨(blockIndex 90), (blockIndex 157), mark90, mark157, template487, [
       (EN.Certificate.SharedKeys.v28547, maskMove445), (EN.Certificate.SharedKeys.v29219,
       maskMove1081)]⟩,
     ⟨(blockIndex 90), (blockIndex 158), mark90, mark158, template487, [
       (EN.Certificate.SharedKeys.v28546, maskMove445), (EN.Certificate.SharedKeys.v29218,
       maskMove1081)]⟩,
     ⟨(blockIndex 90), (blockIndex 159), mark90, mark159, template487, [
       (EN.Certificate.SharedKeys.v28548, maskMove445), (EN.Certificate.SharedKeys.v29220,
       maskMove1081)]⟩,
     ⟨(blockIndex 90), (blockIndex 160), mark90, mark160, template488, [
       (EN.Certificate.SharedKeys.v28609, maskMove447), (EN.Certificate.SharedKeys.v29292,
       maskMove1083)]⟩,
     ⟨(blockIndex 90), (blockIndex 161), mark90, mark161, template488, [
       (EN.Certificate.SharedKeys.v28610, maskMove447), (EN.Certificate.SharedKeys.v29293,
       maskMove1083)]⟩,
     ⟨(blockIndex 90), (blockIndex 162), mark90, mark162, template488, [
       (EN.Certificate.SharedKeys.v28611, maskMove447), (EN.Certificate.SharedKeys.v29294,
       maskMove1083)]⟩,
     ⟨(blockIndex 90), (blockIndex 163), mark90, mark163, template488, [
       (EN.Certificate.SharedKeys.v28590, maskMove447), (EN.Certificate.SharedKeys.v29271,
       maskMove1083)]⟩,
     ⟨(blockIndex 90), (blockIndex 164), mark90, mark164, template488, [
       (EN.Certificate.SharedKeys.v28617, maskMove447), (EN.Certificate.SharedKeys.v29301,
       maskMove1083)]⟩,
     ⟨(blockIndex 90), (blockIndex 165), mark90, mark165, template488, [
       (EN.Certificate.SharedKeys.v28613, maskMove447), (EN.Certificate.SharedKeys.v29297,
       maskMove1083)]⟩,
     ⟨(blockIndex 90), (blockIndex 166), mark90, mark166, template488, [
       (EN.Certificate.SharedKeys.v28612, maskMove447), (EN.Certificate.SharedKeys.v29296,
       maskMove1083)]⟩,
     ⟨(blockIndex 90), (blockIndex 167), mark90, mark167, template488, [
       (EN.Certificate.SharedKeys.v28614, maskMove447), (EN.Certificate.SharedKeys.v29298,
       maskMove1083)]⟩,
     ⟨(blockIndex 90), (blockIndex 168), mark90, mark168, template489, [
       (EN.Certificate.SharedKeys.v27619, maskMove580), (EN.Certificate.SharedKeys.v28673,
       maskMove1264)]⟩,
     ⟨(blockIndex 90), (blockIndex 169), mark90, mark169, template489, [
       (EN.Certificate.SharedKeys.v27613, maskMove581), (EN.Certificate.SharedKeys.v28665,
       maskMove1264)]⟩,
     ⟨(blockIndex 90), (blockIndex 170), mark90, mark170, template489, [
       (EN.Certificate.SharedKeys.v27620, maskMove581), (EN.Certificate.SharedKeys.v28674,
       maskMove1264)]⟩,
     ⟨(blockIndex 90), (blockIndex 171), mark90, mark171, template489, [
       (EN.Certificate.SharedKeys.v27624, maskMove580), (EN.Certificate.SharedKeys.v28679,
       maskMove1264)]⟩,
     ⟨(blockIndex 90), (blockIndex 172), mark90, mark172, template489, [
       (EN.Certificate.SharedKeys.v27621, maskMove580), (EN.Certificate.SharedKeys.v28676,
       maskMove1264)]⟩] (by checked_rfl)

end Representatives11136

namespace Representatives11168


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 173), mark90, mark173, template489, [
      (EN.Certificate.SharedKeys.v27622, maskMove580), (EN.Certificate.SharedKeys.v28677,
      maskMove1264)]⟩,
     ⟨(blockIndex 90), (blockIndex 174), mark90, mark174, template490, [
       (EN.Certificate.SharedKeys.v27662, maskMove583), (EN.Certificate.SharedKeys.v28739,
       maskMove1266)]⟩,
     ⟨(blockIndex 90), (blockIndex 175), mark90, mark175, template490, [
       (EN.Certificate.SharedKeys.v27655, maskMove583), (EN.Certificate.SharedKeys.v28731,
       maskMove1266)]⟩,
     ⟨(blockIndex 90), (blockIndex 176), mark90, mark176, template490, [
       (EN.Certificate.SharedKeys.v27663, maskMove583), (EN.Certificate.SharedKeys.v28740,
       maskMove1266)]⟩,
     ⟨(blockIndex 90), (blockIndex 177), mark90, mark177, template490, [
       (EN.Certificate.SharedKeys.v27638, maskMove583), (EN.Certificate.SharedKeys.v28712,
       maskMove1266)]⟩,
     ⟨(blockIndex 90), (blockIndex 178), mark90, mark178, template490, [
       (EN.Certificate.SharedKeys.v27667, maskMove583), (EN.Certificate.SharedKeys.v28745,
       maskMove1266)]⟩,
     ⟨(blockIndex 90), (blockIndex 179), mark90, mark179, template490, [
       (EN.Certificate.SharedKeys.v27664, maskMove583), (EN.Certificate.SharedKeys.v28742,
       maskMove1266)]⟩,
     ⟨(blockIndex 90), (blockIndex 180), mark90, mark180, template490, [
       (EN.Certificate.SharedKeys.v27665, maskMove583), (EN.Certificate.SharedKeys.v28743,
       maskMove1266)]⟩,
     ⟨(blockIndex 90), (blockIndex 181), mark90, mark181, template491, [
       (EN.Certificate.SharedKeys.v29709, maskMove593), (EN.Certificate.SharedKeys.v29915,
       maskMove1272)]⟩,
     ⟨(blockIndex 90), (blockIndex 182), mark90, mark182, template491, [
       (EN.Certificate.SharedKeys.v29710, maskMove593), (EN.Certificate.SharedKeys.v29916,
       maskMove1272)]⟩,
     ⟨(blockIndex 90), (blockIndex 183), mark90, mark183, template491, [
       (EN.Certificate.SharedKeys.v29711, maskMove593), (EN.Certificate.SharedKeys.v29917,
       maskMove1272)]⟩,
     ⟨(blockIndex 90), (blockIndex 184), mark90, mark184, template491, [
       (EN.Certificate.SharedKeys.v29717, maskMove593), (EN.Certificate.SharedKeys.v29923,
       maskMove1272)]⟩,
     ⟨(blockIndex 90), (blockIndex 185), mark90, mark185, template491, [
       (EN.Certificate.SharedKeys.v29712, maskMove593), (EN.Certificate.SharedKeys.v29918,
       maskMove1272)]⟩,
     ⟨(blockIndex 90), (blockIndex 186), mark90, mark186, template491, [
       (EN.Certificate.SharedKeys.v29713, maskMove593), (EN.Certificate.SharedKeys.v29919,
       maskMove1272)]⟩,
     ⟨(blockIndex 90), (blockIndex 187), mark90, mark187, template491, [
       (EN.Certificate.SharedKeys.v29714, maskMove593), (EN.Certificate.SharedKeys.v29920,
       maskMove1272)]⟩,
     ⟨(blockIndex 90), (blockIndex 188), mark90, mark188, template492, [
       (EN.Certificate.SharedKeys.v29775, maskMove598), (EN.Certificate.SharedKeys.v29961,
       maskMove1275)]⟩,
     ⟨(blockIndex 90), (blockIndex 189), mark90, mark189, template492, [
       (EN.Certificate.SharedKeys.v29776, maskMove598), (EN.Certificate.SharedKeys.v29962,
       maskMove1275)]⟩,
     ⟨(blockIndex 90), (blockIndex 190), mark90, mark190, template492, [
       (EN.Certificate.SharedKeys.v29777, maskMove598), (EN.Certificate.SharedKeys.v29963,
       maskMove1275)]⟩,
     ⟨(blockIndex 90), (blockIndex 191), mark90, mark191, template492, [
       (EN.Certificate.SharedKeys.v29756, maskMove598), (EN.Certificate.SharedKeys.v29944,
       maskMove1275)]⟩,
     ⟨(blockIndex 90), (blockIndex 192), mark90, mark192, template492, [
       (EN.Certificate.SharedKeys.v29783, maskMove598), (EN.Certificate.SharedKeys.v29969,
       maskMove1275)]⟩,
     ⟨(blockIndex 90), (blockIndex 193), mark90, mark193, template492, [
       (EN.Certificate.SharedKeys.v29778, maskMove598), (EN.Certificate.SharedKeys.v29964,
       maskMove1275)]⟩,
     ⟨(blockIndex 90), (blockIndex 194), mark90, mark194, template492, [
       (EN.Certificate.SharedKeys.v29779, maskMove598), (EN.Certificate.SharedKeys.v29965,
       maskMove1275)]⟩,
     ⟨(blockIndex 90), (blockIndex 195), mark90, mark195, template492, [
       (EN.Certificate.SharedKeys.v29780, maskMove598), (EN.Certificate.SharedKeys.v29966,
       maskMove1275)]⟩,
     ⟨(blockIndex 90), (blockIndex 196), mark90, mark196, template493, [
       (EN.Certificate.SharedKeys.v27944, maskMove629), (EN.Certificate.SharedKeys.v29368,
       maskMove1310)]⟩,
     ⟨(blockIndex 90), (blockIndex 197), mark90, mark197, template493, [
       (EN.Certificate.SharedKeys.v27937, maskMove630), (EN.Certificate.SharedKeys.v29359,
       maskMove1310)]⟩,
     ⟨(blockIndex 90), (blockIndex 198), mark90, mark198, template493, [
       (EN.Certificate.SharedKeys.v27945, maskMove630), (EN.Certificate.SharedKeys.v29369,
       maskMove1310)]⟩,
     ⟨(blockIndex 90), (blockIndex 199), mark90, mark199, template493, [
       (EN.Certificate.SharedKeys.v27950, maskMove629), (EN.Certificate.SharedKeys.v29375,
       maskMove1310)]⟩,
     ⟨(blockIndex 90), (blockIndex 200), mark90, mark200, template493, [
       (EN.Certificate.SharedKeys.v27946, maskMove629), (EN.Certificate.SharedKeys.v29370,
       maskMove1310)]⟩,
     ⟨(blockIndex 90), (blockIndex 201), mark90, mark201, template493, [
       (EN.Certificate.SharedKeys.v27947, maskMove629), (EN.Certificate.SharedKeys.v29372,
       maskMove1310)]⟩,
     ⟨(blockIndex 90), (blockIndex 202), mark90, mark202, template493, [
       (EN.Certificate.SharedKeys.v27948, maskMove629), (EN.Certificate.SharedKeys.v29373,
       maskMove1310)]⟩,
     ⟨(blockIndex 90), (blockIndex 203), mark90, mark203, template494, [
       (EN.Certificate.SharedKeys.v27995, maskMove632), (EN.Certificate.SharedKeys.v29446,
       maskMove1312)]⟩,
     ⟨(blockIndex 90), (blockIndex 204), mark90, mark204, template494, [
       (EN.Certificate.SharedKeys.v27987, maskMove632), (EN.Certificate.SharedKeys.v29437,
       maskMove1312)]⟩] (by checked_rfl)

end Representatives11168

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11200


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 90), (blockIndex 205), mark90, mark205, template494, [
      (EN.Certificate.SharedKeys.v27996, maskMove632), (EN.Certificate.SharedKeys.v29447,
      maskMove1312)]⟩,
     ⟨(blockIndex 90), (blockIndex 206), mark90, mark206, template494, [
       (EN.Certificate.SharedKeys.v27968, maskMove632), (EN.Certificate.SharedKeys.v29416,
       maskMove1312)]⟩,
     ⟨(blockIndex 90), (blockIndex 207), mark90, mark207, template494, [
       (EN.Certificate.SharedKeys.v28001, maskMove632), (EN.Certificate.SharedKeys.v29453,
       maskMove1312)]⟩,
     ⟨(blockIndex 90), (blockIndex 208), mark90, mark208, template494, [
       (EN.Certificate.SharedKeys.v27997, maskMove632), (EN.Certificate.SharedKeys.v29448,
       maskMove1312)]⟩,
     ⟨(blockIndex 90), (blockIndex 209), mark90, mark209, template494, [
       (EN.Certificate.SharedKeys.v27998, maskMove632), (EN.Certificate.SharedKeys.v29450,
       maskMove1312)]⟩,
     ⟨(blockIndex 90), (blockIndex 210), mark90, mark210, template494, [
       (EN.Certificate.SharedKeys.v27999, maskMove632), (EN.Certificate.SharedKeys.v29451,
       maskMove1312)]⟩,
     ⟨(blockIndex 90), (blockIndex 211), mark90, mark211, template495, [
       (EN.Certificate.SharedKeys.v30008, maskMove640), (EN.Certificate.SharedKeys.v30124,
       maskMove1321)]⟩,
     ⟨(blockIndex 90), (blockIndex 212), mark90, mark212, template495, [
       (EN.Certificate.SharedKeys.v30000, maskMove640), (EN.Certificate.SharedKeys.v30125,
       maskMove1321)]⟩,
     ⟨(blockIndex 90), (blockIndex 213), mark90, mark213, template495, [
       (EN.Certificate.SharedKeys.v30009, maskMove640), (EN.Certificate.SharedKeys.v30126,
       maskMove1321)]⟩,
     ⟨(blockIndex 90), (blockIndex 214), mark90, mark214, template495, [
       (EN.Certificate.SharedKeys.v30013, maskMove640), (EN.Certificate.SharedKeys.v30129,
       maskMove1321)]⟩,
     ⟨(blockIndex 90), (blockIndex 215), mark90, mark215, template495, [
       (EN.Certificate.SharedKeys.v30002, maskMove641), (EN.Certificate.SharedKeys.v30094,
       maskMove1321)]⟩,
     ⟨(blockIndex 90), (blockIndex 216), mark90, mark216, template495, [
       (EN.Certificate.SharedKeys.v29993, maskMove641), (EN.Certificate.SharedKeys.v30084,
       maskMove1321)]⟩,
     ⟨(blockIndex 90), (blockIndex 217), mark90, mark217, template495, [
       (EN.Certificate.SharedKeys.v30010, maskMove640), (EN.Certificate.SharedKeys.v30103,
       maskMove1321)]⟩,
     ⟨(blockIndex 90), (blockIndex 218), mark90, mark218, template495, [
       (EN.Certificate.SharedKeys.v30011, maskMove640), (EN.Certificate.SharedKeys.v30111,
       maskMove1321)]⟩,
     ⟨(blockIndex 90), (blockIndex 219), mark90, mark219, template496, [
       (EN.Certificate.SharedKeys.v30051, maskMove643), (EN.Certificate.SharedKeys.v30215,
       maskMove1324)]⟩,
     ⟨(blockIndex 90), (blockIndex 220), mark90, mark220, template496, [
       (EN.Certificate.SharedKeys.v30043, maskMove643), (EN.Certificate.SharedKeys.v30216,
       maskMove1324)]⟩,
     ⟨(blockIndex 90), (blockIndex 221), mark90, mark221, template496, [
       (EN.Certificate.SharedKeys.v30052, maskMove643), (EN.Certificate.SharedKeys.v30217,
       maskMove1324)]⟩,
     ⟨(blockIndex 90), (blockIndex 222), mark90, mark222, template496, [
       (EN.Certificate.SharedKeys.v30027, maskMove643), (EN.Certificate.SharedKeys.v30152,
       maskMove1324)]⟩,
     ⟨(blockIndex 90), (blockIndex 223), mark90, mark223, template496, [
       (EN.Certificate.SharedKeys.v30056, maskMove643), (EN.Certificate.SharedKeys.v30220,
       maskMove1324)]⟩,
     ⟨(blockIndex 90), (blockIndex 224), mark90, mark224, template496, [
       (EN.Certificate.SharedKeys.v30045, maskMove644), (EN.Certificate.SharedKeys.v30185,
       maskMove1324)]⟩,
     ⟨(blockIndex 90), (blockIndex 225), mark90, mark225, template496, [
       (EN.Certificate.SharedKeys.v30036, maskMove644), (EN.Certificate.SharedKeys.v30175,
       maskMove1324)]⟩,
     ⟨(blockIndex 90), (blockIndex 226), mark90, mark226, template496, [
       (EN.Certificate.SharedKeys.v30053, maskMove643), (EN.Certificate.SharedKeys.v30194,
       maskMove1324)]⟩,
     ⟨(blockIndex 90), (blockIndex 227), mark90, mark227, template496, [
       (EN.Certificate.SharedKeys.v30054, maskMove643), (EN.Certificate.SharedKeys.v30202,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 91), mark91, mark91, template483, [
       (EN.Certificate.SharedKeys.v19259, maskMove300), (EN.Certificate.SharedKeys.v23087,
       maskMove953)]⟩,
     ⟨(blockIndex 91), (blockIndex 92), mark91, mark92, template483, [
       (EN.Certificate.SharedKeys.v19262, maskMove300), (EN.Certificate.SharedKeys.v23089,
       maskMove953)]⟩,
     ⟨(blockIndex 91), (blockIndex 93), mark91, mark93, template483, [
       (EN.Certificate.SharedKeys.v19260, maskMove301), (EN.Certificate.SharedKeys.v23078,
       maskMove954)]⟩,
     ⟨(blockIndex 91), (blockIndex 94), mark91, mark94, template483, [
       (EN.Certificate.SharedKeys.v19264, maskMove300), (EN.Certificate.SharedKeys.v23091,
       maskMove953)]⟩,
     ⟨(blockIndex 91), (blockIndex 95), mark91, mark95, template483, [
       (EN.Certificate.SharedKeys.v19263, maskMove301), (EN.Certificate.SharedKeys.v23090,
       maskMove954)]⟩,
     ⟨(blockIndex 91), (blockIndex 96), mark91, mark96, template483, [
       (EN.Certificate.SharedKeys.v19265, maskMove301), (EN.Certificate.SharedKeys.v23093,
       maskMove954)]⟩,
     ⟨(blockIndex 91), (blockIndex 97), mark91, mark97, template484, [
       (EN.Certificate.SharedKeys.v26284, maskMove303), (EN.Certificate.SharedKeys.v27064,
       maskMove957)]⟩,
     ⟨(blockIndex 91), (blockIndex 98), mark91, mark98, template484, [
       (EN.Certificate.SharedKeys.v26282, maskMove303), (EN.Certificate.SharedKeys.v27073,
       maskMove957)]⟩,
     ⟨(blockIndex 91), (blockIndex 99), mark91, mark99, template484, [
       (EN.Certificate.SharedKeys.v26285, maskMove303), (EN.Certificate.SharedKeys.v27074,
       maskMove957)]⟩] (by checked_rfl)

end Representatives11200

namespace Representatives11232


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 100), mark91, mark100, template484, [
      (EN.Certificate.SharedKeys.v26288, maskMove303), (EN.Certificate.SharedKeys.v27081,
      maskMove957)]⟩,
     ⟨(blockIndex 91), (blockIndex 101), mark91, mark101, template484, [
       (EN.Certificate.SharedKeys.v26290, maskMove303), (EN.Certificate.SharedKeys.v27077,
       maskMove957)]⟩,
     ⟨(blockIndex 91), (blockIndex 102), mark91, mark102, template484, [
       (EN.Certificate.SharedKeys.v26286, maskMove303), (EN.Certificate.SharedKeys.v27076,
       maskMove957)]⟩,
     ⟨(blockIndex 91), (blockIndex 103), mark91, mark103, template484, [
       (EN.Certificate.SharedKeys.v26289, maskMove303), (EN.Certificate.SharedKeys.v27078,
       maskMove957)]⟩,
     ⟨(blockIndex 91), (blockIndex 104), mark91, mark104, template485, [
       (EN.Certificate.SharedKeys.v26338, maskMove306), (EN.Certificate.SharedKeys.v27142,
       maskMove960)]⟩,
     ⟨(blockIndex 91), (blockIndex 105), mark91, mark105, template485, [
       (EN.Certificate.SharedKeys.v26337, maskMove306), (EN.Certificate.SharedKeys.v27151,
       maskMove960)]⟩,
     ⟨(blockIndex 91), (blockIndex 106), mark91, mark106, template485, [
       (EN.Certificate.SharedKeys.v26339, maskMove306), (EN.Certificate.SharedKeys.v27152,
       maskMove960)]⟩,
     ⟨(blockIndex 91), (blockIndex 107), mark91, mark107, template485, [
       (EN.Certificate.SharedKeys.v26318, maskMove306), (EN.Certificate.SharedKeys.v27121,
       maskMove960)]⟩,
     ⟨(blockIndex 91), (blockIndex 108), mark91, mark108, template485, [
       (EN.Certificate.SharedKeys.v26344, maskMove306), (EN.Certificate.SharedKeys.v27159,
       maskMove960)]⟩,
     ⟨(blockIndex 91), (blockIndex 109), mark91, mark109, template485, [
       (EN.Certificate.SharedKeys.v26342, maskMove306), (EN.Certificate.SharedKeys.v27155,
       maskMove960)]⟩,
     ⟨(blockIndex 91), (blockIndex 110), mark91, mark110, template485, [
       (EN.Certificate.SharedKeys.v26340, maskMove306), (EN.Certificate.SharedKeys.v27154,
       maskMove960)]⟩,
     ⟨(blockIndex 91), (blockIndex 111), mark91, mark111, template485, [
       (EN.Certificate.SharedKeys.v26341, maskMove306), (EN.Certificate.SharedKeys.v27156,
       maskMove960)]⟩,
     ⟨(blockIndex 91), (blockIndex 147), mark91, mark147, template486, [
       (EN.Certificate.SharedKeys.v24996, maskMove442), (EN.Certificate.SharedKeys.v27353,
       maskMove1078)]⟩,
     ⟨(blockIndex 91), (blockIndex 148), mark91, mark148, template486, [
       (EN.Certificate.SharedKeys.v24997, maskMove443), (EN.Certificate.SharedKeys.v27354,
       maskMove1079)]⟩,
     ⟨(blockIndex 91), (blockIndex 149), mark91, mark149, template486, [
       (EN.Certificate.SharedKeys.v24988, maskMove442), (EN.Certificate.SharedKeys.v27339,
       maskMove1078)]⟩,
     ⟨(blockIndex 91), (blockIndex 150), mark91, mark150, template486, [
       (EN.Certificate.SharedKeys.v25001, maskMove442), (EN.Certificate.SharedKeys.v27360,
       maskMove1078)]⟩,
     ⟨(blockIndex 91), (blockIndex 151), mark91, mark151, template486, [
       (EN.Certificate.SharedKeys.v24999, maskMove442), (EN.Certificate.SharedKeys.v27356,
       maskMove1078)]⟩,
     ⟨(blockIndex 91), (blockIndex 152), mark91, mark152, template486, [
       (EN.Certificate.SharedKeys.v25002, maskMove442), (EN.Certificate.SharedKeys.v27357,
       maskMove1078)]⟩,
     ⟨(blockIndex 91), (blockIndex 153), mark91, mark153, template487, [
       (EN.Certificate.SharedKeys.v28544, maskMove445), (EN.Certificate.SharedKeys.v29215,
       maskMove1081)]⟩,
     ⟨(blockIndex 91), (blockIndex 154), mark91, mark154, template487, [
       (EN.Certificate.SharedKeys.v28552, maskMove445), (EN.Certificate.SharedKeys.v29224,
       maskMove1081)]⟩,
     ⟨(blockIndex 91), (blockIndex 155), mark91, mark155, template487, [
       (EN.Certificate.SharedKeys.v28553, maskMove445), (EN.Certificate.SharedKeys.v29225,
       maskMove1081)]⟩,
     ⟨(blockIndex 91), (blockIndex 156), mark91, mark156, template487, [
       (EN.Certificate.SharedKeys.v28559, maskMove445), (EN.Certificate.SharedKeys.v29232,
       maskMove1081)]⟩,
     ⟨(blockIndex 91), (blockIndex 157), mark91, mark157, template487, [
       (EN.Certificate.SharedKeys.v28555, maskMove445), (EN.Certificate.SharedKeys.v29228,
       maskMove1081)]⟩,
     ⟨(blockIndex 91), (blockIndex 158), mark91, mark158, template487, [
       (EN.Certificate.SharedKeys.v28554, maskMove445), (EN.Certificate.SharedKeys.v29227,
       maskMove1081)]⟩,
     ⟨(blockIndex 91), (blockIndex 159), mark91, mark159, template487, [
       (EN.Certificate.SharedKeys.v28556, maskMove445), (EN.Certificate.SharedKeys.v29229,
       maskMove1081)]⟩,
     ⟨(blockIndex 91), (blockIndex 160), mark91, mark160, template488, [
       (EN.Certificate.SharedKeys.v28610, maskMove447), (EN.Certificate.SharedKeys.v29293,
       maskMove1083)]⟩,
     ⟨(blockIndex 91), (blockIndex 161), mark91, mark161, template488, [
       (EN.Certificate.SharedKeys.v28618, maskMove447), (EN.Certificate.SharedKeys.v29302,
       maskMove1083)]⟩,
     ⟨(blockIndex 91), (blockIndex 162), mark91, mark162, template488, [
       (EN.Certificate.SharedKeys.v28619, maskMove447), (EN.Certificate.SharedKeys.v29303,
       maskMove1083)]⟩,
     ⟨(blockIndex 91), (blockIndex 163), mark91, mark163, template488, [
       (EN.Certificate.SharedKeys.v28591, maskMove447), (EN.Certificate.SharedKeys.v29272,
       maskMove1083)]⟩,
     ⟨(blockIndex 91), (blockIndex 164), mark91, mark164, template488, [
       (EN.Certificate.SharedKeys.v28625, maskMove447), (EN.Certificate.SharedKeys.v29310,
       maskMove1083)]⟩,
     ⟨(blockIndex 91), (blockIndex 165), mark91, mark165, template488, [
       (EN.Certificate.SharedKeys.v28621, maskMove447), (EN.Certificate.SharedKeys.v29306,
       maskMove1083)]⟩,
     ⟨(blockIndex 91), (blockIndex 166), mark91, mark166, template488, [
       (EN.Certificate.SharedKeys.v28620, maskMove447), (EN.Certificate.SharedKeys.v29305,
       maskMove1083)]⟩] (by checked_rfl)

end Representatives11232

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11264


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 167), mark91, mark167, template488, [
      (EN.Certificate.SharedKeys.v28622, maskMove447), (EN.Certificate.SharedKeys.v29307,
      maskMove1083)]⟩,
     ⟨(blockIndex 91), (blockIndex 168), mark91, mark168, template489, [
       (EN.Certificate.SharedKeys.v27613, maskMove581), (EN.Certificate.SharedKeys.v28665,
       maskMove1264)]⟩,
     ⟨(blockIndex 91), (blockIndex 169), mark91, mark169, template489, [
       (EN.Certificate.SharedKeys.v27610, maskMove581), (EN.Certificate.SharedKeys.v28664,
       maskMove1264)]⟩,
     ⟨(blockIndex 91), (blockIndex 170), mark91, mark170, template489, [
       (EN.Certificate.SharedKeys.v27612, maskMove581), (EN.Certificate.SharedKeys.v28666,
       maskMove1264)]⟩,
     ⟨(blockIndex 91), (blockIndex 171), mark91, mark171, template489, [
       (EN.Certificate.SharedKeys.v27615, maskMove581), (EN.Certificate.SharedKeys.v28671,
       maskMove1264)]⟩,
     ⟨(blockIndex 91), (blockIndex 172), mark91, mark172, template489, [
       (EN.Certificate.SharedKeys.v27616, maskMove581), (EN.Certificate.SharedKeys.v28668,
       maskMove1264)]⟩,
     ⟨(blockIndex 91), (blockIndex 173), mark91, mark173, template489, [
       (EN.Certificate.SharedKeys.v27617, maskMove581), (EN.Certificate.SharedKeys.v28669,
       maskMove1264)]⟩,
     ⟨(blockIndex 91), (blockIndex 174), mark91, mark174, template490, [
       (EN.Certificate.SharedKeys.v27655, maskMove583), (EN.Certificate.SharedKeys.v28731,
       maskMove1266)]⟩,
     ⟨(blockIndex 91), (blockIndex 175), mark91, mark175, template490, [
       (EN.Certificate.SharedKeys.v27654, maskMove583), (EN.Certificate.SharedKeys.v28730,
       maskMove1266)]⟩,
     ⟨(blockIndex 91), (blockIndex 176), mark91, mark176, template490, [
       (EN.Certificate.SharedKeys.v27656, maskMove583), (EN.Certificate.SharedKeys.v28732,
       maskMove1266)]⟩,
     ⟨(blockIndex 91), (blockIndex 177), mark91, mark177, template490, [
       (EN.Certificate.SharedKeys.v27637, maskMove583), (EN.Certificate.SharedKeys.v28711,
       maskMove1266)]⟩,
     ⟨(blockIndex 91), (blockIndex 178), mark91, mark178, template490, [
       (EN.Certificate.SharedKeys.v27660, maskMove583), (EN.Certificate.SharedKeys.v28737,
       maskMove1266)]⟩,
     ⟨(blockIndex 91), (blockIndex 179), mark91, mark179, template490, [
       (EN.Certificate.SharedKeys.v27657, maskMove583), (EN.Certificate.SharedKeys.v28734,
       maskMove1266)]⟩,
     ⟨(blockIndex 91), (blockIndex 180), mark91, mark180, template490, [
       (EN.Certificate.SharedKeys.v27658, maskMove583), (EN.Certificate.SharedKeys.v28735,
       maskMove1266)]⟩,
     ⟨(blockIndex 91), (blockIndex 181), mark91, mark181, template491, [
       (EN.Certificate.SharedKeys.v29710, maskMove593), (EN.Certificate.SharedKeys.v29916,
       maskMove1272)]⟩,
     ⟨(blockIndex 91), (blockIndex 182), mark91, mark182, template491, [
       (EN.Certificate.SharedKeys.v29718, maskMove593), (EN.Certificate.SharedKeys.v29924,
       maskMove1272)]⟩,
     ⟨(blockIndex 91), (blockIndex 183), mark91, mark183, template491, [
       (EN.Certificate.SharedKeys.v29719, maskMove593), (EN.Certificate.SharedKeys.v29925,
       maskMove1272)]⟩,
     ⟨(blockIndex 91), (blockIndex 184), mark91, mark184, template491, [
       (EN.Certificate.SharedKeys.v29725, maskMove593), (EN.Certificate.SharedKeys.v29930,
       maskMove1272)]⟩,
     ⟨(blockIndex 91), (blockIndex 185), mark91, mark185, template491, [
       (EN.Certificate.SharedKeys.v29720, maskMove593), (EN.Certificate.SharedKeys.v29919,
       maskMove1273)]⟩,
     ⟨(blockIndex 91), (blockIndex 186), mark91, mark186, template491, [
       (EN.Certificate.SharedKeys.v29721, maskMove593), (EN.Certificate.SharedKeys.v29926,
       maskMove1272)]⟩,
     ⟨(blockIndex 91), (blockIndex 187), mark91, mark187, template491, [
       (EN.Certificate.SharedKeys.v29722, maskMove593), (EN.Certificate.SharedKeys.v29927,
       maskMove1272)]⟩,
     ⟨(blockIndex 91), (blockIndex 188), mark91, mark188, template492, [
       (EN.Certificate.SharedKeys.v29776, maskMove598), (EN.Certificate.SharedKeys.v29962,
       maskMove1275)]⟩,
     ⟨(blockIndex 91), (blockIndex 189), mark91, mark189, template492, [
       (EN.Certificate.SharedKeys.v29784, maskMove598), (EN.Certificate.SharedKeys.v29970,
       maskMove1275)]⟩,
     ⟨(blockIndex 91), (blockIndex 190), mark91, mark190, template492, [
       (EN.Certificate.SharedKeys.v29785, maskMove598), (EN.Certificate.SharedKeys.v29971,
       maskMove1275)]⟩,
     ⟨(blockIndex 91), (blockIndex 191), mark91, mark191, template492, [
       (EN.Certificate.SharedKeys.v29757, maskMove598), (EN.Certificate.SharedKeys.v29945,
       maskMove1275)]⟩,
     ⟨(blockIndex 91), (blockIndex 192), mark91, mark192, template492, [
       (EN.Certificate.SharedKeys.v29791, maskMove598), (EN.Certificate.SharedKeys.v29976,
       maskMove1275)]⟩,
     ⟨(blockIndex 91), (blockIndex 193), mark91, mark193, template492, [
       (EN.Certificate.SharedKeys.v29786, maskMove598), (EN.Certificate.SharedKeys.v29965,
       maskMove1276)]⟩,
     ⟨(blockIndex 91), (blockIndex 194), mark91, mark194, template492, [
       (EN.Certificate.SharedKeys.v29787, maskMove598), (EN.Certificate.SharedKeys.v29972,
       maskMove1275)]⟩,
     ⟨(blockIndex 91), (blockIndex 195), mark91, mark195, template492, [
       (EN.Certificate.SharedKeys.v29788, maskMove598), (EN.Certificate.SharedKeys.v29973,
       maskMove1275)]⟩,
     ⟨(blockIndex 91), (blockIndex 196), mark91, mark196, template493, [
       (EN.Certificate.SharedKeys.v27937, maskMove630), (EN.Certificate.SharedKeys.v29359,
       maskMove1310)]⟩,
     ⟨(blockIndex 91), (blockIndex 197), mark91, mark197, template493, [
       (EN.Certificate.SharedKeys.v27934, maskMove630), (EN.Certificate.SharedKeys.v29358,
       maskMove1310)]⟩,
     ⟨(blockIndex 91), (blockIndex 198), mark91, mark198, template493, [
       (EN.Certificate.SharedKeys.v27936, maskMove630), (EN.Certificate.SharedKeys.v29360,
       maskMove1310)]⟩] (by checked_rfl)

end Representatives11264

namespace Representatives11296


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 199), mark91, mark199, template493, [
      (EN.Certificate.SharedKeys.v27940, maskMove630), (EN.Certificate.SharedKeys.v29366,
      maskMove1310)]⟩,
     ⟨(blockIndex 91), (blockIndex 200), mark91, mark200, template493, [
       (EN.Certificate.SharedKeys.v27938, maskMove630), (EN.Certificate.SharedKeys.v29361,
       maskMove1310)]⟩,
     ⟨(blockIndex 91), (blockIndex 201), mark91, mark201, template493, [
       (EN.Certificate.SharedKeys.v27941, maskMove630), (EN.Certificate.SharedKeys.v29363,
       maskMove1310)]⟩,
     ⟨(blockIndex 91), (blockIndex 202), mark91, mark202, template493, [
       (EN.Certificate.SharedKeys.v27942, maskMove630), (EN.Certificate.SharedKeys.v29364,
       maskMove1310)]⟩,
     ⟨(blockIndex 91), (blockIndex 203), mark91, mark203, template494, [
       (EN.Certificate.SharedKeys.v27987, maskMove632), (EN.Certificate.SharedKeys.v29437,
       maskMove1312)]⟩,
     ⟨(blockIndex 91), (blockIndex 204), mark91, mark204, template494, [
       (EN.Certificate.SharedKeys.v27986, maskMove632), (EN.Certificate.SharedKeys.v29436,
       maskMove1312)]⟩,
     ⟨(blockIndex 91), (blockIndex 205), mark91, mark205, template494, [
       (EN.Certificate.SharedKeys.v27988, maskMove632), (EN.Certificate.SharedKeys.v29438,
       maskMove1312)]⟩,
     ⟨(blockIndex 91), (blockIndex 206), mark91, mark206, template494, [
       (EN.Certificate.SharedKeys.v27967, maskMove632), (EN.Certificate.SharedKeys.v29415,
       maskMove1312)]⟩,
     ⟨(blockIndex 91), (blockIndex 207), mark91, mark207, template494, [
       (EN.Certificate.SharedKeys.v27993, maskMove632), (EN.Certificate.SharedKeys.v29444,
       maskMove1312)]⟩,
     ⟨(blockIndex 91), (blockIndex 208), mark91, mark208, template494, [
       (EN.Certificate.SharedKeys.v27989, maskMove632), (EN.Certificate.SharedKeys.v29439,
       maskMove1312)]⟩,
     ⟨(blockIndex 91), (blockIndex 209), mark91, mark209, template494, [
       (EN.Certificate.SharedKeys.v27990, maskMove632), (EN.Certificate.SharedKeys.v29441,
       maskMove1312)]⟩,
     ⟨(blockIndex 91), (blockIndex 210), mark91, mark210, template494, [
       (EN.Certificate.SharedKeys.v27991, maskMove632), (EN.Certificate.SharedKeys.v29442,
       maskMove1312)]⟩,
     ⟨(blockIndex 91), (blockIndex 211), mark91, mark211, template495, [
       (EN.Certificate.SharedKeys.v30000, maskMove640), (EN.Certificate.SharedKeys.v30125,
       maskMove1321)]⟩,
     ⟨(blockIndex 91), (blockIndex 212), mark91, mark212, template495, [
       (EN.Certificate.SharedKeys.v29999, maskMove640), (EN.Certificate.SharedKeys.v30130,
       maskMove1321)]⟩,
     ⟨(blockIndex 91), (blockIndex 213), mark91, mark213, template495, [
       (EN.Certificate.SharedKeys.v30001, maskMove640), (EN.Certificate.SharedKeys.v30131,
       maskMove1321)]⟩,
     ⟨(blockIndex 91), (blockIndex 214), mark91, mark214, template495, [
       (EN.Certificate.SharedKeys.v30006, maskMove640), (EN.Certificate.SharedKeys.v30134,
       maskMove1321)]⟩,
     ⟨(blockIndex 91), (blockIndex 215), mark91, mark215, template495, [
       (EN.Certificate.SharedKeys.v30003, maskMove640), (EN.Certificate.SharedKeys.v30095,
       maskMove1321)]⟩,
     ⟨(blockIndex 91), (blockIndex 216), mark91, mark216, template495, [
       (EN.Certificate.SharedKeys.v29994, maskMove641), (EN.Certificate.SharedKeys.v30085,
       maskMove1321)]⟩,
     ⟨(blockIndex 91), (blockIndex 217), mark91, mark217, template495, [
       (EN.Certificate.SharedKeys.v30002, maskMove640), (EN.Certificate.SharedKeys.v30104,
       maskMove1321)]⟩,
     ⟨(blockIndex 91), (blockIndex 218), mark91, mark218, template495, [
       (EN.Certificate.SharedKeys.v30004, maskMove640), (EN.Certificate.SharedKeys.v30112,
       maskMove1321)]⟩,
     ⟨(blockIndex 91), (blockIndex 219), mark91, mark219, template496, [
       (EN.Certificate.SharedKeys.v30043, maskMove643), (EN.Certificate.SharedKeys.v30216,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 220), mark91, mark220, template496, [
       (EN.Certificate.SharedKeys.v30042, maskMove643), (EN.Certificate.SharedKeys.v30221,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 221), mark91, mark221, template496, [
       (EN.Certificate.SharedKeys.v30044, maskMove643), (EN.Certificate.SharedKeys.v30222,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 222), mark91, mark222, template496, [
       (EN.Certificate.SharedKeys.v30026, maskMove643), (EN.Certificate.SharedKeys.v30153,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 223), mark91, mark223, template496, [
       (EN.Certificate.SharedKeys.v30049, maskMove643), (EN.Certificate.SharedKeys.v30225,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 224), mark91, mark224, template496, [
       (EN.Certificate.SharedKeys.v30046, maskMove643), (EN.Certificate.SharedKeys.v30186,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 225), mark91, mark225, template496, [
       (EN.Certificate.SharedKeys.v30037, maskMove644), (EN.Certificate.SharedKeys.v30176,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 226), mark91, mark226, template496, [
       (EN.Certificate.SharedKeys.v30045, maskMove643), (EN.Certificate.SharedKeys.v30195,
       maskMove1324)]⟩,
     ⟨(blockIndex 91), (blockIndex 227), mark91, mark227, template496, [
       (EN.Certificate.SharedKeys.v30047, maskMove643), (EN.Certificate.SharedKeys.v30203,
       maskMove1324)]⟩,
     ⟨(blockIndex 92), (blockIndex 92), mark92, mark92, template483, [
       (EN.Certificate.SharedKeys.v19280, maskMove300), (EN.Certificate.SharedKeys.v23100,
       maskMove953)]⟩,
     ⟨(blockIndex 92), (blockIndex 93), mark92, mark93, template483, [
       (EN.Certificate.SharedKeys.v19269, maskMove301), (EN.Certificate.SharedKeys.v23080,
       maskMove954)]⟩,
     ⟨(blockIndex 92), (blockIndex 94), mark92, mark94, template483, [
       (EN.Certificate.SharedKeys.v19282, maskMove300), (EN.Certificate.SharedKeys.v23102,
       maskMove953)]⟩] (by checked_rfl)

end Representatives11296

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11328


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 95), mark92, mark95, template483, [
      (EN.Certificate.SharedKeys.v19281, maskMove301), (EN.Certificate.SharedKeys.v23101,
      maskMove954)]⟩,
     ⟨(blockIndex 92), (blockIndex 96), mark92, mark96, template483, [
       (EN.Certificate.SharedKeys.v19283, maskMove301), (EN.Certificate.SharedKeys.v23104,
       maskMove954)]⟩,
     ⟨(blockIndex 92), (blockIndex 97), mark92, mark97, template484, [
       (EN.Certificate.SharedKeys.v26293, maskMove303), (EN.Certificate.SharedKeys.v27065,
       maskMove957)]⟩,
     ⟨(blockIndex 92), (blockIndex 98), mark92, mark98, template484, [
       (EN.Certificate.SharedKeys.v26285, maskMove303), (EN.Certificate.SharedKeys.v27074,
       maskMove957)]⟩,
     ⟨(blockIndex 92), (blockIndex 99), mark92, mark99, template484, [
       (EN.Certificate.SharedKeys.v26298, maskMove303), (EN.Certificate.SharedKeys.v27082,
       maskMove957)]⟩,
     ⟨(blockIndex 92), (blockIndex 100), mark92, mark100, template484, [
       (EN.Certificate.SharedKeys.v26301, maskMove303), (EN.Certificate.SharedKeys.v27089,
       maskMove957)]⟩,
     ⟨(blockIndex 92), (blockIndex 101), mark92, mark101, template484, [
       (EN.Certificate.SharedKeys.v26301, maskMove304), (EN.Certificate.SharedKeys.v27085,
       maskMove957)]⟩,
     ⟨(blockIndex 92), (blockIndex 102), mark92, mark102, template484, [
       (EN.Certificate.SharedKeys.v26299, maskMove303), (EN.Certificate.SharedKeys.v27084,
       maskMove957)]⟩,
     ⟨(blockIndex 92), (blockIndex 103), mark92, mark103, template484, [
       (EN.Certificate.SharedKeys.v26300, maskMove304), (EN.Certificate.SharedKeys.v27086,
       maskMove957)]⟩,
     ⟨(blockIndex 92), (blockIndex 104), mark92, mark104, template485, [
       (EN.Certificate.SharedKeys.v26347, maskMove306), (EN.Certificate.SharedKeys.v27143,
       maskMove960)]⟩,
     ⟨(blockIndex 92), (blockIndex 105), mark92, mark105, template485, [
       (EN.Certificate.SharedKeys.v26339, maskMove306), (EN.Certificate.SharedKeys.v27152,
       maskMove960)]⟩,
     ⟨(blockIndex 92), (blockIndex 106), mark92, mark106, template485, [
       (EN.Certificate.SharedKeys.v26354, maskMove306), (EN.Certificate.SharedKeys.v27160,
       maskMove960)]⟩,
     ⟨(blockIndex 92), (blockIndex 107), mark92, mark107, template485, [
       (EN.Certificate.SharedKeys.v26320, maskMove306), (EN.Certificate.SharedKeys.v27122,
       maskMove960)]⟩,
     ⟨(blockIndex 92), (blockIndex 108), mark92, mark108, template485, [
       (EN.Certificate.SharedKeys.v26359, maskMove306), (EN.Certificate.SharedKeys.v27167,
       maskMove960)]⟩,
     ⟨(blockIndex 92), (blockIndex 109), mark92, mark109, template485, [
       (EN.Certificate.SharedKeys.v26357, maskMove306), (EN.Certificate.SharedKeys.v27163,
       maskMove960)]⟩,
     ⟨(blockIndex 92), (blockIndex 110), mark92, mark110, template485, [
       (EN.Certificate.SharedKeys.v26355, maskMove306), (EN.Certificate.SharedKeys.v27162,
       maskMove960)]⟩,
     ⟨(blockIndex 92), (blockIndex 111), mark92, mark111, template485, [
       (EN.Certificate.SharedKeys.v26356, maskMove306), (EN.Certificate.SharedKeys.v27164,
       maskMove960)]⟩,
     ⟨(blockIndex 92), (blockIndex 147), mark92, mark147, template486, [
       (EN.Certificate.SharedKeys.v24997, maskMove443), (EN.Certificate.SharedKeys.v27354,
       maskMove1079)]⟩,
     ⟨(blockIndex 92), (blockIndex 149), mark92, mark149, template486, [
       (EN.Certificate.SharedKeys.v24989, maskMove442), (EN.Certificate.SharedKeys.v27340,
       maskMove1078)]⟩,
     ⟨(blockIndex 92), (blockIndex 150), mark92, mark150, template486, [
       (EN.Certificate.SharedKeys.v25001, maskMove443), (EN.Certificate.SharedKeys.v27360,
       maskMove1079)]⟩,
     ⟨(blockIndex 92), (blockIndex 151), mark92, mark151, template486, [
       (EN.Certificate.SharedKeys.v25000, maskMove443), (EN.Certificate.SharedKeys.v27358,
       maskMove1079)]⟩,
     ⟨(blockIndex 92), (blockIndex 152), mark92, mark152, template486, [
       (EN.Certificate.SharedKeys.v25003, maskMove443), (EN.Certificate.SharedKeys.v27359,
       maskMove1079)]⟩,
     ⟨(blockIndex 92), (blockIndex 153), mark92, mark153, template487, [
       (EN.Certificate.SharedKeys.v28545, maskMove445), (EN.Certificate.SharedKeys.v29216,
       maskMove1081)]⟩,
     ⟨(blockIndex 92), (blockIndex 154), mark92, mark154, template487, [
       (EN.Certificate.SharedKeys.v28553, maskMove445), (EN.Certificate.SharedKeys.v29225,
       maskMove1081)]⟩,
     ⟨(blockIndex 92), (blockIndex 155), mark92, mark155, template487, [
       (EN.Certificate.SharedKeys.v28560, maskMove445), (EN.Certificate.SharedKeys.v29233,
       maskMove1081)]⟩,
     ⟨(blockIndex 92), (blockIndex 156), mark92, mark156, template487, [
       (EN.Certificate.SharedKeys.v28566, maskMove445), (EN.Certificate.SharedKeys.v29240,
       maskMove1081)]⟩,
     ⟨(blockIndex 92), (blockIndex 157), mark92, mark157, template487, [
       (EN.Certificate.SharedKeys.v28562, maskMove445), (EN.Certificate.SharedKeys.v29236,
       maskMove1081)]⟩,
     ⟨(blockIndex 92), (blockIndex 158), mark92, mark158, template487, [
       (EN.Certificate.SharedKeys.v28561, maskMove445), (EN.Certificate.SharedKeys.v29235,
       maskMove1081)]⟩,
     ⟨(blockIndex 92), (blockIndex 159), mark92, mark159, template487, [
       (EN.Certificate.SharedKeys.v28563, maskMove445), (EN.Certificate.SharedKeys.v29237,
       maskMove1081)]⟩,
     ⟨(blockIndex 92), (blockIndex 160), mark92, mark160, template488, [
       (EN.Certificate.SharedKeys.v28611, maskMove447), (EN.Certificate.SharedKeys.v29294,
       maskMove1083)]⟩,
     ⟨(blockIndex 92), (blockIndex 161), mark92, mark161, template488, [
       (EN.Certificate.SharedKeys.v28619, maskMove447), (EN.Certificate.SharedKeys.v29303,
       maskMove1083)]⟩,
     ⟨(blockIndex 92), (blockIndex 162), mark92, mark162, template488, [
       (EN.Certificate.SharedKeys.v28626, maskMove447), (EN.Certificate.SharedKeys.v29311,
       maskMove1083)]⟩] (by checked_rfl)

end Representatives11328

namespace Representatives11360


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 163), mark92, mark163, template488, [
      (EN.Certificate.SharedKeys.v28592, maskMove447), (EN.Certificate.SharedKeys.v29273,
      maskMove1083)]⟩,
     ⟨(blockIndex 92), (blockIndex 164), mark92, mark164, template488, [
       (EN.Certificate.SharedKeys.v28632, maskMove447), (EN.Certificate.SharedKeys.v29318,
       maskMove1083)]⟩,
     ⟨(blockIndex 92), (blockIndex 165), mark92, mark165, template488, [
       (EN.Certificate.SharedKeys.v28628, maskMove447), (EN.Certificate.SharedKeys.v29314,
       maskMove1083)]⟩,
     ⟨(blockIndex 92), (blockIndex 166), mark92, mark166, template488, [
       (EN.Certificate.SharedKeys.v28627, maskMove447), (EN.Certificate.SharedKeys.v29313,
       maskMove1083)]⟩,
     ⟨(blockIndex 92), (blockIndex 167), mark92, mark167, template488, [
       (EN.Certificate.SharedKeys.v28629, maskMove447), (EN.Certificate.SharedKeys.v29315,
       maskMove1083)]⟩,
     ⟨(blockIndex 92), (blockIndex 168), mark92, mark168, template489, [
       (EN.Certificate.SharedKeys.v27620, maskMove581), (EN.Certificate.SharedKeys.v28674,
       maskMove1264)]⟩,
     ⟨(blockIndex 92), (blockIndex 169), mark92, mark169, template489, [
       (EN.Certificate.SharedKeys.v27612, maskMove581), (EN.Certificate.SharedKeys.v28666,
       maskMove1264)]⟩,
     ⟨(blockIndex 92), (blockIndex 170), mark92, mark170, template489, [
       (EN.Certificate.SharedKeys.v27619, maskMove581), (EN.Certificate.SharedKeys.v28681,
       maskMove1264)]⟩,
     ⟨(blockIndex 92), (blockIndex 171), mark92, mark171, template489, [
       (EN.Certificate.SharedKeys.v27622, maskMove581), (EN.Certificate.SharedKeys.v28686,
       maskMove1264)]⟩,
     ⟨(blockIndex 92), (blockIndex 172), mark92, mark172, template489, [
       (EN.Certificate.SharedKeys.v27623, maskMove581), (EN.Certificate.SharedKeys.v28683,
       maskMove1264)]⟩,
     ⟨(blockIndex 92), (blockIndex 173), mark92, mark173, template489, [
       (EN.Certificate.SharedKeys.v27624, maskMove581), (EN.Certificate.SharedKeys.v28684,
       maskMove1264)]⟩,
     ⟨(blockIndex 92), (blockIndex 174), mark92, mark174, template490, [
       (EN.Certificate.SharedKeys.v27663, maskMove583), (EN.Certificate.SharedKeys.v28740,
       maskMove1266)]⟩,
     ⟨(blockIndex 92), (blockIndex 175), mark92, mark175, template490, [
       (EN.Certificate.SharedKeys.v27656, maskMove583), (EN.Certificate.SharedKeys.v28732,
       maskMove1266)]⟩,
     ⟨(blockIndex 92), (blockIndex 176), mark92, mark176, template490, [
       (EN.Certificate.SharedKeys.v27669, maskMove583), (EN.Certificate.SharedKeys.v28747,
       maskMove1266)]⟩,
     ⟨(blockIndex 92), (blockIndex 177), mark92, mark177, template490, [
       (EN.Certificate.SharedKeys.v27639, maskMove583), (EN.Certificate.SharedKeys.v28713,
       maskMove1266)]⟩,
     ⟨(blockIndex 92), (blockIndex 178), mark92, mark178, template490, [
       (EN.Certificate.SharedKeys.v27673, maskMove583), (EN.Certificate.SharedKeys.v28752,
       maskMove1266)]⟩,
     ⟨(blockIndex 92), (blockIndex 179), mark92, mark179, template490, [
       (EN.Certificate.SharedKeys.v27670, maskMove583), (EN.Certificate.SharedKeys.v28749,
       maskMove1266)]⟩,
     ⟨(blockIndex 92), (blockIndex 180), mark92, mark180, template490, [
       (EN.Certificate.SharedKeys.v27671, maskMove583), (EN.Certificate.SharedKeys.v28750,
       maskMove1266)]⟩,
     ⟨(blockIndex 92), (blockIndex 181), mark92, mark181, template491, [
       (EN.Certificate.SharedKeys.v29711, maskMove593), (EN.Certificate.SharedKeys.v29917,
       maskMove1272)]⟩,
     ⟨(blockIndex 92), (blockIndex 182), mark92, mark182, template491, [
       (EN.Certificate.SharedKeys.v29719, maskMove593), (EN.Certificate.SharedKeys.v29925,
       maskMove1272)]⟩,
     ⟨(blockIndex 92), (blockIndex 183), mark92, mark183, template491, [
       (EN.Certificate.SharedKeys.v29726, maskMove593), (EN.Certificate.SharedKeys.v29931,
       maskMove1272)]⟩,
     ⟨(blockIndex 92), (blockIndex 184), mark92, mark184, template491, [
       (EN.Certificate.SharedKeys.v29732, maskMove593), (EN.Certificate.SharedKeys.v29935,
       maskMove1272)]⟩,
     ⟨(blockIndex 92), (blockIndex 185), mark92, mark185, template491, [
       (EN.Certificate.SharedKeys.v29727, maskMove593), (EN.Certificate.SharedKeys.v29920,
       maskMove1273)]⟩,
     ⟨(blockIndex 92), (blockIndex 186), mark92, mark186, template491, [
       (EN.Certificate.SharedKeys.v29728, maskMove593), (EN.Certificate.SharedKeys.v29927,
       maskMove1273)]⟩,
     ⟨(blockIndex 92), (blockIndex 187), mark92, mark187, template491, [
       (EN.Certificate.SharedKeys.v29729, maskMove593), (EN.Certificate.SharedKeys.v29932,
       maskMove1272)]⟩,
     ⟨(blockIndex 92), (blockIndex 188), mark92, mark188, template492, [
       (EN.Certificate.SharedKeys.v29777, maskMove598), (EN.Certificate.SharedKeys.v29963,
       maskMove1275)]⟩,
     ⟨(blockIndex 92), (blockIndex 189), mark92, mark189, template492, [
       (EN.Certificate.SharedKeys.v29785, maskMove598), (EN.Certificate.SharedKeys.v29971,
       maskMove1275)]⟩,
     ⟨(blockIndex 92), (blockIndex 190), mark92, mark190, template492, [
       (EN.Certificate.SharedKeys.v29792, maskMove598), (EN.Certificate.SharedKeys.v29977,
       maskMove1275)]⟩,
     ⟨(blockIndex 92), (blockIndex 191), mark92, mark191, template492, [
       (EN.Certificate.SharedKeys.v29758, maskMove598), (EN.Certificate.SharedKeys.v29946,
       maskMove1275)]⟩,
     ⟨(blockIndex 92), (blockIndex 192), mark92, mark192, template492, [
       (EN.Certificate.SharedKeys.v29798, maskMove598), (EN.Certificate.SharedKeys.v29981,
       maskMove1275)]⟩,
     ⟨(blockIndex 92), (blockIndex 193), mark92, mark193, template492, [
       (EN.Certificate.SharedKeys.v29793, maskMove598), (EN.Certificate.SharedKeys.v29966,
       maskMove1276)]⟩,
     ⟨(blockIndex 92), (blockIndex 194), mark92, mark194, template492, [
       (EN.Certificate.SharedKeys.v29794, maskMove598), (EN.Certificate.SharedKeys.v29973,
       maskMove1276)]⟩] (by checked_rfl)

end Representatives11360

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11392


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 195), mark92, mark195, template492, [
      (EN.Certificate.SharedKeys.v29795, maskMove598), (EN.Certificate.SharedKeys.v29978,
      maskMove1275)]⟩,
     ⟨(blockIndex 92), (blockIndex 196), mark92, mark196, template493, [
       (EN.Certificate.SharedKeys.v27945, maskMove630), (EN.Certificate.SharedKeys.v29369,
       maskMove1310)]⟩,
     ⟨(blockIndex 92), (blockIndex 197), mark92, mark197, template493, [
       (EN.Certificate.SharedKeys.v27936, maskMove630), (EN.Certificate.SharedKeys.v29360,
       maskMove1310)]⟩,
     ⟨(blockIndex 92), (blockIndex 198), mark92, mark198, template493, [
       (EN.Certificate.SharedKeys.v27944, maskMove630), (EN.Certificate.SharedKeys.v29377,
       maskMove1310)]⟩,
     ⟨(blockIndex 92), (blockIndex 199), mark92, mark199, template493, [
       (EN.Certificate.SharedKeys.v27948, maskMove630), (EN.Certificate.SharedKeys.v29383,
       maskMove1310)]⟩,
     ⟨(blockIndex 92), (blockIndex 200), mark92, mark200, template493, [
       (EN.Certificate.SharedKeys.v27946, maskMove630), (EN.Certificate.SharedKeys.v29378,
       maskMove1310)]⟩,
     ⟨(blockIndex 92), (blockIndex 201), mark92, mark201, template493, [
       (EN.Certificate.SharedKeys.v27949, maskMove630), (EN.Certificate.SharedKeys.v29380,
       maskMove1310)]⟩,
     ⟨(blockIndex 92), (blockIndex 202), mark92, mark202, template493, [
       (EN.Certificate.SharedKeys.v27950, maskMove630), (EN.Certificate.SharedKeys.v29381,
       maskMove1310)]⟩,
     ⟨(blockIndex 92), (blockIndex 203), mark92, mark203, template494, [
       (EN.Certificate.SharedKeys.v27996, maskMove632), (EN.Certificate.SharedKeys.v29447,
       maskMove1312)]⟩,
     ⟨(blockIndex 92), (blockIndex 204), mark92, mark204, template494, [
       (EN.Certificate.SharedKeys.v27988, maskMove632), (EN.Certificate.SharedKeys.v29438,
       maskMove1312)]⟩,
     ⟨(blockIndex 92), (blockIndex 205), mark92, mark205, template494, [
       (EN.Certificate.SharedKeys.v28003, maskMove632), (EN.Certificate.SharedKeys.v29455,
       maskMove1312)]⟩,
     ⟨(blockIndex 92), (blockIndex 206), mark92, mark206, template494, [
       (EN.Certificate.SharedKeys.v27969, maskMove632), (EN.Certificate.SharedKeys.v29417,
       maskMove1312)]⟩,
     ⟨(blockIndex 92), (blockIndex 207), mark92, mark207, template494, [
       (EN.Certificate.SharedKeys.v28008, maskMove632), (EN.Certificate.SharedKeys.v29461,
       maskMove1312)]⟩,
     ⟨(blockIndex 92), (blockIndex 208), mark92, mark208, template494, [
       (EN.Certificate.SharedKeys.v28004, maskMove632), (EN.Certificate.SharedKeys.v29456,
       maskMove1312)]⟩,
     ⟨(blockIndex 92), (blockIndex 209), mark92, mark209, template494, [
       (EN.Certificate.SharedKeys.v28005, maskMove632), (EN.Certificate.SharedKeys.v29458,
       maskMove1312)]⟩,
     ⟨(blockIndex 92), (blockIndex 210), mark92, mark210, template494, [
       (EN.Certificate.SharedKeys.v28006, maskMove632), (EN.Certificate.SharedKeys.v29459,
       maskMove1312)]⟩,
     ⟨(blockIndex 92), (blockIndex 211), mark92, mark211, template495, [
       (EN.Certificate.SharedKeys.v30009, maskMove640), (EN.Certificate.SharedKeys.v30126,
       maskMove1321)]⟩,
     ⟨(blockIndex 92), (blockIndex 212), mark92, mark212, template495, [
       (EN.Certificate.SharedKeys.v30001, maskMove640), (EN.Certificate.SharedKeys.v30131,
       maskMove1321)]⟩,
     ⟨(blockIndex 92), (blockIndex 213), mark92, mark213, template495, [
       (EN.Certificate.SharedKeys.v30015, maskMove640), (EN.Certificate.SharedKeys.v30135,
       maskMove1321)]⟩,
     ⟨(blockIndex 92), (blockIndex 214), mark92, mark214, template495, [
       (EN.Certificate.SharedKeys.v30018, maskMove640), (EN.Certificate.SharedKeys.v30138,
       maskMove1321)]⟩,
     ⟨(blockIndex 92), (blockIndex 215), mark92, mark215, template495, [
       (EN.Certificate.SharedKeys.v30004, maskMove641), (EN.Certificate.SharedKeys.v30096,
       maskMove1321)]⟩,
     ⟨(blockIndex 92), (blockIndex 216), mark92, mark216, template495, [
       (EN.Certificate.SharedKeys.v29995, maskMove641), (EN.Certificate.SharedKeys.v30086,
       maskMove1321)]⟩,
     ⟨(blockIndex 92), (blockIndex 217), mark92, mark217, template495, [
       (EN.Certificate.SharedKeys.v30011, maskMove641), (EN.Certificate.SharedKeys.v30105,
       maskMove1321)]⟩,
     ⟨(blockIndex 92), (blockIndex 218), mark92, mark218, template495, [
       (EN.Certificate.SharedKeys.v30016, maskMove640), (EN.Certificate.SharedKeys.v30113,
       maskMove1321)]⟩,
     ⟨(blockIndex 92), (blockIndex 219), mark92, mark219, template496, [
       (EN.Certificate.SharedKeys.v30052, maskMove643), (EN.Certificate.SharedKeys.v30217,
       maskMove1324)]⟩,
     ⟨(blockIndex 92), (blockIndex 220), mark92, mark220, template496, [
       (EN.Certificate.SharedKeys.v30044, maskMove643), (EN.Certificate.SharedKeys.v30222,
       maskMove1324)]⟩,
     ⟨(blockIndex 92), (blockIndex 221), mark92, mark221, template496, [
       (EN.Certificate.SharedKeys.v30058, maskMove643), (EN.Certificate.SharedKeys.v30226,
       maskMove1324)]⟩,
     ⟨(blockIndex 92), (blockIndex 222), mark92, mark222, template496, [
       (EN.Certificate.SharedKeys.v30028, maskMove643), (EN.Certificate.SharedKeys.v30154,
       maskMove1324)]⟩,
     ⟨(blockIndex 92), (blockIndex 223), mark92, mark223, template496, [
       (EN.Certificate.SharedKeys.v30061, maskMove643), (EN.Certificate.SharedKeys.v30229,
       maskMove1324)]⟩,
     ⟨(blockIndex 92), (blockIndex 224), mark92, mark224, template496, [
       (EN.Certificate.SharedKeys.v30047, maskMove644), (EN.Certificate.SharedKeys.v30187,
       maskMove1324)]⟩,
     ⟨(blockIndex 92), (blockIndex 225), mark92, mark225, template496, [
       (EN.Certificate.SharedKeys.v30038, maskMove644), (EN.Certificate.SharedKeys.v30177,
       maskMove1324)]⟩,
     ⟨(blockIndex 92), (blockIndex 226), mark92, mark226, template496, [
       (EN.Certificate.SharedKeys.v30054, maskMove644), (EN.Certificate.SharedKeys.v30196,
       maskMove1324)]⟩] (by checked_rfl)

end Representatives11392

namespace Representatives11424


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 92), (blockIndex 227), mark92, mark227, template496, [
      (EN.Certificate.SharedKeys.v30059, maskMove643), (EN.Certificate.SharedKeys.v30204,
      maskMove1324)]⟩,
     ⟨(blockIndex 93), (blockIndex 93), mark93, mark93, template483, [
       (EN.Certificate.SharedKeys.v19267, maskMove300), (EN.Certificate.SharedKeys.v23077,
       maskMove953)]⟩,
     ⟨(blockIndex 93), (blockIndex 94), mark93, mark94, template483, [
       (EN.Certificate.SharedKeys.v19272, maskMove300), (EN.Certificate.SharedKeys.v23083,
       maskMove953)]⟩,
     ⟨(blockIndex 93), (blockIndex 95), mark93, mark95, template483, [
       (EN.Certificate.SharedKeys.v19271, maskMove300), (EN.Certificate.SharedKeys.v23082,
       maskMove953)]⟩,
     ⟨(blockIndex 93), (blockIndex 96), mark93, mark96, template483, [
       (EN.Certificate.SharedKeys.v19274, maskMove300), (EN.Certificate.SharedKeys.v23086,
       maskMove953)]⟩,
     ⟨(blockIndex 93), (blockIndex 97), mark93, mark97, template484, [
       (EN.Certificate.SharedKeys.v26284, maskMove304), (EN.Certificate.SharedKeys.v27053,
       maskMove957)]⟩,
     ⟨(blockIndex 93), (blockIndex 98), mark93, mark98, template484, [
       (EN.Certificate.SharedKeys.v26283, maskMove303), (EN.Certificate.SharedKeys.v27054,
       maskMove957)]⟩,
     ⟨(blockIndex 93), (blockIndex 99), mark93, mark99, template484, [
       (EN.Certificate.SharedKeys.v26285, maskMove304), (EN.Certificate.SharedKeys.v27055,
       maskMove957)]⟩,
     ⟨(blockIndex 93), (blockIndex 100), mark93, mark100, template484, [
       (EN.Certificate.SharedKeys.v26290, maskMove304), (EN.Certificate.SharedKeys.v27062,
       maskMove957)]⟩,
     ⟨(blockIndex 93), (blockIndex 101), mark93, mark101, template484, [
       (EN.Certificate.SharedKeys.v26288, maskMove304), (EN.Certificate.SharedKeys.v27058,
       maskMove957)]⟩,
     ⟨(blockIndex 93), (blockIndex 102), mark93, mark102, template484, [
       (EN.Certificate.SharedKeys.v26286, maskMove304), (EN.Certificate.SharedKeys.v27057,
       maskMove957)]⟩,
     ⟨(blockIndex 93), (blockIndex 103), mark93, mark103, template484, [
       (EN.Certificate.SharedKeys.v26287, maskMove304), (EN.Certificate.SharedKeys.v27059,
       maskMove957)]⟩,
     ⟨(blockIndex 93), (blockIndex 104), mark93, mark104, template485, [
       (EN.Certificate.SharedKeys.v26329, maskMove306), (EN.Certificate.SharedKeys.v27131,
       maskMove960)]⟩,
     ⟨(blockIndex 93), (blockIndex 105), mark93, mark105, template485, [
       (EN.Certificate.SharedKeys.v26328, maskMove306), (EN.Certificate.SharedKeys.v27132,
       maskMove960)]⟩,
     ⟨(blockIndex 93), (blockIndex 106), mark93, mark106, template485, [
       (EN.Certificate.SharedKeys.v26330, maskMove306), (EN.Certificate.SharedKeys.v27133,
       maskMove960)]⟩,
     ⟨(blockIndex 93), (blockIndex 107), mark93, mark107, template485, [
       (EN.Certificate.SharedKeys.v26317, maskMove306), (EN.Certificate.SharedKeys.v27119,
       maskMove960)]⟩,
     ⟨(blockIndex 93), (blockIndex 108), mark93, mark108, template485, [
       (EN.Certificate.SharedKeys.v26335, maskMove306), (EN.Certificate.SharedKeys.v27140,
       maskMove960)]⟩,
     ⟨(blockIndex 93), (blockIndex 109), mark93, mark109, template485, [
       (EN.Certificate.SharedKeys.v26333, maskMove306), (EN.Certificate.SharedKeys.v27136,
       maskMove960)]⟩,
     ⟨(blockIndex 93), (blockIndex 110), mark93, mark110, template485, [
       (EN.Certificate.SharedKeys.v26331, maskMove306), (EN.Certificate.SharedKeys.v27135,
       maskMove960)]⟩,
     ⟨(blockIndex 93), (blockIndex 111), mark93, mark111, template485, [
       (EN.Certificate.SharedKeys.v26332, maskMove306), (EN.Certificate.SharedKeys.v27137,
       maskMove960)]⟩,
     ⟨(blockIndex 93), (blockIndex 149), mark93, mark149, template486, [
       (EN.Certificate.SharedKeys.v24987, maskMove443), (EN.Certificate.SharedKeys.v27337,
       maskMove1079)]⟩,
     ⟨(blockIndex 93), (blockIndex 150), mark93, mark150, template486, [
       (EN.Certificate.SharedKeys.v24993, maskMove443), (EN.Certificate.SharedKeys.v27346,
       maskMove1079)]⟩,
     ⟨(blockIndex 93), (blockIndex 151), mark93, mark151, template486, [
       (EN.Certificate.SharedKeys.v24992, maskMove443), (EN.Certificate.SharedKeys.v27344,
       maskMove1079)]⟩,
     ⟨(blockIndex 93), (blockIndex 152), mark93, mark152, template486, [
       (EN.Certificate.SharedKeys.v24995, maskMove443), (EN.Certificate.SharedKeys.v27345,
       maskMove1079)]⟩,
     ⟨(blockIndex 93), (blockIndex 153), mark93, mark153, template487, [
       (EN.Certificate.SharedKeys.v28534, maskMove445), (EN.Certificate.SharedKeys.v29204,
       maskMove1081)]⟩,
     ⟨(blockIndex 93), (blockIndex 154), mark93, mark154, template487, [
       (EN.Certificate.SharedKeys.v28535, maskMove445), (EN.Certificate.SharedKeys.v29205,
       maskMove1081)]⟩,
     ⟨(blockIndex 93), (blockIndex 155), mark93, mark155, template487, [
       (EN.Certificate.SharedKeys.v28536, maskMove445), (EN.Certificate.SharedKeys.v29206,
       maskMove1081)]⟩,
     ⟨(blockIndex 93), (blockIndex 156), mark93, mark156, template487, [
       (EN.Certificate.SharedKeys.v28542, maskMove445), (EN.Certificate.SharedKeys.v29213,
       maskMove1081)]⟩,
     ⟨(blockIndex 93), (blockIndex 157), mark93, mark157, template487, [
       (EN.Certificate.SharedKeys.v28538, maskMove445), (EN.Certificate.SharedKeys.v29209,
       maskMove1081)]⟩,
     ⟨(blockIndex 93), (blockIndex 158), mark93, mark158, template487, [
       (EN.Certificate.SharedKeys.v28537, maskMove445), (EN.Certificate.SharedKeys.v29208,
       maskMove1081)]⟩,
     ⟨(blockIndex 93), (blockIndex 159), mark93, mark159, template487, [
       (EN.Certificate.SharedKeys.v28539, maskMove445), (EN.Certificate.SharedKeys.v29210,
       maskMove1081)]⟩,
     ⟨(blockIndex 93), (blockIndex 160), mark93, mark160, template488, [
       (EN.Certificate.SharedKeys.v28600, maskMove447), (EN.Certificate.SharedKeys.v29282,
       maskMove1083)]⟩] (by checked_rfl)

end Representatives11424

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock313.B0005 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11456


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 161), mark93, mark161, template488, [
      (EN.Certificate.SharedKeys.v28601, maskMove447), (EN.Certificate.SharedKeys.v29283,
      maskMove1083)]⟩,
     ⟨(blockIndex 93), (blockIndex 162), mark93, mark162, template488, [
       (EN.Certificate.SharedKeys.v28602, maskMove447), (EN.Certificate.SharedKeys.v29284,
       maskMove1083)]⟩,
     ⟨(blockIndex 93), (blockIndex 163), mark93, mark163, template488, [
       (EN.Certificate.SharedKeys.v28589, maskMove447), (EN.Certificate.SharedKeys.v29270,
       maskMove1083)]⟩,
     ⟨(blockIndex 93), (blockIndex 164), mark93, mark164, template488, [
       (EN.Certificate.SharedKeys.v28608, maskMove447), (EN.Certificate.SharedKeys.v29291,
       maskMove1083)]⟩,
     ⟨(blockIndex 93), (blockIndex 165), mark93, mark165, template488, [
       (EN.Certificate.SharedKeys.v28604, maskMove447), (EN.Certificate.SharedKeys.v29287,
       maskMove1083)]⟩,
     ⟨(blockIndex 93), (blockIndex 166), mark93, mark166, template488, [
       (EN.Certificate.SharedKeys.v28603, maskMove447), (EN.Certificate.SharedKeys.v29286,
       maskMove1083)]⟩,
     ⟨(blockIndex 93), (blockIndex 167), mark93, mark167, template488, [
       (EN.Certificate.SharedKeys.v28605, maskMove447), (EN.Certificate.SharedKeys.v29288,
       maskMove1083)]⟩,
     ⟨(blockIndex 93), (blockIndex 168), mark93, mark168, template489, [
       (EN.Certificate.SharedKeys.v27612, maskMove580), (EN.Certificate.SharedKeys.v28656,
       maskMove1264)]⟩,
     ⟨(blockIndex 93), (blockIndex 169), mark93, mark169, template489, [
       (EN.Certificate.SharedKeys.v27611, maskMove581), (EN.Certificate.SharedKeys.v28655,
       maskMove1264)]⟩,
     ⟨(blockIndex 93), (blockIndex 170), mark93, mark170, template489, [
       (EN.Certificate.SharedKeys.v27613, maskMove580), (EN.Certificate.SharedKeys.v28657,
       maskMove1264)]⟩,
     ⟨(blockIndex 93), (blockIndex 171), mark93, mark171, template489, [
       (EN.Certificate.SharedKeys.v27617, maskMove580), (EN.Certificate.SharedKeys.v28662,
       maskMove1264)]⟩,
     ⟨(blockIndex 93), (blockIndex 172), mark93, mark172, template489, [
       (EN.Certificate.SharedKeys.v27614, maskMove580), (EN.Certificate.SharedKeys.v28659,
       maskMove1264)]⟩,
     ⟨(blockIndex 93), (blockIndex 173), mark93, mark173, template489, [
       (EN.Certificate.SharedKeys.v27615, maskMove580), (EN.Certificate.SharedKeys.v28660,
       maskMove1264)]⟩,
     ⟨(blockIndex 93), (blockIndex 174), mark93, mark174, template490, [
       (EN.Certificate.SharedKeys.v27647, maskMove583), (EN.Certificate.SharedKeys.v28722,
       maskMove1266)]⟩,
     ⟨(blockIndex 93), (blockIndex 175), mark93, mark175, template490, [
       (EN.Certificate.SharedKeys.v27646, maskMove583), (EN.Certificate.SharedKeys.v28721,
       maskMove1266)]⟩,
     ⟨(blockIndex 93), (blockIndex 176), mark93, mark176, template490, [
       (EN.Certificate.SharedKeys.v27648, maskMove583), (EN.Certificate.SharedKeys.v28723,
       maskMove1266)]⟩,
     ⟨(blockIndex 93), (blockIndex 177), mark93, mark177, template490, [
       (EN.Certificate.SharedKeys.v27636, maskMove583), (EN.Certificate.SharedKeys.v28710,
       maskMove1266)]⟩,
     ⟨(blockIndex 93), (blockIndex 178), mark93, mark178, template490, [
       (EN.Certificate.SharedKeys.v27652, maskMove583), (EN.Certificate.SharedKeys.v28728,
       maskMove1266)]⟩,
     ⟨(blockIndex 93), (blockIndex 179), mark93, mark179, template490, [
       (EN.Certificate.SharedKeys.v27649, maskMove583), (EN.Certificate.SharedKeys.v28725,
       maskMove1266)]⟩,
     ⟨(blockIndex 93), (blockIndex 180), mark93, mark180, template490, [
       (EN.Certificate.SharedKeys.v27650, maskMove583), (EN.Certificate.SharedKeys.v28726,
       maskMove1266)]⟩,
     ⟨(blockIndex 93), (blockIndex 181), mark93, mark181, template491, [
       (EN.Certificate.SharedKeys.v29700, maskMove593), (EN.Certificate.SharedKeys.v29905,
       maskMove1272)]⟩,
     ⟨(blockIndex 93), (blockIndex 182), mark93, mark182, template491, [
       (EN.Certificate.SharedKeys.v29701, maskMove593), (EN.Certificate.SharedKeys.v29906,
       maskMove1272)]⟩,
     ⟨(blockIndex 93), (blockIndex 183), mark93, mark183, template491, [
       (EN.Certificate.SharedKeys.v29702, maskMove593), (EN.Certificate.SharedKeys.v29907,
       maskMove1272)]⟩,
     ⟨(blockIndex 93), (blockIndex 184), mark93, mark184, template491, [
       (EN.Certificate.SharedKeys.v29708, maskMove593), (EN.Certificate.SharedKeys.v29914,
       maskMove1272)]⟩,
     ⟨(blockIndex 93), (blockIndex 185), mark93, mark185, template491, [
       (EN.Certificate.SharedKeys.v29703, maskMove593), (EN.Certificate.SharedKeys.v29909,
       maskMove1272)]⟩,
     ⟨(blockIndex 93), (blockIndex 186), mark93, mark186, template491, [
       (EN.Certificate.SharedKeys.v29704, maskMove593), (EN.Certificate.SharedKeys.v29910,
       maskMove1272)]⟩,
     ⟨(blockIndex 93), (blockIndex 187), mark93, mark187, template491, [
       (EN.Certificate.SharedKeys.v29705, maskMove593), (EN.Certificate.SharedKeys.v29911,
       maskMove1272)]⟩,
     ⟨(blockIndex 93), (blockIndex 188), mark93, mark188, template492, [
       (EN.Certificate.SharedKeys.v29766, maskMove598), (EN.Certificate.SharedKeys.v29951,
       maskMove1275)]⟩,
     ⟨(blockIndex 93), (blockIndex 189), mark93, mark189, template492, [
       (EN.Certificate.SharedKeys.v29767, maskMove598), (EN.Certificate.SharedKeys.v29952,
       maskMove1275)]⟩,
     ⟨(blockIndex 93), (blockIndex 190), mark93, mark190, template492, [
       (EN.Certificate.SharedKeys.v29768, maskMove598), (EN.Certificate.SharedKeys.v29953,
       maskMove1275)]⟩,
     ⟨(blockIndex 93), (blockIndex 191), mark93, mark191, template492, [
       (EN.Certificate.SharedKeys.v29755, maskMove598), (EN.Certificate.SharedKeys.v29943,
       maskMove1275)]⟩,
     ⟨(blockIndex 93), (blockIndex 192), mark93, mark192, template492, [
       (EN.Certificate.SharedKeys.v29774, maskMove598), (EN.Certificate.SharedKeys.v29960,
       maskMove1275)]⟩] (by checked_rfl)

end Representatives11456

namespace Representatives11488


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 193), mark93, mark193, template492, [
      (EN.Certificate.SharedKeys.v29769, maskMove598), (EN.Certificate.SharedKeys.v29955,
      maskMove1275)]⟩,
     ⟨(blockIndex 93), (blockIndex 194), mark93, mark194, template492, [
       (EN.Certificate.SharedKeys.v29770, maskMove598), (EN.Certificate.SharedKeys.v29956,
       maskMove1275)]⟩,
     ⟨(blockIndex 93), (blockIndex 195), mark93, mark195, template492, [
       (EN.Certificate.SharedKeys.v29771, maskMove598), (EN.Certificate.SharedKeys.v29957,
       maskMove1275)]⟩,
     ⟨(blockIndex 93), (blockIndex 196), mark93, mark196, template493, [
       (EN.Certificate.SharedKeys.v27936, maskMove629), (EN.Certificate.SharedKeys.v29349,
       maskMove1310)]⟩,
     ⟨(blockIndex 93), (blockIndex 197), mark93, mark197, template493, [
       (EN.Certificate.SharedKeys.v27935, maskMove630), (EN.Certificate.SharedKeys.v29348,
       maskMove1310)]⟩,
     ⟨(blockIndex 93), (blockIndex 198), mark93, mark198, template493, [
       (EN.Certificate.SharedKeys.v27937, maskMove629), (EN.Certificate.SharedKeys.v29350,
       maskMove1310)]⟩,
     ⟨(blockIndex 93), (blockIndex 199), mark93, mark199, template493, [
       (EN.Certificate.SharedKeys.v27942, maskMove629), (EN.Certificate.SharedKeys.v29356,
       maskMove1310)]⟩,
     ⟨(blockIndex 93), (blockIndex 200), mark93, mark200, template493, [
       (EN.Certificate.SharedKeys.v27938, maskMove629), (EN.Certificate.SharedKeys.v29351,
       maskMove1310)]⟩,
     ⟨(blockIndex 93), (blockIndex 201), mark93, mark201, template493, [
       (EN.Certificate.SharedKeys.v27939, maskMove629), (EN.Certificate.SharedKeys.v29353,
       maskMove1310)]⟩,
     ⟨(blockIndex 93), (blockIndex 202), mark93, mark202, template493, [
       (EN.Certificate.SharedKeys.v27940, maskMove629), (EN.Certificate.SharedKeys.v29354,
       maskMove1310)]⟩,
     ⟨(blockIndex 93), (blockIndex 203), mark93, mark203, template494, [
       (EN.Certificate.SharedKeys.v27978, maskMove632), (EN.Certificate.SharedKeys.v29427,
       maskMove1312)]⟩,
     ⟨(blockIndex 93), (blockIndex 204), mark93, mark204, template494, [
       (EN.Certificate.SharedKeys.v27977, maskMove632), (EN.Certificate.SharedKeys.v29426,
       maskMove1312)]⟩,
     ⟨(blockIndex 93), (blockIndex 205), mark93, mark205, template494, [
       (EN.Certificate.SharedKeys.v27979, maskMove632), (EN.Certificate.SharedKeys.v29428,
       maskMove1312)]⟩,
     ⟨(blockIndex 93), (blockIndex 206), mark93, mark206, template494, [
       (EN.Certificate.SharedKeys.v27966, maskMove632), (EN.Certificate.SharedKeys.v29414,
       maskMove1312)]⟩,
     ⟨(blockIndex 93), (blockIndex 207), mark93, mark207, template494, [
       (EN.Certificate.SharedKeys.v27984, maskMove632), (EN.Certificate.SharedKeys.v29434,
       maskMove1312)]⟩,
     ⟨(blockIndex 93), (blockIndex 208), mark93, mark208, template494, [
       (EN.Certificate.SharedKeys.v27980, maskMove632), (EN.Certificate.SharedKeys.v29429,
       maskMove1312)]⟩,
     ⟨(blockIndex 93), (blockIndex 209), mark93, mark209, template494, [
       (EN.Certificate.SharedKeys.v27981, maskMove632), (EN.Certificate.SharedKeys.v29431,
       maskMove1312)]⟩,
     ⟨(blockIndex 93), (blockIndex 210), mark93, mark210, template494, [
       (EN.Certificate.SharedKeys.v27982, maskMove632), (EN.Certificate.SharedKeys.v29432,
       maskMove1312)]⟩,
     ⟨(blockIndex 93), (blockIndex 211), mark93, mark211, template495, [
       (EN.Certificate.SharedKeys.v29990, maskMove640), (EN.Certificate.SharedKeys.v30118,
       maskMove1321)]⟩,
     ⟨(blockIndex 93), (blockIndex 212), mark93, mark212, template495, [
       (EN.Certificate.SharedKeys.v29989, maskMove640), (EN.Certificate.SharedKeys.v30119,
       maskMove1321)]⟩,
     ⟨(blockIndex 93), (blockIndex 213), mark93, mark213, template495, [
       (EN.Certificate.SharedKeys.v29991, maskMove640), (EN.Certificate.SharedKeys.v30120,
       maskMove1321)]⟩,
     ⟨(blockIndex 93), (blockIndex 214), mark93, mark214, template495, [
       (EN.Certificate.SharedKeys.v29997, maskMove640), (EN.Certificate.SharedKeys.v30123,
       maskMove1321)]⟩,
     ⟨(blockIndex 93), (blockIndex 215), mark93, mark215, template495, [
       (EN.Certificate.SharedKeys.v29994, maskMove640), (EN.Certificate.SharedKeys.v30093,
       maskMove1321)]⟩,
     ⟨(blockIndex 93), (blockIndex 216), mark93, mark216, template495, [
       (EN.Certificate.SharedKeys.v29992, maskMove640), (EN.Certificate.SharedKeys.v30083,
       maskMove1321)]⟩,
     ⟨(blockIndex 93), (blockIndex 217), mark93, mark217, template495, [
       (EN.Certificate.SharedKeys.v29993, maskMove640), (EN.Certificate.SharedKeys.v30102,
       maskMove1321)]⟩,
     ⟨(blockIndex 93), (blockIndex 218), mark93, mark218, template495, [
       (EN.Certificate.SharedKeys.v29995, maskMove640), (EN.Certificate.SharedKeys.v30110,
       maskMove1321)]⟩,
     ⟨(blockIndex 93), (blockIndex 219), mark93, mark219, template496, [
       (EN.Certificate.SharedKeys.v30033, maskMove643), (EN.Certificate.SharedKeys.v30209,
       maskMove1324)]⟩,
     ⟨(blockIndex 93), (blockIndex 220), mark93, mark220, template496, [
       (EN.Certificate.SharedKeys.v30032, maskMove643), (EN.Certificate.SharedKeys.v30210,
       maskMove1324)]⟩,
     ⟨(blockIndex 93), (blockIndex 221), mark93, mark221, template496, [
       (EN.Certificate.SharedKeys.v30034, maskMove643), (EN.Certificate.SharedKeys.v30211,
       maskMove1324)]⟩,
     ⟨(blockIndex 93), (blockIndex 222), mark93, mark222, template496, [
       (EN.Certificate.SharedKeys.v30025, maskMove643), (EN.Certificate.SharedKeys.v30151,
       maskMove1324)]⟩,
     ⟨(blockIndex 93), (blockIndex 223), mark93, mark223, template496, [
       (EN.Certificate.SharedKeys.v30040, maskMove643), (EN.Certificate.SharedKeys.v30214,
       maskMove1324)]⟩,
     ⟨(blockIndex 93), (blockIndex 224), mark93, mark224, template496, [
       (EN.Certificate.SharedKeys.v30037, maskMove643), (EN.Certificate.SharedKeys.v30184,
       maskMove1324)]⟩] (by checked_rfl)

end Representatives11488

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives1152


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 140), mark7, mark140, template105, [
      (EN.Certificate.SharedKeys.v16335, maskMove350), (EN.Certificate.SharedKeys.v17113,
      maskMove997)]⟩,
     ⟨(blockIndex 7), (blockIndex 141), mark7, mark141, template105, [
       (EN.Certificate.SharedKeys.v16339, maskMove351), (EN.Certificate.SharedKeys.v17124,
       maskMove997)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), mark7, mark142, template105, [
       (EN.Certificate.SharedKeys.v16335, maskMove351), (EN.Certificate.SharedKeys.v17119,
       maskMove997)]⟩,
     ⟨(blockIndex 7), (blockIndex 143), mark7, mark143, template105, [
       (EN.Certificate.SharedKeys.v16342, maskMove351), (EN.Certificate.SharedKeys.v17127,
       maskMove997)]⟩,
     ⟨(blockIndex 7), (blockIndex 144), mark7, mark144, template105, [
       (EN.Certificate.SharedKeys.v16341, maskMove351), (EN.Certificate.SharedKeys.v17125,
       maskMove997)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), mark7, mark145, template105, [
       (EN.Certificate.SharedKeys.v16342, maskMove350), (EN.Certificate.SharedKeys.v17126,
       maskMove997)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), mark7, mark146, template106, [
       (EN.Certificate.SharedKeys.v16356, maskMove352), (EN.Certificate.SharedKeys.v17144,
       maskMove998)]⟩,
     ⟨(blockIndex 7), (blockIndex 147), mark7, mark147, template106, [
       (EN.Certificate.SharedKeys.v16365, maskMove352), (EN.Certificate.SharedKeys.v17155,
       maskMove998)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), mark7, mark148, template106, [
       (EN.Certificate.SharedKeys.v16361, maskMove352), (EN.Certificate.SharedKeys.v17150,
       maskMove998)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), mark7, mark149, template106, [
       (EN.Certificate.SharedKeys.v16350, maskMove352), (EN.Certificate.SharedKeys.v17138,
       maskMove998)]⟩,
     ⟨(blockIndex 7), (blockIndex 150), mark7, mark150, template106, [
       (EN.Certificate.SharedKeys.v16369, maskMove352), (EN.Certificate.SharedKeys.v17158,
       maskMove998)]⟩,
     ⟨(blockIndex 7), (blockIndex 151), mark7, mark151, template106, [
       (EN.Certificate.SharedKeys.v16367, maskMove352), (EN.Certificate.SharedKeys.v17156,
       maskMove998)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), mark7, mark152, template106, [
       (EN.Certificate.SharedKeys.v16368, maskMove352), (EN.Certificate.SharedKeys.v17157,
       maskMove998)]⟩,
     ⟨(blockIndex 7), (blockIndex 153), mark7, mark153, template107, [
       (EN.Certificate.SharedKeys.v16552, maskMove359), (EN.Certificate.SharedKeys.v17323,
       maskMove1003)]⟩,
     ⟨(blockIndex 7), (blockIndex 154), mark7, mark154, template107, [
       (EN.Certificate.SharedKeys.v16563, maskMove359), (EN.Certificate.SharedKeys.v17336,
       maskMove1003)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), mark7, mark155, template107, [
       (EN.Certificate.SharedKeys.v16558, maskMove359), (EN.Certificate.SharedKeys.v17330,
       maskMove1003)]⟩,
     ⟨(blockIndex 7), (blockIndex 156), mark7, mark156, template107, [
       (EN.Certificate.SharedKeys.v16568, maskMove359), (EN.Certificate.SharedKeys.v17340,
       maskMove1003)]⟩,
     ⟨(blockIndex 7), (blockIndex 157), mark7, mark157, template107, [
       (EN.Certificate.SharedKeys.v16565, maskMove359), (EN.Certificate.SharedKeys.v17337,
       maskMove1003)]⟩,
     ⟨(blockIndex 7), (blockIndex 158), mark7, mark158, template107, [
       (EN.Certificate.SharedKeys.v16566, maskMove359), (EN.Certificate.SharedKeys.v17338,
       maskMove1003)]⟩,
     ⟨(blockIndex 7), (blockIndex 159), mark7, mark159, template107, [
       (EN.Certificate.SharedKeys.v16567, maskMove359), (EN.Certificate.SharedKeys.v17339,
       maskMove1003)]⟩,
     ⟨(blockIndex 7), (blockIndex 160), mark7, mark160, template108, [
       (EN.Certificate.SharedKeys.v16589, maskMove360), (EN.Certificate.SharedKeys.v17362,
       maskMove1004)]⟩,
     ⟨(blockIndex 7), (blockIndex 161), mark7, mark161, template108, [
       (EN.Certificate.SharedKeys.v16600, maskMove360), (EN.Certificate.SharedKeys.v17375,
       maskMove1004)]⟩,
     ⟨(blockIndex 7), (blockIndex 162), mark7, mark162, template108, [
       (EN.Certificate.SharedKeys.v16595, maskMove360), (EN.Certificate.SharedKeys.v17369,
       maskMove1004)]⟩,
     ⟨(blockIndex 7), (blockIndex 163), mark7, mark163, template108, [
       (EN.Certificate.SharedKeys.v16582, maskMove360), (EN.Certificate.SharedKeys.v17355,
       maskMove1004)]⟩,
     ⟨(blockIndex 7), (blockIndex 164), mark7, mark164, template108, [
       (EN.Certificate.SharedKeys.v16605, maskMove360), (EN.Certificate.SharedKeys.v17379,
       maskMove1004)]⟩,
     ⟨(blockIndex 7), (blockIndex 165), mark7, mark165, template108, [
       (EN.Certificate.SharedKeys.v16602, maskMove360), (EN.Certificate.SharedKeys.v17376,
       maskMove1004)]⟩,
     ⟨(blockIndex 7), (blockIndex 166), mark7, mark166, template108, [
       (EN.Certificate.SharedKeys.v16603, maskMove360), (EN.Certificate.SharedKeys.v17377,
       maskMove1004)]⟩,
     ⟨(blockIndex 7), (blockIndex 167), mark7, mark167, template108, [
       (EN.Certificate.SharedKeys.v16604, maskMove360), (EN.Certificate.SharedKeys.v17378,
       maskMove1004)]⟩,
     ⟨(blockIndex 7), (blockIndex 168), mark7, mark168, template83, [
       (EN.Certificate.SharedKeys.v16774, maskMove453), (EN.Certificate.SharedKeys.v17453,
       maskMove1089)]⟩,
     ⟨(blockIndex 7), (blockIndex 169), mark7, mark169, template83, [
       (EN.Certificate.SharedKeys.v16778, maskMove453), (EN.Certificate.SharedKeys.v17456,
       maskMove1089)]⟩,
     ⟨(blockIndex 7), (blockIndex 170), mark7, mark170, template83, [
       (EN.Certificate.SharedKeys.v16779, maskMove453), (EN.Certificate.SharedKeys.v17457,
       maskMove1089)]⟩,
     ⟨(blockIndex 7), (blockIndex 171), mark7, mark171, template83, [
       (EN.Certificate.SharedKeys.v16783, maskMove453), (EN.Certificate.SharedKeys.v17460,
       maskMove1089)]⟩] (by checked_rfl)

end Representatives1152

namespace Representatives1184


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 172), mark7, mark172, template83, [
      (EN.Certificate.SharedKeys.v16781, maskMove453), (EN.Certificate.SharedKeys.v17458,
      maskMove1089)]⟩,
     ⟨(blockIndex 7), (blockIndex 173), mark7, mark173, template83, [
       (EN.Certificate.SharedKeys.v16782, maskMove453), (EN.Certificate.SharedKeys.v17459,
       maskMove1089)]⟩,
     ⟨(blockIndex 7), (blockIndex 174), mark7, mark174, template84, [
       (EN.Certificate.SharedKeys.v16798, maskMove454), (EN.Certificate.SharedKeys.v17471,
       maskMove1092)]⟩,
     ⟨(blockIndex 7), (blockIndex 175), mark7, mark175, template84, [
       (EN.Certificate.SharedKeys.v16802, maskMove454), (EN.Certificate.SharedKeys.v17474,
       maskMove1092)]⟩,
     ⟨(blockIndex 7), (blockIndex 176), mark7, mark176, template84, [
       (EN.Certificate.SharedKeys.v16803, maskMove454), (EN.Certificate.SharedKeys.v17475,
       maskMove1092)]⟩,
     ⟨(blockIndex 7), (blockIndex 177), mark7, mark177, template84, [
       (EN.Certificate.SharedKeys.v16793, maskMove454), (EN.Certificate.SharedKeys.v17467,
       maskMove1092)]⟩,
     ⟨(blockIndex 7), (blockIndex 178), mark7, mark178, template84, [
       (EN.Certificate.SharedKeys.v16807, maskMove454), (EN.Certificate.SharedKeys.v17478,
       maskMove1092)]⟩,
     ⟨(blockIndex 7), (blockIndex 179), mark7, mark179, template84, [
       (EN.Certificate.SharedKeys.v16805, maskMove454), (EN.Certificate.SharedKeys.v17476,
       maskMove1092)]⟩,
     ⟨(blockIndex 7), (blockIndex 180), mark7, mark180, template84, [
       (EN.Certificate.SharedKeys.v16806, maskMove454), (EN.Certificate.SharedKeys.v17477,
       maskMove1092)]⟩,
     ⟨(blockIndex 7), (blockIndex 181), mark7, mark181, template85, [
       (EN.Certificate.SharedKeys.v17057, maskMove461), (EN.Certificate.SharedKeys.v17517,
       maskMove1101)]⟩,
     ⟨(blockIndex 7), (blockIndex 182), mark7, mark182, template85, [
       (EN.Certificate.SharedKeys.v17062, maskMove461), (EN.Certificate.SharedKeys.v17521,
       maskMove1101)]⟩,
     ⟨(blockIndex 7), (blockIndex 183), mark7, mark183, template85, [
       (EN.Certificate.SharedKeys.v17063, maskMove461), (EN.Certificate.SharedKeys.v17522,
       maskMove1101)]⟩,
     ⟨(blockIndex 7), (blockIndex 184), mark7, mark184, template85, [
       (EN.Certificate.SharedKeys.v17068, maskMove461), (EN.Certificate.SharedKeys.v17525,
       maskMove1101)]⟩,
     ⟨(blockIndex 7), (blockIndex 185), mark7, mark185, template85, [
       (EN.Certificate.SharedKeys.v17065, maskMove461), (EN.Certificate.SharedKeys.v17519,
       maskMove1104)]⟩,
     ⟨(blockIndex 7), (blockIndex 186), mark7, mark186, template85, [
       (EN.Certificate.SharedKeys.v17066, maskMove461), (EN.Certificate.SharedKeys.v17523,
       maskMove1101)]⟩,
     ⟨(blockIndex 7), (blockIndex 187), mark7, mark187, template85, [
       (EN.Certificate.SharedKeys.v17067, maskMove461), (EN.Certificate.SharedKeys.v17524,
       maskMove1101)]⟩,
     ⟨(blockIndex 7), (blockIndex 188), mark7, mark188, template86, [
       (EN.Certificate.SharedKeys.v17088, maskMove462), (EN.Certificate.SharedKeys.v17532,
       maskMove1106)]⟩,
     ⟨(blockIndex 7), (blockIndex 189), mark7, mark189, template86, [
       (EN.Certificate.SharedKeys.v17093, maskMove462), (EN.Certificate.SharedKeys.v17536,
       maskMove1106)]⟩,
     ⟨(blockIndex 7), (blockIndex 190), mark7, mark190, template86, [
       (EN.Certificate.SharedKeys.v17094, maskMove462), (EN.Certificate.SharedKeys.v17537,
       maskMove1106)]⟩,
     ⟨(blockIndex 7), (blockIndex 191), mark7, mark191, template86, [
       (EN.Certificate.SharedKeys.v17082, maskMove462), (EN.Certificate.SharedKeys.v17529,
       maskMove1106)]⟩,
     ⟨(blockIndex 7), (blockIndex 192), mark7, mark192, template86, [
       (EN.Certificate.SharedKeys.v17099, maskMove462), (EN.Certificate.SharedKeys.v17540,
       maskMove1106)]⟩,
     ⟨(blockIndex 7), (blockIndex 193), mark7, mark193, template86, [
       (EN.Certificate.SharedKeys.v17096, maskMove462), (EN.Certificate.SharedKeys.v17534,
       maskMove1109)]⟩,
     ⟨(blockIndex 7), (blockIndex 194), mark7, mark194, template86, [
       (EN.Certificate.SharedKeys.v17097, maskMove462), (EN.Certificate.SharedKeys.v17538,
       maskMove1106)]⟩,
     ⟨(blockIndex 7), (blockIndex 195), mark7, mark195, template86, [
       (EN.Certificate.SharedKeys.v17098, maskMove462), (EN.Certificate.SharedKeys.v17539,
       maskMove1106)]⟩,
     ⟨(blockIndex 7), (blockIndex 196), mark7, mark196, template87, [
       (EN.Certificate.SharedKeys.v17112, maskMove505), (EN.Certificate.SharedKeys.v17543,
       maskMove1155)]⟩,
     ⟨(blockIndex 7), (blockIndex 197), mark7, mark197, template87, [
       (EN.Certificate.SharedKeys.v17117, maskMove505), (EN.Certificate.SharedKeys.v17547,
       maskMove1155)]⟩,
     ⟨(blockIndex 7), (blockIndex 198), mark7, mark198, template87, [
       (EN.Certificate.SharedKeys.v17118, maskMove505), (EN.Certificate.SharedKeys.v17548,
       maskMove1155)]⟩,
     ⟨(blockIndex 7), (blockIndex 199), mark7, mark199, template87, [
       (EN.Certificate.SharedKeys.v17123, maskMove505), (EN.Certificate.SharedKeys.v17551,
       maskMove1155)]⟩,
     ⟨(blockIndex 7), (blockIndex 200), mark7, mark200, template87, [
       (EN.Certificate.SharedKeys.v17120, maskMove505), (EN.Certificate.SharedKeys.v17545,
       maskMove1158)]⟩,
     ⟨(blockIndex 7), (blockIndex 201), mark7, mark201, template87, [
       (EN.Certificate.SharedKeys.v17121, maskMove505), (EN.Certificate.SharedKeys.v17549,
       maskMove1155)]⟩,
     ⟨(blockIndex 7), (blockIndex 202), mark7, mark202, template87, [
       (EN.Certificate.SharedKeys.v17122, maskMove505), (EN.Certificate.SharedKeys.v17550,
       maskMove1155)]⟩,
     ⟨(blockIndex 7), (blockIndex 203), mark7, mark203, template88, [
       (EN.Certificate.SharedKeys.v17143, maskMove506), (EN.Certificate.SharedKeys.v17558,
       maskMove1160)]⟩] (by checked_rfl)

end Representatives1184

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11520


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 93), (blockIndex 225), mark93, mark225, template496, [
      (EN.Certificate.SharedKeys.v30035, maskMove643), (EN.Certificate.SharedKeys.v30174,
      maskMove1324)]⟩,
     ⟨(blockIndex 93), (blockIndex 226), mark93, mark226, template496, [
       (EN.Certificate.SharedKeys.v30036, maskMove643), (EN.Certificate.SharedKeys.v30193,
       maskMove1324)]⟩,
     ⟨(blockIndex 93), (blockIndex 227), mark93, mark227, template496, [
       (EN.Certificate.SharedKeys.v30038, maskMove643), (EN.Certificate.SharedKeys.v30201,
       maskMove1324)]⟩,
     ⟨(blockIndex 94), (blockIndex 94), mark94, mark94, template483, [
       (EN.Certificate.SharedKeys.v19289, maskMove300), (EN.Certificate.SharedKeys.v23111,
       maskMove953)]⟩,
     ⟨(blockIndex 94), (blockIndex 95), mark94, mark95, template483, [
       (EN.Certificate.SharedKeys.v19286, maskMove301), (EN.Certificate.SharedKeys.v23107,
       maskMove954)]⟩,
     ⟨(blockIndex 94), (blockIndex 96), mark94, mark96, template483, [
       (EN.Certificate.SharedKeys.v19290, maskMove301), (EN.Certificate.SharedKeys.v23113,
       maskMove954)]⟩,
     ⟨(blockIndex 94), (blockIndex 97), mark94, mark97, template484, [
       (EN.Certificate.SharedKeys.v26296, maskMove303), (EN.Certificate.SharedKeys.v27072,
       maskMove957)]⟩,
     ⟨(blockIndex 94), (blockIndex 98), mark94, mark98, template484, [
       (EN.Certificate.SharedKeys.v26288, maskMove303), (EN.Certificate.SharedKeys.v27081,
       maskMove957)]⟩,
     ⟨(blockIndex 94), (blockIndex 99), mark94, mark99, template484, [
       (EN.Certificate.SharedKeys.v26301, maskMove303), (EN.Certificate.SharedKeys.v27089,
       maskMove957)]⟩,
     ⟨(blockIndex 94), (blockIndex 100), mark94, mark100, template484, [
       (EN.Certificate.SharedKeys.v26312, maskMove303), (EN.Certificate.SharedKeys.v27117,
       maskMove957)]⟩,
     ⟨(blockIndex 94), (blockIndex 101), mark94, mark101, template484, [
       (EN.Certificate.SharedKeys.v26313, maskMove303), (EN.Certificate.SharedKeys.v27107,
       maskMove957)]⟩,
     ⟨(blockIndex 94), (blockIndex 102), mark94, mark102, template484, [
       (EN.Certificate.SharedKeys.v26305, maskMove303), (EN.Certificate.SharedKeys.v27102,
       maskMove957)]⟩,
     ⟨(blockIndex 94), (blockIndex 103), mark94, mark103, template484, [
       (EN.Certificate.SharedKeys.v26310, maskMove304), (EN.Certificate.SharedKeys.v27111,
       maskMove957)]⟩,
     ⟨(blockIndex 94), (blockIndex 104), mark94, mark104, template485, [
       (EN.Certificate.SharedKeys.v26352, maskMove306), (EN.Certificate.SharedKeys.v27150,
       maskMove960)]⟩,
     ⟨(blockIndex 94), (blockIndex 105), mark94, mark105, template485, [
       (EN.Certificate.SharedKeys.v26344, maskMove306), (EN.Certificate.SharedKeys.v27159,
       maskMove960)]⟩,
     ⟨(blockIndex 94), (blockIndex 106), mark94, mark106, template485, [
       (EN.Certificate.SharedKeys.v26359, maskMove306), (EN.Certificate.SharedKeys.v27167,
       maskMove960)]⟩,
     ⟨(blockIndex 94), (blockIndex 107), mark94, mark107, template485, [
       (EN.Certificate.SharedKeys.v26325, maskMove306), (EN.Certificate.SharedKeys.v27129,
       maskMove960)]⟩,
     ⟨(blockIndex 94), (blockIndex 108), mark94, mark108, template485, [
       (EN.Certificate.SharedKeys.v26379, maskMove306), (EN.Certificate.SharedKeys.v27195,
       maskMove960)]⟩,
     ⟨(blockIndex 94), (blockIndex 109), mark94, mark109, template485, [
       (EN.Certificate.SharedKeys.v26374, maskMove306), (EN.Certificate.SharedKeys.v27185,
       maskMove960)]⟩,
     ⟨(blockIndex 94), (blockIndex 110), mark94, mark110, template485, [
       (EN.Certificate.SharedKeys.v26365, maskMove306), (EN.Certificate.SharedKeys.v27180,
       maskMove960)]⟩,
     ⟨(blockIndex 94), (blockIndex 111), mark94, mark111, template485, [
       (EN.Certificate.SharedKeys.v26370, maskMove306), (EN.Certificate.SharedKeys.v27189,
       maskMove960)]⟩,
     ⟨(blockIndex 94), (blockIndex 150), mark94, mark150, template486, [
       (EN.Certificate.SharedKeys.v25013, maskMove443), (EN.Certificate.SharedKeys.v27373,
       maskMove1079)]⟩,
     ⟨(blockIndex 94), (blockIndex 151), mark94, mark151, template486, [
       (EN.Certificate.SharedKeys.v25010, maskMove442), (EN.Certificate.SharedKeys.v27369,
       maskMove1078)]⟩,
     ⟨(blockIndex 94), (blockIndex 152), mark94, mark152, template486, [
       (EN.Certificate.SharedKeys.v25014, maskMove442), (EN.Certificate.SharedKeys.v27372,
       maskMove1078)]⟩,
     ⟨(blockIndex 94), (blockIndex 153), mark94, mark153, template487, [
       (EN.Certificate.SharedKeys.v28551, maskMove445), (EN.Certificate.SharedKeys.v29223,
       maskMove1081)]⟩,
     ⟨(blockIndex 94), (blockIndex 154), mark94, mark154, template487, [
       (EN.Certificate.SharedKeys.v28559, maskMove445), (EN.Certificate.SharedKeys.v29232,
       maskMove1081)]⟩,
     ⟨(blockIndex 94), (blockIndex 155), mark94, mark155, template487, [
       (EN.Certificate.SharedKeys.v28566, maskMove445), (EN.Certificate.SharedKeys.v29240,
       maskMove1081)]⟩,
     ⟨(blockIndex 94), (blockIndex 156), mark94, mark156, template487, [
       (EN.Certificate.SharedKeys.v28587, maskMove445), (EN.Certificate.SharedKeys.v29268,
       maskMove1081)]⟩,
     ⟨(blockIndex 94), (blockIndex 157), mark94, mark157, template487, [
       (EN.Certificate.SharedKeys.v28577, maskMove445), (EN.Certificate.SharedKeys.v29258,
       maskMove1081)]⟩,
     ⟨(blockIndex 94), (blockIndex 158), mark94, mark158, template487, [
       (EN.Certificate.SharedKeys.v28572, maskMove445), (EN.Certificate.SharedKeys.v29253,
       maskMove1081)]⟩,
     ⟨(blockIndex 94), (blockIndex 159), mark94, mark159, template487, [
       (EN.Certificate.SharedKeys.v28581, maskMove445), (EN.Certificate.SharedKeys.v29262,
       maskMove1081)]⟩,
     ⟨(blockIndex 94), (blockIndex 160), mark94, mark160, template488, [
       (EN.Certificate.SharedKeys.v28617, maskMove447), (EN.Certificate.SharedKeys.v29301,
       maskMove1083)]⟩] (by checked_rfl)

end Representatives11520

namespace Representatives11552


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 161), mark94, mark161, template488, [
      (EN.Certificate.SharedKeys.v28625, maskMove447), (EN.Certificate.SharedKeys.v29310,
      maskMove1083)]⟩,
     ⟨(blockIndex 94), (blockIndex 162), mark94, mark162, template488, [
       (EN.Certificate.SharedKeys.v28632, maskMove447), (EN.Certificate.SharedKeys.v29318,
       maskMove1083)]⟩,
     ⟨(blockIndex 94), (blockIndex 163), mark94, mark163, template488, [
       (EN.Certificate.SharedKeys.v28598, maskMove447), (EN.Certificate.SharedKeys.v29280,
       maskMove1083)]⟩,
     ⟨(blockIndex 94), (blockIndex 164), mark94, mark164, template488, [
       (EN.Certificate.SharedKeys.v28653, maskMove447), (EN.Certificate.SharedKeys.v29346,
       maskMove1083)]⟩,
     ⟨(blockIndex 94), (blockIndex 165), mark94, mark165, template488, [
       (EN.Certificate.SharedKeys.v28643, maskMove447), (EN.Certificate.SharedKeys.v29336,
       maskMove1083)]⟩,
     ⟨(blockIndex 94), (blockIndex 166), mark94, mark166, template488, [
       (EN.Certificate.SharedKeys.v28638, maskMove447), (EN.Certificate.SharedKeys.v29331,
       maskMove1083)]⟩,
     ⟨(blockIndex 94), (blockIndex 167), mark94, mark167, template488, [
       (EN.Certificate.SharedKeys.v28647, maskMove447), (EN.Certificate.SharedKeys.v29340,
       maskMove1083)]⟩,
     ⟨(blockIndex 94), (blockIndex 168), mark94, mark168, template489, [
       (EN.Certificate.SharedKeys.v27624, maskMove580), (EN.Certificate.SharedKeys.v28679,
       maskMove1264)]⟩,
     ⟨(blockIndex 94), (blockIndex 169), mark94, mark169, template489, [
       (EN.Certificate.SharedKeys.v27615, maskMove581), (EN.Certificate.SharedKeys.v28671,
       maskMove1264)]⟩,
     ⟨(blockIndex 94), (blockIndex 170), mark94, mark170, template489, [
       (EN.Certificate.SharedKeys.v27622, maskMove581), (EN.Certificate.SharedKeys.v28686,
       maskMove1264)]⟩,
     ⟨(blockIndex 94), (blockIndex 171), mark94, mark171, template489, [
       (EN.Certificate.SharedKeys.v27631, maskMove581), (EN.Certificate.SharedKeys.v28706,
       maskMove1264)]⟩,
     ⟨(blockIndex 94), (blockIndex 172), mark94, mark172, template489, [
       (EN.Certificate.SharedKeys.v27629, maskMove580), (EN.Certificate.SharedKeys.v28697,
       maskMove1264)]⟩,
     ⟨(blockIndex 94), (blockIndex 173), mark94, mark173, template489, [
       (EN.Certificate.SharedKeys.v27632, maskMove581), (EN.Certificate.SharedKeys.v28701,
       maskMove1264)]⟩,
     ⟨(blockIndex 94), (blockIndex 174), mark94, mark174, template490, [
       (EN.Certificate.SharedKeys.v27667, maskMove583), (EN.Certificate.SharedKeys.v28745,
       maskMove1266)]⟩,
     ⟨(blockIndex 94), (blockIndex 175), mark94, mark175, template490, [
       (EN.Certificate.SharedKeys.v27660, maskMove583), (EN.Certificate.SharedKeys.v28737,
       maskMove1266)]⟩,
     ⟨(blockIndex 94), (blockIndex 176), mark94, mark176, template490, [
       (EN.Certificate.SharedKeys.v27673, maskMove583), (EN.Certificate.SharedKeys.v28752,
       maskMove1266)]⟩,
     ⟨(blockIndex 94), (blockIndex 177), mark94, mark177, template490, [
       (EN.Certificate.SharedKeys.v27643, maskMove583), (EN.Certificate.SharedKeys.v28718,
       maskMove1266)]⟩,
     ⟨(blockIndex 94), (blockIndex 178), mark94, mark178, template490, [
       (EN.Certificate.SharedKeys.v27687, maskMove583), (EN.Certificate.SharedKeys.v28772,
       maskMove1266)]⟩,
     ⟨(blockIndex 94), (blockIndex 179), mark94, mark179, template490, [
       (EN.Certificate.SharedKeys.v27678, maskMove583), (EN.Certificate.SharedKeys.v28763,
       maskMove1266)]⟩,
     ⟨(blockIndex 94), (blockIndex 180), mark94, mark180, template490, [
       (EN.Certificate.SharedKeys.v27682, maskMove583), (EN.Certificate.SharedKeys.v28767,
       maskMove1266)]⟩,
     ⟨(blockIndex 94), (blockIndex 181), mark94, mark181, template491, [
       (EN.Certificate.SharedKeys.v29717, maskMove593), (EN.Certificate.SharedKeys.v29923,
       maskMove1272)]⟩,
     ⟨(blockIndex 94), (blockIndex 182), mark94, mark182, template491, [
       (EN.Certificate.SharedKeys.v29725, maskMove593), (EN.Certificate.SharedKeys.v29930,
       maskMove1272)]⟩,
     ⟨(blockIndex 94), (blockIndex 183), mark94, mark183, template491, [
       (EN.Certificate.SharedKeys.v29732, maskMove593), (EN.Certificate.SharedKeys.v29935,
       maskMove1272)]⟩,
     ⟨(blockIndex 94), (blockIndex 184), mark94, mark184, template491, [
       (EN.Certificate.SharedKeys.v29753, maskMove593), (EN.Certificate.SharedKeys.v29941,
       maskMove1272)]⟩,
     ⟨(blockIndex 94), (blockIndex 185), mark94, mark185, template491, [
       (EN.Certificate.SharedKeys.v29738, maskMove593), (EN.Certificate.SharedKeys.v29923,
       maskMove1273)]⟩,
     ⟨(blockIndex 94), (blockIndex 186), mark94, mark186, template491, [
       (EN.Certificate.SharedKeys.v29743, maskMove593), (EN.Certificate.SharedKeys.v29930,
       maskMove1273)]⟩,
     ⟨(blockIndex 94), (blockIndex 187), mark94, mark187, template491, [
       (EN.Certificate.SharedKeys.v29747, maskMove593), (EN.Certificate.SharedKeys.v29935,
       maskMove1273)]⟩,
     ⟨(blockIndex 94), (blockIndex 188), mark94, mark188, template492, [
       (EN.Certificate.SharedKeys.v29783, maskMove598), (EN.Certificate.SharedKeys.v29969,
       maskMove1275)]⟩,
     ⟨(blockIndex 94), (blockIndex 189), mark94, mark189, template492, [
       (EN.Certificate.SharedKeys.v29791, maskMove598), (EN.Certificate.SharedKeys.v29976,
       maskMove1275)]⟩,
     ⟨(blockIndex 94), (blockIndex 190), mark94, mark190, template492, [
       (EN.Certificate.SharedKeys.v29798, maskMove598), (EN.Certificate.SharedKeys.v29981,
       maskMove1275)]⟩,
     ⟨(blockIndex 94), (blockIndex 191), mark94, mark191, template492, [
       (EN.Certificate.SharedKeys.v29764, maskMove598), (EN.Certificate.SharedKeys.v29949,
       maskMove1275)]⟩,
     ⟨(blockIndex 94), (blockIndex 192), mark94, mark192, template492, [
       (EN.Certificate.SharedKeys.v29819, maskMove598), (EN.Certificate.SharedKeys.v29987,
       maskMove1275)]⟩] (by checked_rfl)

end Representatives11552

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11584


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 193), mark94, mark193, template492, [
      (EN.Certificate.SharedKeys.v29804, maskMove598), (EN.Certificate.SharedKeys.v29969,
      maskMove1276)]⟩,
     ⟨(blockIndex 94), (blockIndex 194), mark94, mark194, template492, [
       (EN.Certificate.SharedKeys.v29809, maskMove598), (EN.Certificate.SharedKeys.v29976,
       maskMove1276)]⟩,
     ⟨(blockIndex 94), (blockIndex 195), mark94, mark195, template492, [
       (EN.Certificate.SharedKeys.v29813, maskMove598), (EN.Certificate.SharedKeys.v29981,
       maskMove1276)]⟩,
     ⟨(blockIndex 94), (blockIndex 196), mark94, mark196, template493, [
       (EN.Certificate.SharedKeys.v27950, maskMove629), (EN.Certificate.SharedKeys.v29375,
       maskMove1310)]⟩,
     ⟨(blockIndex 94), (blockIndex 197), mark94, mark197, template493, [
       (EN.Certificate.SharedKeys.v27940, maskMove630), (EN.Certificate.SharedKeys.v29366,
       maskMove1310)]⟩,
     ⟨(blockIndex 94), (blockIndex 198), mark94, mark198, template493, [
       (EN.Certificate.SharedKeys.v27948, maskMove630), (EN.Certificate.SharedKeys.v29383,
       maskMove1310)]⟩,
     ⟨(blockIndex 94), (blockIndex 199), mark94, mark199, template493, [
       (EN.Certificate.SharedKeys.v27961, maskMove630), (EN.Certificate.SharedKeys.v29410,
       maskMove1310)]⟩,
     ⟨(blockIndex 94), (blockIndex 200), mark94, mark200, template493, [
       (EN.Certificate.SharedKeys.v27954, maskMove630), (EN.Certificate.SharedKeys.v29390,
       maskMove1310)]⟩,
     ⟨(blockIndex 94), (blockIndex 201), mark94, mark201, template493, [
       (EN.Certificate.SharedKeys.v27959, maskMove629), (EN.Certificate.SharedKeys.v29401,
       maskMove1310)]⟩,
     ⟨(blockIndex 94), (blockIndex 202), mark94, mark202, template493, [
       (EN.Certificate.SharedKeys.v27962, maskMove630), (EN.Certificate.SharedKeys.v29405,
       maskMove1310)]⟩,
     ⟨(blockIndex 94), (blockIndex 203), mark94, mark203, template494, [
       (EN.Certificate.SharedKeys.v28001, maskMove632), (EN.Certificate.SharedKeys.v29453,
       maskMove1312)]⟩,
     ⟨(blockIndex 94), (blockIndex 204), mark94, mark204, template494, [
       (EN.Certificate.SharedKeys.v27993, maskMove632), (EN.Certificate.SharedKeys.v29444,
       maskMove1312)]⟩,
     ⟨(blockIndex 94), (blockIndex 205), mark94, mark205, template494, [
       (EN.Certificate.SharedKeys.v28008, maskMove632), (EN.Certificate.SharedKeys.v29461,
       maskMove1312)]⟩,
     ⟨(blockIndex 94), (blockIndex 206), mark94, mark206, template494, [
       (EN.Certificate.SharedKeys.v27974, maskMove632), (EN.Certificate.SharedKeys.v29423,
       maskMove1312)]⟩,
     ⟨(blockIndex 94), (blockIndex 207), mark94, mark207, template494, [
       (EN.Certificate.SharedKeys.v28028, maskMove632), (EN.Certificate.SharedKeys.v29488,
       maskMove1312)]⟩,
     ⟨(blockIndex 94), (blockIndex 208), mark94, mark208, template494, [
       (EN.Certificate.SharedKeys.v28014, maskMove632), (EN.Certificate.SharedKeys.v29468,
       maskMove1312)]⟩,
     ⟨(blockIndex 94), (blockIndex 209), mark94, mark209, template494, [
       (EN.Certificate.SharedKeys.v28019, maskMove632), (EN.Certificate.SharedKeys.v29479,
       maskMove1312)]⟩,
     ⟨(blockIndex 94), (blockIndex 210), mark94, mark210, template494, [
       (EN.Certificate.SharedKeys.v28023, maskMove632), (EN.Certificate.SharedKeys.v29483,
       maskMove1312)]⟩,
     ⟨(blockIndex 94), (blockIndex 211), mark94, mark211, template495, [
       (EN.Certificate.SharedKeys.v30013, maskMove640), (EN.Certificate.SharedKeys.v30129,
       maskMove1321)]⟩,
     ⟨(blockIndex 94), (blockIndex 212), mark94, mark212, template495, [
       (EN.Certificate.SharedKeys.v30006, maskMove640), (EN.Certificate.SharedKeys.v30134,
       maskMove1321)]⟩,
     ⟨(blockIndex 94), (blockIndex 213), mark94, mark213, template495, [
       (EN.Certificate.SharedKeys.v30018, maskMove640), (EN.Certificate.SharedKeys.v30138,
       maskMove1321)]⟩,
     ⟨(blockIndex 94), (blockIndex 214), mark94, mark214, template495, [
       (EN.Certificate.SharedKeys.v30022, maskMove640), (EN.Certificate.SharedKeys.v30144,
       maskMove1321)]⟩,
     ⟨(blockIndex 94), (blockIndex 215), mark94, mark215, template495, [
       (EN.Certificate.SharedKeys.v30007, maskMove641), (EN.Certificate.SharedKeys.v30099,
       maskMove1321)]⟩,
     ⟨(blockIndex 94), (blockIndex 216), mark94, mark216, template495, [
       (EN.Certificate.SharedKeys.v29998, maskMove641), (EN.Certificate.SharedKeys.v30089,
       maskMove1321)]⟩,
     ⟨(blockIndex 94), (blockIndex 217), mark94, mark217, template495, [
       (EN.Certificate.SharedKeys.v30014, maskMove641), (EN.Certificate.SharedKeys.v30108,
       maskMove1321)]⟩,
     ⟨(blockIndex 94), (blockIndex 218), mark94, mark218, template495, [
       (EN.Certificate.SharedKeys.v30019, maskMove641), (EN.Certificate.SharedKeys.v30116,
       maskMove1321)]⟩,
     ⟨(blockIndex 94), (blockIndex 219), mark94, mark219, template496, [
       (EN.Certificate.SharedKeys.v30056, maskMove643), (EN.Certificate.SharedKeys.v30220,
       maskMove1324)]⟩,
     ⟨(blockIndex 94), (blockIndex 220), mark94, mark220, template496, [
       (EN.Certificate.SharedKeys.v30049, maskMove643), (EN.Certificate.SharedKeys.v30225,
       maskMove1324)]⟩,
     ⟨(blockIndex 94), (blockIndex 221), mark94, mark221, template496, [
       (EN.Certificate.SharedKeys.v30061, maskMove643), (EN.Certificate.SharedKeys.v30229,
       maskMove1324)]⟩,
     ⟨(blockIndex 94), (blockIndex 222), mark94, mark222, template496, [
       (EN.Certificate.SharedKeys.v30030, maskMove643), (EN.Certificate.SharedKeys.v30157,
       maskMove1324)]⟩,
     ⟨(blockIndex 94), (blockIndex 223), mark94, mark223, template496, [
       (EN.Certificate.SharedKeys.v30065, maskMove643), (EN.Certificate.SharedKeys.v30235,
       maskMove1324)]⟩,
     ⟨(blockIndex 94), (blockIndex 224), mark94, mark224, template496, [
       (EN.Certificate.SharedKeys.v30050, maskMove644), (EN.Certificate.SharedKeys.v30190,
       maskMove1324)]⟩] (by checked_rfl)

end Representatives11584

namespace Representatives11616


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 225), mark94, mark225, template496, [
      (EN.Certificate.SharedKeys.v30041, maskMove644), (EN.Certificate.SharedKeys.v30180,
      maskMove1324)]⟩,
     ⟨(blockIndex 94), (blockIndex 226), mark94, mark226, template496, [
       (EN.Certificate.SharedKeys.v30057, maskMove644), (EN.Certificate.SharedKeys.v30199,
       maskMove1324)]⟩,
     ⟨(blockIndex 94), (blockIndex 227), mark94, mark227, template496, [
       (EN.Certificate.SharedKeys.v30062, maskMove644), (EN.Certificate.SharedKeys.v30207,
       maskMove1324)]⟩,
     ⟨(blockIndex 95), (blockIndex 95), mark95, mark95, template483, [
       (EN.Certificate.SharedKeys.v19285, maskMove300), (EN.Certificate.SharedKeys.v23106,
       maskMove953)]⟩,
     ⟨(blockIndex 95), (blockIndex 96), mark95, mark96, template483, [
       (EN.Certificate.SharedKeys.v19288, maskMove300), (EN.Certificate.SharedKeys.v23110,
       maskMove953)]⟩,
     ⟨(blockIndex 95), (blockIndex 97), mark95, mark97, template484, [
       (EN.Certificate.SharedKeys.v26295, maskMove303), (EN.Certificate.SharedKeys.v27070,
       maskMove957)]⟩,
     ⟨(blockIndex 95), (blockIndex 98), mark95, mark98, template484, [
       (EN.Certificate.SharedKeys.v26287, maskMove303), (EN.Certificate.SharedKeys.v27079,
       maskMove957)]⟩,
     ⟨(blockIndex 95), (blockIndex 99), mark95, mark99, template484, [
       (EN.Certificate.SharedKeys.v26300, maskMove303), (EN.Certificate.SharedKeys.v27087,
       maskMove957)]⟩,
     ⟨(blockIndex 95), (blockIndex 100), mark95, mark100, template484, [
       (EN.Certificate.SharedKeys.v26308, maskMove303), (EN.Certificate.SharedKeys.v27114,
       maskMove957)]⟩,
     ⟨(blockIndex 95), (blockIndex 101), mark95, mark101, template484, [
       (EN.Certificate.SharedKeys.v26310, maskMove303), (EN.Certificate.SharedKeys.v27105,
       maskMove957)]⟩,
     ⟨(blockIndex 95), (blockIndex 102), mark95, mark102, template484, [
       (EN.Certificate.SharedKeys.v26304, maskMove303), (EN.Certificate.SharedKeys.v27100,
       maskMove957)]⟩,
     ⟨(blockIndex 95), (blockIndex 103), mark95, mark103, template484, [
       (EN.Certificate.SharedKeys.v26309, maskMove303), (EN.Certificate.SharedKeys.v27109,
       maskMove957)]⟩,
     ⟨(blockIndex 95), (blockIndex 104), mark95, mark104, template485, [
       (EN.Certificate.SharedKeys.v26351, maskMove306), (EN.Certificate.SharedKeys.v27148,
       maskMove960)]⟩,
     ⟨(blockIndex 95), (blockIndex 105), mark95, mark105, template485, [
       (EN.Certificate.SharedKeys.v26343, maskMove306), (EN.Certificate.SharedKeys.v27157,
       maskMove960)]⟩,
     ⟨(blockIndex 95), (blockIndex 106), mark95, mark106, template485, [
       (EN.Certificate.SharedKeys.v26358, maskMove306), (EN.Certificate.SharedKeys.v27165,
       maskMove960)]⟩,
     ⟨(blockIndex 95), (blockIndex 107), mark95, mark107, template485, [
       (EN.Certificate.SharedKeys.v26324, maskMove306), (EN.Certificate.SharedKeys.v27127,
       maskMove960)]⟩,
     ⟨(blockIndex 95), (blockIndex 108), mark95, mark108, template485, [
       (EN.Certificate.SharedKeys.v26377, maskMove306), (EN.Certificate.SharedKeys.v27192,
       maskMove960)]⟩,
     ⟨(blockIndex 95), (blockIndex 109), mark95, mark109, template485, [
       (EN.Certificate.SharedKeys.v26373, maskMove306), (EN.Certificate.SharedKeys.v27183,
       maskMove960)]⟩,
     ⟨(blockIndex 95), (blockIndex 110), mark95, mark110, template485, [
       (EN.Certificate.SharedKeys.v26364, maskMove306), (EN.Certificate.SharedKeys.v27178,
       maskMove960)]⟩,
     ⟨(blockIndex 95), (blockIndex 111), mark95, mark111, template485, [
       (EN.Certificate.SharedKeys.v26369, maskMove306), (EN.Certificate.SharedKeys.v27187,
       maskMove960)]⟩,
     ⟨(blockIndex 95), (blockIndex 151), mark95, mark151, template486, [
       (EN.Certificate.SharedKeys.v25009, maskMove443), (EN.Certificate.SharedKeys.v27367,
       maskMove1079)]⟩,
     ⟨(blockIndex 95), (blockIndex 152), mark95, mark152, template486, [
       (EN.Certificate.SharedKeys.v25012, maskMove443), (EN.Certificate.SharedKeys.v27368,
       maskMove1079)]⟩,
     ⟨(blockIndex 95), (blockIndex 153), mark95, mark153, template487, [
       (EN.Certificate.SharedKeys.v28549, maskMove445), (EN.Certificate.SharedKeys.v29221,
       maskMove1081)]⟩,
     ⟨(blockIndex 95), (blockIndex 154), mark95, mark154, template487, [
       (EN.Certificate.SharedKeys.v28557, maskMove445), (EN.Certificate.SharedKeys.v29230,
       maskMove1081)]⟩,
     ⟨(blockIndex 95), (blockIndex 155), mark95, mark155, template487, [
       (EN.Certificate.SharedKeys.v28564, maskMove445), (EN.Certificate.SharedKeys.v29238,
       maskMove1081)]⟩,
     ⟨(blockIndex 95), (blockIndex 156), mark95, mark156, template487, [
       (EN.Certificate.SharedKeys.v28584, maskMove445), (EN.Certificate.SharedKeys.v29265,
       maskMove1081)]⟩,
     ⟨(blockIndex 95), (blockIndex 157), mark95, mark157, template487, [
       (EN.Certificate.SharedKeys.v28575, maskMove445), (EN.Certificate.SharedKeys.v29256,
       maskMove1081)]⟩,
     ⟨(blockIndex 95), (blockIndex 158), mark95, mark158, template487, [
       (EN.Certificate.SharedKeys.v28570, maskMove445), (EN.Certificate.SharedKeys.v29251,
       maskMove1081)]⟩,
     ⟨(blockIndex 95), (blockIndex 159), mark95, mark159, template487, [
       (EN.Certificate.SharedKeys.v28579, maskMove445), (EN.Certificate.SharedKeys.v29260,
       maskMove1081)]⟩,
     ⟨(blockIndex 95), (blockIndex 160), mark95, mark160, template488, [
       (EN.Certificate.SharedKeys.v28615, maskMove447), (EN.Certificate.SharedKeys.v29299,
       maskMove1083)]⟩,
     ⟨(blockIndex 95), (blockIndex 161), mark95, mark161, template488, [
       (EN.Certificate.SharedKeys.v28623, maskMove447), (EN.Certificate.SharedKeys.v29308,
       maskMove1083)]⟩,
     ⟨(blockIndex 95), (blockIndex 162), mark95, mark162, template488, [
       (EN.Certificate.SharedKeys.v28630, maskMove447), (EN.Certificate.SharedKeys.v29316,
       maskMove1083)]⟩] (by checked_rfl)

end Representatives11616

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11648


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 163), mark95, mark163, template488, [
      (EN.Certificate.SharedKeys.v28596, maskMove447), (EN.Certificate.SharedKeys.v29278,
      maskMove1083)]⟩,
     ⟨(blockIndex 95), (blockIndex 164), mark95, mark164, template488, [
       (EN.Certificate.SharedKeys.v28650, maskMove447), (EN.Certificate.SharedKeys.v29343,
       maskMove1083)]⟩,
     ⟨(blockIndex 95), (blockIndex 165), mark95, mark165, template488, [
       (EN.Certificate.SharedKeys.v28641, maskMove447), (EN.Certificate.SharedKeys.v29334,
       maskMove1083)]⟩,
     ⟨(blockIndex 95), (blockIndex 166), mark95, mark166, template488, [
       (EN.Certificate.SharedKeys.v28636, maskMove447), (EN.Certificate.SharedKeys.v29329,
       maskMove1083)]⟩,
     ⟨(blockIndex 95), (blockIndex 167), mark95, mark167, template488, [
       (EN.Certificate.SharedKeys.v28645, maskMove447), (EN.Certificate.SharedKeys.v29338,
       maskMove1083)]⟩,
     ⟨(blockIndex 95), (blockIndex 168), mark95, mark168, template489, [
       (EN.Certificate.SharedKeys.v27623, maskMove580), (EN.Certificate.SharedKeys.v28678,
       maskMove1264)]⟩,
     ⟨(blockIndex 95), (blockIndex 169), mark95, mark169, template489, [
       (EN.Certificate.SharedKeys.v27614, maskMove581), (EN.Certificate.SharedKeys.v28670,
       maskMove1264)]⟩,
     ⟨(blockIndex 95), (blockIndex 170), mark95, mark170, template489, [
       (EN.Certificate.SharedKeys.v27621, maskMove581), (EN.Certificate.SharedKeys.v28685,
       maskMove1264)]⟩,
     ⟨(blockIndex 95), (blockIndex 171), mark95, mark171, template489, [
       (EN.Certificate.SharedKeys.v27627, maskMove581), (EN.Certificate.SharedKeys.v28704,
       maskMove1264)]⟩,
     ⟨(blockIndex 95), (blockIndex 172), mark95, mark172, template489, [
       (EN.Certificate.SharedKeys.v27628, maskMove581), (EN.Certificate.SharedKeys.v28696,
       maskMove1264)]⟩,
     ⟨(blockIndex 95), (blockIndex 173), mark95, mark173, template489, [
       (EN.Certificate.SharedKeys.v27629, maskMove581), (EN.Certificate.SharedKeys.v28700,
       maskMove1264)]⟩,
     ⟨(blockIndex 95), (blockIndex 174), mark95, mark174, template490, [
       (EN.Certificate.SharedKeys.v27666, maskMove583), (EN.Certificate.SharedKeys.v28744,
       maskMove1266)]⟩,
     ⟨(blockIndex 95), (blockIndex 175), mark95, mark175, template490, [
       (EN.Certificate.SharedKeys.v27659, maskMove583), (EN.Certificate.SharedKeys.v28736,
       maskMove1266)]⟩,
     ⟨(blockIndex 95), (blockIndex 176), mark95, mark176, template490, [
       (EN.Certificate.SharedKeys.v27672, maskMove583), (EN.Certificate.SharedKeys.v28751,
       maskMove1266)]⟩,
     ⟨(blockIndex 95), (blockIndex 177), mark95, mark177, template490, [
       (EN.Certificate.SharedKeys.v27642, maskMove583), (EN.Certificate.SharedKeys.v28717,
       maskMove1266)]⟩,
     ⟨(blockIndex 95), (blockIndex 178), mark95, mark178, template490, [
       (EN.Certificate.SharedKeys.v27685, maskMove583), (EN.Certificate.SharedKeys.v28770,
       maskMove1266)]⟩,
     ⟨(blockIndex 95), (blockIndex 179), mark95, mark179, template490, [
       (EN.Certificate.SharedKeys.v27677, maskMove583), (EN.Certificate.SharedKeys.v28762,
       maskMove1266)]⟩,
     ⟨(blockIndex 95), (blockIndex 180), mark95, mark180, template490, [
       (EN.Certificate.SharedKeys.v27681, maskMove583), (EN.Certificate.SharedKeys.v28766,
       maskMove1266)]⟩,
     ⟨(blockIndex 95), (blockIndex 181), mark95, mark181, template491, [
       (EN.Certificate.SharedKeys.v29715, maskMove593), (EN.Certificate.SharedKeys.v29921,
       maskMove1272)]⟩,
     ⟨(blockIndex 95), (blockIndex 182), mark95, mark182, template491, [
       (EN.Certificate.SharedKeys.v29723, maskMove593), (EN.Certificate.SharedKeys.v29928,
       maskMove1272)]⟩,
     ⟨(blockIndex 95), (blockIndex 183), mark95, mark183, template491, [
       (EN.Certificate.SharedKeys.v29730, maskMove593), (EN.Certificate.SharedKeys.v29933,
       maskMove1272)]⟩,
     ⟨(blockIndex 95), (blockIndex 184), mark95, mark184, template491, [
       (EN.Certificate.SharedKeys.v29750, maskMove593), (EN.Certificate.SharedKeys.v29938,
       maskMove1272)]⟩,
     ⟨(blockIndex 95), (blockIndex 185), mark95, mark185, template491, [
       (EN.Certificate.SharedKeys.v29736, maskMove593), (EN.Certificate.SharedKeys.v29921,
       maskMove1273)]⟩,
     ⟨(blockIndex 95), (blockIndex 186), mark95, mark186, template491, [
       (EN.Certificate.SharedKeys.v29741, maskMove593), (EN.Certificate.SharedKeys.v29928,
       maskMove1273)]⟩,
     ⟨(blockIndex 95), (blockIndex 187), mark95, mark187, template491, [
       (EN.Certificate.SharedKeys.v29745, maskMove593), (EN.Certificate.SharedKeys.v29933,
       maskMove1273)]⟩,
     ⟨(blockIndex 95), (blockIndex 188), mark95, mark188, template492, [
       (EN.Certificate.SharedKeys.v29781, maskMove598), (EN.Certificate.SharedKeys.v29967,
       maskMove1275)]⟩,
     ⟨(blockIndex 95), (blockIndex 189), mark95, mark189, template492, [
       (EN.Certificate.SharedKeys.v29789, maskMove598), (EN.Certificate.SharedKeys.v29974,
       maskMove1275)]⟩,
     ⟨(blockIndex 95), (blockIndex 190), mark95, mark190, template492, [
       (EN.Certificate.SharedKeys.v29796, maskMove598), (EN.Certificate.SharedKeys.v29979,
       maskMove1275)]⟩,
     ⟨(blockIndex 95), (blockIndex 191), mark95, mark191, template492, [
       (EN.Certificate.SharedKeys.v29762, maskMove598), (EN.Certificate.SharedKeys.v29947,
       maskMove1275)]⟩,
     ⟨(blockIndex 95), (blockIndex 192), mark95, mark192, template492, [
       (EN.Certificate.SharedKeys.v29816, maskMove598), (EN.Certificate.SharedKeys.v29984,
       maskMove1275)]⟩,
     ⟨(blockIndex 95), (blockIndex 193), mark95, mark193, template492, [
       (EN.Certificate.SharedKeys.v29802, maskMove598), (EN.Certificate.SharedKeys.v29967,
       maskMove1276)]⟩,
     ⟨(blockIndex 95), (blockIndex 194), mark95, mark194, template492, [
       (EN.Certificate.SharedKeys.v29807, maskMove598), (EN.Certificate.SharedKeys.v29974,
       maskMove1276)]⟩] (by checked_rfl)

end Representatives11648

namespace Representatives11680


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 195), mark95, mark195, template492, [
      (EN.Certificate.SharedKeys.v29811, maskMove598), (EN.Certificate.SharedKeys.v29979,
      maskMove1276)]⟩,
     ⟨(blockIndex 95), (blockIndex 196), mark95, mark196, template493, [
       (EN.Certificate.SharedKeys.v27949, maskMove629), (EN.Certificate.SharedKeys.v29374,
       maskMove1310)]⟩,
     ⟨(blockIndex 95), (blockIndex 197), mark95, mark197, template493, [
       (EN.Certificate.SharedKeys.v27939, maskMove630), (EN.Certificate.SharedKeys.v29365,
       maskMove1310)]⟩,
     ⟨(blockIndex 95), (blockIndex 198), mark95, mark198, template493, [
       (EN.Certificate.SharedKeys.v27947, maskMove630), (EN.Certificate.SharedKeys.v29382,
       maskMove1310)]⟩,
     ⟨(blockIndex 95), (blockIndex 199), mark95, mark199, template493, [
       (EN.Certificate.SharedKeys.v27957, maskMove630), (EN.Certificate.SharedKeys.v29408,
       maskMove1310)]⟩,
     ⟨(blockIndex 95), (blockIndex 200), mark95, mark200, template493, [
       (EN.Certificate.SharedKeys.v27953, maskMove630), (EN.Certificate.SharedKeys.v29389,
       maskMove1310)]⟩,
     ⟨(blockIndex 95), (blockIndex 201), mark95, mark201, template493, [
       (EN.Certificate.SharedKeys.v27958, maskMove630), (EN.Certificate.SharedKeys.v29400,
       maskMove1310)]⟩,
     ⟨(blockIndex 95), (blockIndex 202), mark95, mark202, template493, [
       (EN.Certificate.SharedKeys.v27959, maskMove630), (EN.Certificate.SharedKeys.v29404,
       maskMove1310)]⟩,
     ⟨(blockIndex 95), (blockIndex 203), mark95, mark203, template494, [
       (EN.Certificate.SharedKeys.v28000, maskMove632), (EN.Certificate.SharedKeys.v29452,
       maskMove1312)]⟩,
     ⟨(blockIndex 95), (blockIndex 204), mark95, mark204, template494, [
       (EN.Certificate.SharedKeys.v27992, maskMove632), (EN.Certificate.SharedKeys.v29443,
       maskMove1312)]⟩,
     ⟨(blockIndex 95), (blockIndex 205), mark95, mark205, template494, [
       (EN.Certificate.SharedKeys.v28007, maskMove632), (EN.Certificate.SharedKeys.v29460,
       maskMove1312)]⟩,
     ⟨(blockIndex 95), (blockIndex 206), mark95, mark206, template494, [
       (EN.Certificate.SharedKeys.v27973, maskMove632), (EN.Certificate.SharedKeys.v29422,
       maskMove1312)]⟩,
     ⟨(blockIndex 95), (blockIndex 207), mark95, mark207, template494, [
       (EN.Certificate.SharedKeys.v28026, maskMove632), (EN.Certificate.SharedKeys.v29486,
       maskMove1312)]⟩,
     ⟨(blockIndex 95), (blockIndex 208), mark95, mark208, template494, [
       (EN.Certificate.SharedKeys.v28013, maskMove632), (EN.Certificate.SharedKeys.v29467,
       maskMove1312)]⟩,
     ⟨(blockIndex 95), (blockIndex 209), mark95, mark209, template494, [
       (EN.Certificate.SharedKeys.v28018, maskMove632), (EN.Certificate.SharedKeys.v29478,
       maskMove1312)]⟩,
     ⟨(blockIndex 95), (blockIndex 210), mark95, mark210, template494, [
       (EN.Certificate.SharedKeys.v28022, maskMove632), (EN.Certificate.SharedKeys.v29482,
       maskMove1312)]⟩,
     ⟨(blockIndex 95), (blockIndex 211), mark95, mark211, template495, [
       (EN.Certificate.SharedKeys.v30012, maskMove640), (EN.Certificate.SharedKeys.v30127,
       maskMove1321)]⟩,
     ⟨(blockIndex 95), (blockIndex 212), mark95, mark212, template495, [
       (EN.Certificate.SharedKeys.v30005, maskMove640), (EN.Certificate.SharedKeys.v30132,
       maskMove1321)]⟩,
     ⟨(blockIndex 95), (blockIndex 213), mark95, mark213, template495, [
       (EN.Certificate.SharedKeys.v30017, maskMove640), (EN.Certificate.SharedKeys.v30136,
       maskMove1321)]⟩,
     ⟨(blockIndex 95), (blockIndex 214), mark95, mark214, template495, [
       (EN.Certificate.SharedKeys.v30021, maskMove640), (EN.Certificate.SharedKeys.v30141,
       maskMove1321)]⟩,
     ⟨(blockIndex 95), (blockIndex 215), mark95, mark215, template495, [
       (EN.Certificate.SharedKeys.v30005, maskMove641), (EN.Certificate.SharedKeys.v30097,
       maskMove1321)]⟩,
     ⟨(blockIndex 95), (blockIndex 216), mark95, mark216, template495, [
       (EN.Certificate.SharedKeys.v29996, maskMove641), (EN.Certificate.SharedKeys.v30087,
       maskMove1321)]⟩,
     ⟨(blockIndex 95), (blockIndex 217), mark95, mark217, template495, [
       (EN.Certificate.SharedKeys.v30012, maskMove641), (EN.Certificate.SharedKeys.v30106,
       maskMove1321)]⟩,
     ⟨(blockIndex 95), (blockIndex 218), mark95, mark218, template495, [
       (EN.Certificate.SharedKeys.v30017, maskMove641), (EN.Certificate.SharedKeys.v30114,
       maskMove1321)]⟩,
     ⟨(blockIndex 95), (blockIndex 219), mark95, mark219, template496, [
       (EN.Certificate.SharedKeys.v30055, maskMove643), (EN.Certificate.SharedKeys.v30218,
       maskMove1324)]⟩,
     ⟨(blockIndex 95), (blockIndex 220), mark95, mark220, template496, [
       (EN.Certificate.SharedKeys.v30048, maskMove643), (EN.Certificate.SharedKeys.v30223,
       maskMove1324)]⟩,
     ⟨(blockIndex 95), (blockIndex 221), mark95, mark221, template496, [
       (EN.Certificate.SharedKeys.v30060, maskMove643), (EN.Certificate.SharedKeys.v30227,
       maskMove1324)]⟩,
     ⟨(blockIndex 95), (blockIndex 222), mark95, mark222, template496, [
       (EN.Certificate.SharedKeys.v30029, maskMove643), (EN.Certificate.SharedKeys.v30155,
       maskMove1324)]⟩,
     ⟨(blockIndex 95), (blockIndex 223), mark95, mark223, template496, [
       (EN.Certificate.SharedKeys.v30064, maskMove643), (EN.Certificate.SharedKeys.v30232,
       maskMove1324)]⟩,
     ⟨(blockIndex 95), (blockIndex 224), mark95, mark224, template496, [
       (EN.Certificate.SharedKeys.v30048, maskMove644), (EN.Certificate.SharedKeys.v30188,
       maskMove1324)]⟩,
     ⟨(blockIndex 95), (blockIndex 225), mark95, mark225, template496, [
       (EN.Certificate.SharedKeys.v30039, maskMove644), (EN.Certificate.SharedKeys.v30178,
       maskMove1324)]⟩,
     ⟨(blockIndex 95), (blockIndex 226), mark95, mark226, template496, [
       (EN.Certificate.SharedKeys.v30055, maskMove644), (EN.Certificate.SharedKeys.v30197,
       maskMove1324)]⟩] (by checked_rfl)

end Representatives11680

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11712


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 95), (blockIndex 227), mark95, mark227, template496, [
      (EN.Certificate.SharedKeys.v30060, maskMove644), (EN.Certificate.SharedKeys.v30205,
      maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 96), mark96, mark96, template483, [
       (EN.Certificate.SharedKeys.v19292, maskMove300), (EN.Certificate.SharedKeys.v23117,
       maskMove953)]⟩,
     ⟨(blockIndex 96), (blockIndex 97), mark96, mark97, template484, [
       (EN.Certificate.SharedKeys.v26297, maskMove303), (EN.Certificate.SharedKeys.v27071,
       maskMove957)]⟩,
     ⟨(blockIndex 96), (blockIndex 98), mark96, mark98, template484, [
       (EN.Certificate.SharedKeys.v26291, maskMove303), (EN.Certificate.SharedKeys.v27080,
       maskMove957)]⟩,
     ⟨(blockIndex 96), (blockIndex 99), mark96, mark99, template484, [
       (EN.Certificate.SharedKeys.v26302, maskMove303), (EN.Certificate.SharedKeys.v27088,
       maskMove957)]⟩,
     ⟨(blockIndex 96), (blockIndex 100), mark96, mark100, template484, [
       (EN.Certificate.SharedKeys.v26314, maskMove303), (EN.Certificate.SharedKeys.v27116,
       maskMove957)]⟩,
     ⟨(blockIndex 96), (blockIndex 101), mark96, mark101, template484, [
       (EN.Certificate.SharedKeys.v26314, maskMove304), (EN.Certificate.SharedKeys.v27106,
       maskMove957)]⟩,
     ⟨(blockIndex 96), (blockIndex 102), mark96, mark102, template484, [
       (EN.Certificate.SharedKeys.v26306, maskMove303), (EN.Certificate.SharedKeys.v27101,
       maskMove957)]⟩,
     ⟨(blockIndex 96), (blockIndex 103), mark96, mark103, template484, [
       (EN.Certificate.SharedKeys.v26311, maskMove304), (EN.Certificate.SharedKeys.v27110,
       maskMove957)]⟩,
     ⟨(blockIndex 96), (blockIndex 104), mark96, mark104, template485, [
       (EN.Certificate.SharedKeys.v26353, maskMove306), (EN.Certificate.SharedKeys.v27149,
       maskMove960)]⟩,
     ⟨(blockIndex 96), (blockIndex 105), mark96, mark105, template485, [
       (EN.Certificate.SharedKeys.v26345, maskMove306), (EN.Certificate.SharedKeys.v27158,
       maskMove960)]⟩,
     ⟨(blockIndex 96), (blockIndex 106), mark96, mark106, template485, [
       (EN.Certificate.SharedKeys.v26360, maskMove306), (EN.Certificate.SharedKeys.v27166,
       maskMove960)]⟩,
     ⟨(blockIndex 96), (blockIndex 107), mark96, mark107, template485, [
       (EN.Certificate.SharedKeys.v26326, maskMove306), (EN.Certificate.SharedKeys.v27128,
       maskMove960)]⟩,
     ⟨(blockIndex 96), (blockIndex 108), mark96, mark108, template485, [
       (EN.Certificate.SharedKeys.v26380, maskMove306), (EN.Certificate.SharedKeys.v27194,
       maskMove960)]⟩,
     ⟨(blockIndex 96), (blockIndex 109), mark96, mark109, template485, [
       (EN.Certificate.SharedKeys.v26375, maskMove306), (EN.Certificate.SharedKeys.v27184,
       maskMove960)]⟩,
     ⟨(blockIndex 96), (blockIndex 110), mark96, mark110, template485, [
       (EN.Certificate.SharedKeys.v26366, maskMove306), (EN.Certificate.SharedKeys.v27179,
       maskMove960)]⟩,
     ⟨(blockIndex 96), (blockIndex 111), mark96, mark111, template485, [
       (EN.Certificate.SharedKeys.v26371, maskMove306), (EN.Certificate.SharedKeys.v27188,
       maskMove960)]⟩,
     ⟨(blockIndex 96), (blockIndex 152), mark96, mark152, template486, [
       (EN.Certificate.SharedKeys.v25016, maskMove443), (EN.Certificate.SharedKeys.v27371,
       maskMove1079)]⟩,
     ⟨(blockIndex 96), (blockIndex 153), mark96, mark153, template487, [
       (EN.Certificate.SharedKeys.v28550, maskMove445), (EN.Certificate.SharedKeys.v29222,
       maskMove1081)]⟩,
     ⟨(blockIndex 96), (blockIndex 154), mark96, mark154, template487, [
       (EN.Certificate.SharedKeys.v28558, maskMove445), (EN.Certificate.SharedKeys.v29231,
       maskMove1081)]⟩,
     ⟨(blockIndex 96), (blockIndex 155), mark96, mark155, template487, [
       (EN.Certificate.SharedKeys.v28565, maskMove445), (EN.Certificate.SharedKeys.v29239,
       maskMove1081)]⟩,
     ⟨(blockIndex 96), (blockIndex 156), mark96, mark156, template487, [
       (EN.Certificate.SharedKeys.v28586, maskMove445), (EN.Certificate.SharedKeys.v29267,
       maskMove1081)]⟩,
     ⟨(blockIndex 96), (blockIndex 157), mark96, mark157, template487, [
       (EN.Certificate.SharedKeys.v28576, maskMove445), (EN.Certificate.SharedKeys.v29257,
       maskMove1081)]⟩,
     ⟨(blockIndex 96), (blockIndex 158), mark96, mark158, template487, [
       (EN.Certificate.SharedKeys.v28571, maskMove445), (EN.Certificate.SharedKeys.v29252,
       maskMove1081)]⟩,
     ⟨(blockIndex 96), (blockIndex 159), mark96, mark159, template487, [
       (EN.Certificate.SharedKeys.v28580, maskMove445), (EN.Certificate.SharedKeys.v29261,
       maskMove1081)]⟩,
     ⟨(blockIndex 96), (blockIndex 160), mark96, mark160, template488, [
       (EN.Certificate.SharedKeys.v28616, maskMove447), (EN.Certificate.SharedKeys.v29300,
       maskMove1083)]⟩,
     ⟨(blockIndex 96), (blockIndex 161), mark96, mark161, template488, [
       (EN.Certificate.SharedKeys.v28624, maskMove447), (EN.Certificate.SharedKeys.v29309,
       maskMove1083)]⟩,
     ⟨(blockIndex 96), (blockIndex 162), mark96, mark162, template488, [
       (EN.Certificate.SharedKeys.v28631, maskMove447), (EN.Certificate.SharedKeys.v29317,
       maskMove1083)]⟩,
     ⟨(blockIndex 96), (blockIndex 163), mark96, mark163, template488, [
       (EN.Certificate.SharedKeys.v28597, maskMove447), (EN.Certificate.SharedKeys.v29279,
       maskMove1083)]⟩,
     ⟨(blockIndex 96), (blockIndex 164), mark96, mark164, template488, [
       (EN.Certificate.SharedKeys.v28652, maskMove447), (EN.Certificate.SharedKeys.v29345,
       maskMove1083)]⟩,
     ⟨(blockIndex 96), (blockIndex 165), mark96, mark165, template488, [
       (EN.Certificate.SharedKeys.v28642, maskMove447), (EN.Certificate.SharedKeys.v29335,
       maskMove1083)]⟩,
     ⟨(blockIndex 96), (blockIndex 166), mark96, mark166, template488, [
       (EN.Certificate.SharedKeys.v28637, maskMove447), (EN.Certificate.SharedKeys.v29330,
       maskMove1083)]⟩] (by checked_rfl)

end Representatives11712

namespace Representatives11744


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 167), mark96, mark167, template488, [
      (EN.Certificate.SharedKeys.v28646, maskMove447), (EN.Certificate.SharedKeys.v29339,
      maskMove1083)]⟩,
     ⟨(blockIndex 96), (blockIndex 168), mark96, mark168, template489, [
       (EN.Certificate.SharedKeys.v27625, maskMove580), (EN.Certificate.SharedKeys.v28680,
       maskMove1264)]⟩,
     ⟨(blockIndex 96), (blockIndex 169), mark96, mark169, template489, [
       (EN.Certificate.SharedKeys.v27618, maskMove581), (EN.Certificate.SharedKeys.v28672,
       maskMove1264)]⟩,
     ⟨(blockIndex 96), (blockIndex 170), mark96, mark170, template489, [
       (EN.Certificate.SharedKeys.v27625, maskMove581), (EN.Certificate.SharedKeys.v28687,
       maskMove1264)]⟩,
     ⟨(blockIndex 96), (blockIndex 171), mark96, mark171, template489, [
       (EN.Certificate.SharedKeys.v27633, maskMove581), (EN.Certificate.SharedKeys.v28707,
       maskMove1264)]⟩,
     ⟨(blockIndex 96), (blockIndex 172), mark96, mark172, template489, [
       (EN.Certificate.SharedKeys.v27630, maskMove580), (EN.Certificate.SharedKeys.v28698,
       maskMove1264)]⟩,
     ⟨(blockIndex 96), (blockIndex 173), mark96, mark173, template489, [
       (EN.Certificate.SharedKeys.v27633, maskMove580), (EN.Certificate.SharedKeys.v28702,
       maskMove1264)]⟩,
     ⟨(blockIndex 96), (blockIndex 174), mark96, mark174, template490, [
       (EN.Certificate.SharedKeys.v27668, maskMove583), (EN.Certificate.SharedKeys.v28746,
       maskMove1266)]⟩,
     ⟨(blockIndex 96), (blockIndex 175), mark96, mark175, template490, [
       (EN.Certificate.SharedKeys.v27661, maskMove583), (EN.Certificate.SharedKeys.v28738,
       maskMove1266)]⟩,
     ⟨(blockIndex 96), (blockIndex 176), mark96, mark176, template490, [
       (EN.Certificate.SharedKeys.v27674, maskMove583), (EN.Certificate.SharedKeys.v28753,
       maskMove1266)]⟩,
     ⟨(blockIndex 96), (blockIndex 177), mark96, mark177, template490, [
       (EN.Certificate.SharedKeys.v27644, maskMove583), (EN.Certificate.SharedKeys.v28719,
       maskMove1266)]⟩,
     ⟨(blockIndex 96), (blockIndex 178), mark96, mark178, template490, [
       (EN.Certificate.SharedKeys.v27688, maskMove583), (EN.Certificate.SharedKeys.v28773,
       maskMove1266)]⟩,
     ⟨(blockIndex 96), (blockIndex 179), mark96, mark179, template490, [
       (EN.Certificate.SharedKeys.v27679, maskMove583), (EN.Certificate.SharedKeys.v28764,
       maskMove1266)]⟩,
     ⟨(blockIndex 96), (blockIndex 180), mark96, mark180, template490, [
       (EN.Certificate.SharedKeys.v27683, maskMove583), (EN.Certificate.SharedKeys.v28768,
       maskMove1266)]⟩,
     ⟨(blockIndex 96), (blockIndex 181), mark96, mark181, template491, [
       (EN.Certificate.SharedKeys.v29716, maskMove593), (EN.Certificate.SharedKeys.v29922,
       maskMove1272)]⟩,
     ⟨(blockIndex 96), (blockIndex 182), mark96, mark182, template491, [
       (EN.Certificate.SharedKeys.v29724, maskMove593), (EN.Certificate.SharedKeys.v29929,
       maskMove1272)]⟩,
     ⟨(blockIndex 96), (blockIndex 183), mark96, mark183, template491, [
       (EN.Certificate.SharedKeys.v29731, maskMove593), (EN.Certificate.SharedKeys.v29934,
       maskMove1272)]⟩,
     ⟨(blockIndex 96), (blockIndex 184), mark96, mark184, template491, [
       (EN.Certificate.SharedKeys.v29752, maskMove593), (EN.Certificate.SharedKeys.v29940,
       maskMove1272)]⟩,
     ⟨(blockIndex 96), (blockIndex 185), mark96, mark185, template491, [
       (EN.Certificate.SharedKeys.v29737, maskMove593), (EN.Certificate.SharedKeys.v29922,
       maskMove1273)]⟩,
     ⟨(blockIndex 96), (blockIndex 186), mark96, mark186, template491, [
       (EN.Certificate.SharedKeys.v29742, maskMove593), (EN.Certificate.SharedKeys.v29929,
       maskMove1273)]⟩,
     ⟨(blockIndex 96), (blockIndex 187), mark96, mark187, template491, [
       (EN.Certificate.SharedKeys.v29746, maskMove593), (EN.Certificate.SharedKeys.v29934,
       maskMove1273)]⟩,
     ⟨(blockIndex 96), (blockIndex 188), mark96, mark188, template492, [
       (EN.Certificate.SharedKeys.v29782, maskMove598), (EN.Certificate.SharedKeys.v29968,
       maskMove1275)]⟩,
     ⟨(blockIndex 96), (blockIndex 189), mark96, mark189, template492, [
       (EN.Certificate.SharedKeys.v29790, maskMove598), (EN.Certificate.SharedKeys.v29975,
       maskMove1275)]⟩,
     ⟨(blockIndex 96), (blockIndex 190), mark96, mark190, template492, [
       (EN.Certificate.SharedKeys.v29797, maskMove598), (EN.Certificate.SharedKeys.v29980,
       maskMove1275)]⟩,
     ⟨(blockIndex 96), (blockIndex 191), mark96, mark191, template492, [
       (EN.Certificate.SharedKeys.v29763, maskMove598), (EN.Certificate.SharedKeys.v29948,
       maskMove1275)]⟩,
     ⟨(blockIndex 96), (blockIndex 192), mark96, mark192, template492, [
       (EN.Certificate.SharedKeys.v29818, maskMove598), (EN.Certificate.SharedKeys.v29986,
       maskMove1275)]⟩,
     ⟨(blockIndex 96), (blockIndex 193), mark96, mark193, template492, [
       (EN.Certificate.SharedKeys.v29803, maskMove598), (EN.Certificate.SharedKeys.v29968,
       maskMove1276)]⟩,
     ⟨(blockIndex 96), (blockIndex 194), mark96, mark194, template492, [
       (EN.Certificate.SharedKeys.v29808, maskMove598), (EN.Certificate.SharedKeys.v29975,
       maskMove1276)]⟩,
     ⟨(blockIndex 96), (blockIndex 195), mark96, mark195, template492, [
       (EN.Certificate.SharedKeys.v29812, maskMove598), (EN.Certificate.SharedKeys.v29980,
       maskMove1276)]⟩,
     ⟨(blockIndex 96), (blockIndex 196), mark96, mark196, template493, [
       (EN.Certificate.SharedKeys.v27951, maskMove629), (EN.Certificate.SharedKeys.v29376,
       maskMove1310)]⟩,
     ⟨(blockIndex 96), (blockIndex 197), mark96, mark197, template493, [
       (EN.Certificate.SharedKeys.v27943, maskMove630), (EN.Certificate.SharedKeys.v29367,
       maskMove1310)]⟩,
     ⟨(blockIndex 96), (blockIndex 198), mark96, mark198, template493, [
       (EN.Certificate.SharedKeys.v27951, maskMove630), (EN.Certificate.SharedKeys.v29384,
       maskMove1310)]⟩] (by checked_rfl)

end Representatives11744

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11776


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 96), (blockIndex 199), mark96, mark199, template493, [
      (EN.Certificate.SharedKeys.v27963, maskMove630), (EN.Certificate.SharedKeys.v29411,
      maskMove1310)]⟩,
     ⟨(blockIndex 96), (blockIndex 200), mark96, mark200, template493, [
       (EN.Certificate.SharedKeys.v27955, maskMove630), (EN.Certificate.SharedKeys.v29391,
       maskMove1310)]⟩,
     ⟨(blockIndex 96), (blockIndex 201), mark96, mark201, template493, [
       (EN.Certificate.SharedKeys.v27960, maskMove629), (EN.Certificate.SharedKeys.v29402,
       maskMove1310)]⟩,
     ⟨(blockIndex 96), (blockIndex 202), mark96, mark202, template493, [
       (EN.Certificate.SharedKeys.v27963, maskMove629), (EN.Certificate.SharedKeys.v29406,
       maskMove1310)]⟩,
     ⟨(blockIndex 96), (blockIndex 203), mark96, mark203, template494, [
       (EN.Certificate.SharedKeys.v28002, maskMove632), (EN.Certificate.SharedKeys.v29454,
       maskMove1312)]⟩,
     ⟨(blockIndex 96), (blockIndex 204), mark96, mark204, template494, [
       (EN.Certificate.SharedKeys.v27994, maskMove632), (EN.Certificate.SharedKeys.v29445,
       maskMove1312)]⟩,
     ⟨(blockIndex 96), (blockIndex 205), mark96, mark205, template494, [
       (EN.Certificate.SharedKeys.v28009, maskMove632), (EN.Certificate.SharedKeys.v29462,
       maskMove1312)]⟩,
     ⟨(blockIndex 96), (blockIndex 206), mark96, mark206, template494, [
       (EN.Certificate.SharedKeys.v27975, maskMove632), (EN.Certificate.SharedKeys.v29424,
       maskMove1312)]⟩,
     ⟨(blockIndex 96), (blockIndex 207), mark96, mark207, template494, [
       (EN.Certificate.SharedKeys.v28029, maskMove632), (EN.Certificate.SharedKeys.v29489,
       maskMove1312)]⟩,
     ⟨(blockIndex 96), (blockIndex 208), mark96, mark208, template494, [
       (EN.Certificate.SharedKeys.v28015, maskMove632), (EN.Certificate.SharedKeys.v29469,
       maskMove1312)]⟩,
     ⟨(blockIndex 96), (blockIndex 209), mark96, mark209, template494, [
       (EN.Certificate.SharedKeys.v28020, maskMove632), (EN.Certificate.SharedKeys.v29480,
       maskMove1312)]⟩,
     ⟨(blockIndex 96), (blockIndex 210), mark96, mark210, template494, [
       (EN.Certificate.SharedKeys.v28024, maskMove632), (EN.Certificate.SharedKeys.v29484,
       maskMove1312)]⟩,
     ⟨(blockIndex 96), (blockIndex 211), mark96, mark211, template495, [
       (EN.Certificate.SharedKeys.v30014, maskMove640), (EN.Certificate.SharedKeys.v30128,
       maskMove1321)]⟩,
     ⟨(blockIndex 96), (blockIndex 212), mark96, mark212, template495, [
       (EN.Certificate.SharedKeys.v30007, maskMove640), (EN.Certificate.SharedKeys.v30133,
       maskMove1321)]⟩,
     ⟨(blockIndex 96), (blockIndex 213), mark96, mark213, template495, [
       (EN.Certificate.SharedKeys.v30019, maskMove640), (EN.Certificate.SharedKeys.v30137,
       maskMove1321)]⟩,
     ⟨(blockIndex 96), (blockIndex 214), mark96, mark214, template495, [
       (EN.Certificate.SharedKeys.v30023, maskMove640), (EN.Certificate.SharedKeys.v30143,
       maskMove1321)]⟩,
     ⟨(blockIndex 96), (blockIndex 215), mark96, mark215, template495, [
       (EN.Certificate.SharedKeys.v30006, maskMove641), (EN.Certificate.SharedKeys.v30098,
       maskMove1321)]⟩,
     ⟨(blockIndex 96), (blockIndex 216), mark96, mark216, template495, [
       (EN.Certificate.SharedKeys.v29997, maskMove641), (EN.Certificate.SharedKeys.v30088,
       maskMove1321)]⟩,
     ⟨(blockIndex 96), (blockIndex 217), mark96, mark217, template495, [
       (EN.Certificate.SharedKeys.v30013, maskMove641), (EN.Certificate.SharedKeys.v30107,
       maskMove1321)]⟩,
     ⟨(blockIndex 96), (blockIndex 218), mark96, mark218, template495, [
       (EN.Certificate.SharedKeys.v30018, maskMove641), (EN.Certificate.SharedKeys.v30115,
       maskMove1321)]⟩,
     ⟨(blockIndex 96), (blockIndex 219), mark96, mark219, template496, [
       (EN.Certificate.SharedKeys.v30057, maskMove643), (EN.Certificate.SharedKeys.v30219,
       maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 220), mark96, mark220, template496, [
       (EN.Certificate.SharedKeys.v30050, maskMove643), (EN.Certificate.SharedKeys.v30224,
       maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 221), mark96, mark221, template496, [
       (EN.Certificate.SharedKeys.v30062, maskMove643), (EN.Certificate.SharedKeys.v30228,
       maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 222), mark96, mark222, template496, [
       (EN.Certificate.SharedKeys.v30030, maskMove644), (EN.Certificate.SharedKeys.v30156,
       maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 223), mark96, mark223, template496, [
       (EN.Certificate.SharedKeys.v30066, maskMove643), (EN.Certificate.SharedKeys.v30234,
       maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 224), mark96, mark224, template496, [
       (EN.Certificate.SharedKeys.v30049, maskMove644), (EN.Certificate.SharedKeys.v30189,
       maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 225), mark96, mark225, template496, [
       (EN.Certificate.SharedKeys.v30040, maskMove644), (EN.Certificate.SharedKeys.v30179,
       maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 226), mark96, mark226, template496, [
       (EN.Certificate.SharedKeys.v30056, maskMove644), (EN.Certificate.SharedKeys.v30198,
       maskMove1324)]⟩,
     ⟨(blockIndex 96), (blockIndex 227), mark96, mark227, template496, [
       (EN.Certificate.SharedKeys.v30061, maskMove644), (EN.Certificate.SharedKeys.v30206,
       maskMove1324)]⟩,
     ⟨(blockIndex 97), (blockIndex 97), mark97, mark97, template497, [
       (EN.Certificate.SharedKeys.v30485, maskMove307), (EN.Certificate.SharedKeys.v30975,
       maskMove961)]⟩,
     ⟨(blockIndex 97), (blockIndex 98), mark97, mark98, template497, [
       (EN.Certificate.SharedKeys.v30486, maskMove307), (EN.Certificate.SharedKeys.v30976,
       maskMove961)]⟩,
     ⟨(blockIndex 97), (blockIndex 99), mark97, mark99, template497, [
       (EN.Certificate.SharedKeys.v30487, maskMove307), (EN.Certificate.SharedKeys.v30977,
       maskMove961)]⟩] (by checked_rfl)

end Representatives11776

namespace Representatives11808


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 100), mark97, mark100, template497, [
      (EN.Certificate.SharedKeys.v30491, maskMove307), (EN.Certificate.SharedKeys.v30982,
      maskMove961)]⟩,
     ⟨(blockIndex 97), (blockIndex 101), mark97, mark101, template497, [
       (EN.Certificate.SharedKeys.v30488, maskMove308), (EN.Certificate.SharedKeys.v30979,
       maskMove962)]⟩,
     ⟨(blockIndex 97), (blockIndex 102), mark97, mark102, template497, [
       (EN.Certificate.SharedKeys.v30489, maskMove308), (EN.Certificate.SharedKeys.v30980,
       maskMove962)]⟩,
     ⟨(blockIndex 97), (blockIndex 103), mark97, mark103, template497, [
       (EN.Certificate.SharedKeys.v30490, maskMove308), (EN.Certificate.SharedKeys.v30981,
       maskMove962)]⟩,
     ⟨(blockIndex 97), (blockIndex 104), mark97, mark104, template498, [
       (EN.Certificate.SharedKeys.v30530, maskMove309), (EN.Certificate.SharedKeys.v31029,
       maskMove963)]⟩,
     ⟨(blockIndex 97), (blockIndex 105), mark97, mark105, template498, [
       (EN.Certificate.SharedKeys.v30531, maskMove309), (EN.Certificate.SharedKeys.v31030,
       maskMove963)]⟩,
     ⟨(blockIndex 97), (blockIndex 106), mark97, mark106, template498, [
       (EN.Certificate.SharedKeys.v30532, maskMove309), (EN.Certificate.SharedKeys.v31031,
       maskMove963)]⟩,
     ⟨(blockIndex 97), (blockIndex 107), mark97, mark107, template498, [
       (EN.Certificate.SharedKeys.v30520, maskMove309), (EN.Certificate.SharedKeys.v31018,
       maskMove963)]⟩,
     ⟨(blockIndex 97), (blockIndex 108), mark97, mark108, template498, [
       (EN.Certificate.SharedKeys.v30539, maskMove309), (EN.Certificate.SharedKeys.v31039,
       maskMove963)]⟩,
     ⟨(blockIndex 97), (blockIndex 109), mark97, mark109, template498, [
       (EN.Certificate.SharedKeys.v30533, maskMove309), (EN.Certificate.SharedKeys.v31033,
       maskMove963)]⟩,
     ⟨(blockIndex 97), (blockIndex 110), mark97, mark110, template498, [
       (EN.Certificate.SharedKeys.v30534, maskMove309), (EN.Certificate.SharedKeys.v31034,
       maskMove963)]⟩,
     ⟨(blockIndex 97), (blockIndex 111), mark97, mark111, template498, [
       (EN.Certificate.SharedKeys.v30535, maskMove309), (EN.Certificate.SharedKeys.v31035,
       maskMove963)]⟩,
     ⟨(blockIndex 97), (blockIndex 153), mark97, mark153, template499, [
       (EN.Certificate.SharedKeys.v31376, maskMove449), (EN.Certificate.SharedKeys.v31731,
       maskMove1085)]⟩,
     ⟨(blockIndex 97), (blockIndex 154), mark97, mark154, template499, [
       (EN.Certificate.SharedKeys.v31377, maskMove448), (EN.Certificate.SharedKeys.v31732,
       maskMove1084)]⟩,
     ⟨(blockIndex 97), (blockIndex 155), mark97, mark155, template499, [
       (EN.Certificate.SharedKeys.v31377, maskMove449), (EN.Certificate.SharedKeys.v31732,
       maskMove1085)]⟩,
     ⟨(blockIndex 97), (blockIndex 156), mark97, mark156, template499, [
       (EN.Certificate.SharedKeys.v31381, maskMove449), (EN.Certificate.SharedKeys.v31737,
       maskMove1085)]⟩,
     ⟨(blockIndex 97), (blockIndex 157), mark97, mark157, template499, [
       (EN.Certificate.SharedKeys.v31378, maskMove448), (EN.Certificate.SharedKeys.v31734,
       maskMove1084)]⟩,
     ⟨(blockIndex 97), (blockIndex 158), mark97, mark158, template499, [
       (EN.Certificate.SharedKeys.v31379, maskMove448), (EN.Certificate.SharedKeys.v31735,
       maskMove1084)]⟩,
     ⟨(blockIndex 97), (blockIndex 159), mark97, mark159, template499, [
       (EN.Certificate.SharedKeys.v31380, maskMove448), (EN.Certificate.SharedKeys.v31736,
       maskMove1084)]⟩,
     ⟨(blockIndex 97), (blockIndex 160), mark97, mark160, template500, [
       (EN.Certificate.SharedKeys.v31418, maskMove450), (EN.Certificate.SharedKeys.v31781,
       maskMove1086)]⟩,
     ⟨(blockIndex 97), (blockIndex 161), mark97, mark161, template500, [
       (EN.Certificate.SharedKeys.v31419, maskMove450), (EN.Certificate.SharedKeys.v31782,
       maskMove1086)]⟩,
     ⟨(blockIndex 97), (blockIndex 162), mark97, mark162, template500, [
       (EN.Certificate.SharedKeys.v31420, maskMove450), (EN.Certificate.SharedKeys.v31783,
       maskMove1086)]⟩,
     ⟨(blockIndex 97), (blockIndex 163), mark97, mark163, template500, [
       (EN.Certificate.SharedKeys.v31408, maskMove450), (EN.Certificate.SharedKeys.v31770,
       maskMove1086)]⟩,
     ⟨(blockIndex 97), (blockIndex 164), mark97, mark164, template500, [
       (EN.Certificate.SharedKeys.v31427, maskMove450), (EN.Certificate.SharedKeys.v31791,
       maskMove1086)]⟩,
     ⟨(blockIndex 97), (blockIndex 165), mark97, mark165, template500, [
       (EN.Certificate.SharedKeys.v31421, maskMove450), (EN.Certificate.SharedKeys.v31785,
       maskMove1086)]⟩,
     ⟨(blockIndex 97), (blockIndex 166), mark97, mark166, template500, [
       (EN.Certificate.SharedKeys.v31422, maskMove450), (EN.Certificate.SharedKeys.v31786,
       maskMove1086)]⟩,
     ⟨(blockIndex 97), (blockIndex 167), mark97, mark167, template500, [
       (EN.Certificate.SharedKeys.v31423, maskMove450), (EN.Certificate.SharedKeys.v31787,
       maskMove1086)]⟩,
     ⟨(blockIndex 97), (blockIndex 168), mark97, mark168, template501, [
       (EN.Certificate.SharedKeys.v32128, maskMove584), (EN.Certificate.SharedKeys.v32587,
       maskMove1267)]⟩,
     ⟨(blockIndex 97), (blockIndex 169), mark97, mark169, template501, [
       (EN.Certificate.SharedKeys.v32129, maskMove584), (EN.Certificate.SharedKeys.v32588,
       maskMove1267)]⟩,
     ⟨(blockIndex 97), (blockIndex 170), mark97, mark170, template501, [
       (EN.Certificate.SharedKeys.v32130, maskMove584), (EN.Certificate.SharedKeys.v32589,
       maskMove1267)]⟩,
     ⟨(blockIndex 97), (blockIndex 171), mark97, mark171, template501, [
       (EN.Certificate.SharedKeys.v32136, maskMove584), (EN.Certificate.SharedKeys.v32596,
       maskMove1267)]⟩,
     ⟨(blockIndex 97), (blockIndex 172), mark97, mark172, template501, [
       (EN.Certificate.SharedKeys.v32131, maskMove584), (EN.Certificate.SharedKeys.v32591,
       maskMove1267)]⟩] (by checked_rfl)

end Representatives11808

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11840


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 173), mark97, mark173, template501, [
      (EN.Certificate.SharedKeys.v32132, maskMove584), (EN.Certificate.SharedKeys.v32592,
      maskMove1267)]⟩,
     ⟨(blockIndex 97), (blockIndex 174), mark97, mark174, template502, [
       (EN.Certificate.SharedKeys.v32165, maskMove587), (EN.Certificate.SharedKeys.v32653,
       maskMove1269)]⟩,
     ⟨(blockIndex 97), (blockIndex 175), mark97, mark175, template502, [
       (EN.Certificate.SharedKeys.v32166, maskMove587), (EN.Certificate.SharedKeys.v32654,
       maskMove1269)]⟩,
     ⟨(blockIndex 97), (blockIndex 176), mark97, mark176, template502, [
       (EN.Certificate.SharedKeys.v32167, maskMove587), (EN.Certificate.SharedKeys.v32655,
       maskMove1269)]⟩,
     ⟨(blockIndex 97), (blockIndex 177), mark97, mark177, template502, [
       (EN.Certificate.SharedKeys.v32156, maskMove587), (EN.Certificate.SharedKeys.v32643,
       maskMove1269)]⟩,
     ⟨(blockIndex 97), (blockIndex 178), mark97, mark178, template502, [
       (EN.Certificate.SharedKeys.v32173, maskMove587), (EN.Certificate.SharedKeys.v32662,
       maskMove1269)]⟩,
     ⟨(blockIndex 97), (blockIndex 179), mark97, mark179, template502, [
       (EN.Certificate.SharedKeys.v32168, maskMove587), (EN.Certificate.SharedKeys.v32657,
       maskMove1269)]⟩,
     ⟨(blockIndex 97), (blockIndex 180), mark97, mark180, template502, [
       (EN.Certificate.SharedKeys.v32169, maskMove587), (EN.Certificate.SharedKeys.v32658,
       maskMove1269)]⟩,
     ⟨(blockIndex 97), (blockIndex 181), mark97, mark181, template503, [
       (EN.Certificate.SharedKeys.v33085, maskMove599), (EN.Certificate.SharedKeys.v33199,
       maskMove1277)]⟩,
     ⟨(blockIndex 97), (blockIndex 182), mark97, mark182, template503, [
       (EN.Certificate.SharedKeys.v33086, maskMove599), (EN.Certificate.SharedKeys.v33200,
       maskMove1277)]⟩,
     ⟨(blockIndex 97), (blockIndex 183), mark97, mark183, template503, [
       (EN.Certificate.SharedKeys.v33087, maskMove599), (EN.Certificate.SharedKeys.v33201,
       maskMove1277)]⟩,
     ⟨(blockIndex 97), (blockIndex 184), mark97, mark184, template503, [
       (EN.Certificate.SharedKeys.v33094, maskMove599), (EN.Certificate.SharedKeys.v33205,
       maskMove1277)]⟩,
     ⟨(blockIndex 97), (blockIndex 185), mark97, mark185, template503, [
       (EN.Certificate.SharedKeys.v33088, maskMove599), (EN.Certificate.SharedKeys.v33175,
       maskMove1277)]⟩,
     ⟨(blockIndex 97), (blockIndex 186), mark97, mark186, template503, [
       (EN.Certificate.SharedKeys.v33089, maskMove599), (EN.Certificate.SharedKeys.v33184,
       maskMove1277)]⟩,
     ⟨(blockIndex 97), (blockIndex 187), mark97, mark187, template503, [
       (EN.Certificate.SharedKeys.v33090, maskMove599), (EN.Certificate.SharedKeys.v33192,
       maskMove1277)]⟩,
     ⟨(blockIndex 97), (blockIndex 188), mark97, mark188, template504, [
       (EN.Certificate.SharedKeys.v33127, maskMove602), (EN.Certificate.SharedKeys.v33277,
       maskMove1280)]⟩,
     ⟨(blockIndex 97), (blockIndex 189), mark97, mark189, template504, [
       (EN.Certificate.SharedKeys.v33128, maskMove602), (EN.Certificate.SharedKeys.v33278,
       maskMove1280)]⟩,
     ⟨(blockIndex 97), (blockIndex 190), mark97, mark190, template504, [
       (EN.Certificate.SharedKeys.v33129, maskMove602), (EN.Certificate.SharedKeys.v33279,
       maskMove1280)]⟩,
     ⟨(blockIndex 97), (blockIndex 191), mark97, mark191, template504, [
       (EN.Certificate.SharedKeys.v33120, maskMove602), (EN.Certificate.SharedKeys.v33232,
       maskMove1280)]⟩,
     ⟨(blockIndex 97), (blockIndex 192), mark97, mark192, template504, [
       (EN.Certificate.SharedKeys.v33136, maskMove602), (EN.Certificate.SharedKeys.v33283,
       maskMove1280)]⟩,
     ⟨(blockIndex 97), (blockIndex 193), mark97, mark193, template504, [
       (EN.Certificate.SharedKeys.v33130, maskMove602), (EN.Certificate.SharedKeys.v33253,
       maskMove1280)]⟩,
     ⟨(blockIndex 97), (blockIndex 194), mark97, mark194, template504, [
       (EN.Certificate.SharedKeys.v33131, maskMove602), (EN.Certificate.SharedKeys.v33262,
       maskMove1280)]⟩,
     ⟨(blockIndex 97), (blockIndex 195), mark97, mark195, template504, [
       (EN.Certificate.SharedKeys.v33132, maskMove602), (EN.Certificate.SharedKeys.v33270,
       maskMove1280)]⟩,
     ⟨(blockIndex 97), (blockIndex 196), mark97, mark196, template505, [
       (EN.Certificate.SharedKeys.v33305, maskMove633), (EN.Certificate.SharedKeys.v33412,
       maskMove1313)]⟩,
     ⟨(blockIndex 97), (blockIndex 197), mark97, mark197, template505, [
       (EN.Certificate.SharedKeys.v33306, maskMove633), (EN.Certificate.SharedKeys.v33413,
       maskMove1313)]⟩,
     ⟨(blockIndex 97), (blockIndex 198), mark97, mark198, template505, [
       (EN.Certificate.SharedKeys.v33307, maskMove633), (EN.Certificate.SharedKeys.v33414,
       maskMove1313)]⟩,
     ⟨(blockIndex 97), (blockIndex 199), mark97, mark199, template505, [
       (EN.Certificate.SharedKeys.v33314, maskMove633), (EN.Certificate.SharedKeys.v33418,
       maskMove1313)]⟩,
     ⟨(blockIndex 97), (blockIndex 200), mark97, mark200, template505, [
       (EN.Certificate.SharedKeys.v33308, maskMove633), (EN.Certificate.SharedKeys.v33388,
       maskMove1313)]⟩,
     ⟨(blockIndex 97), (blockIndex 201), mark97, mark201, template505, [
       (EN.Certificate.SharedKeys.v33309, maskMove633), (EN.Certificate.SharedKeys.v33397,
       maskMove1313)]⟩,
     ⟨(blockIndex 97), (blockIndex 202), mark97, mark202, template505, [
       (EN.Certificate.SharedKeys.v33310, maskMove633), (EN.Certificate.SharedKeys.v33405,
       maskMove1313)]⟩,
     ⟨(blockIndex 97), (blockIndex 203), mark97, mark203, template506, [
       (EN.Certificate.SharedKeys.v33343, maskMove636), (EN.Certificate.SharedKeys.v33490,
       maskMove1316)]⟩,
     ⟨(blockIndex 97), (blockIndex 204), mark97, mark204, template506, [
       (EN.Certificate.SharedKeys.v33344, maskMove636), (EN.Certificate.SharedKeys.v33491,
       maskMove1316)]⟩] (by checked_rfl)

end Representatives11840

namespace Representatives11872


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 97), (blockIndex 205), mark97, mark205, template506, [
      (EN.Certificate.SharedKeys.v33345, maskMove636), (EN.Certificate.SharedKeys.v33492,
      maskMove1316)]⟩,
     ⟨(blockIndex 97), (blockIndex 206), mark97, mark206, template506, [
       (EN.Certificate.SharedKeys.v33337, maskMove636), (EN.Certificate.SharedKeys.v33445,
       maskMove1316)]⟩,
     ⟨(blockIndex 97), (blockIndex 207), mark97, mark207, template506, [
       (EN.Certificate.SharedKeys.v33352, maskMove636), (EN.Certificate.SharedKeys.v33496,
       maskMove1316)]⟩,
     ⟨(blockIndex 97), (blockIndex 208), mark97, mark208, template506, [
       (EN.Certificate.SharedKeys.v33346, maskMove636), (EN.Certificate.SharedKeys.v33466,
       maskMove1316)]⟩,
     ⟨(blockIndex 97), (blockIndex 209), mark97, mark209, template506, [
       (EN.Certificate.SharedKeys.v33347, maskMove636), (EN.Certificate.SharedKeys.v33475,
       maskMove1316)]⟩,
     ⟨(blockIndex 97), (blockIndex 210), mark97, mark210, template506, [
       (EN.Certificate.SharedKeys.v33348, maskMove636), (EN.Certificate.SharedKeys.v33483,
       maskMove1316)]⟩,
     ⟨(blockIndex 97), (blockIndex 211), mark97, mark211, template507, [
       (EN.Certificate.SharedKeys.v33556, maskMove645), (EN.Certificate.SharedKeys.v33712,
       maskMove1325)]⟩,
     ⟨(blockIndex 97), (blockIndex 212), mark97, mark212, template507, [
       (EN.Certificate.SharedKeys.v33557, maskMove645), (EN.Certificate.SharedKeys.v33713,
       maskMove1325)]⟩,
     ⟨(blockIndex 97), (blockIndex 213), mark97, mark213, template507, [
       (EN.Certificate.SharedKeys.v33558, maskMove645), (EN.Certificate.SharedKeys.v33714,
       maskMove1325)]⟩,
     ⟨(blockIndex 97), (blockIndex 214), mark97, mark214, template507, [
       (EN.Certificate.SharedKeys.v33562, maskMove645), (EN.Certificate.SharedKeys.v33718,
       maskMove1325)]⟩,
     ⟨(blockIndex 97), (blockIndex 215), mark97, mark215, template507, [
       (EN.Certificate.SharedKeys.v33522, maskMove645), (EN.Certificate.SharedKeys.v33678,
       maskMove1325)]⟩,
     ⟨(blockIndex 97), (blockIndex 216), mark97, mark216, template507, [
       (EN.Certificate.SharedKeys.v33532, maskMove645), (EN.Certificate.SharedKeys.v33688,
       maskMove1325)]⟩,
     ⟨(blockIndex 97), (blockIndex 217), mark97, mark217, template507, [
       (EN.Certificate.SharedKeys.v33541, maskMove645), (EN.Certificate.SharedKeys.v33697,
       maskMove1325)]⟩,
     ⟨(blockIndex 97), (blockIndex 218), mark97, mark218, template507, [
       (EN.Certificate.SharedKeys.v33549, maskMove645), (EN.Certificate.SharedKeys.v33705,
       maskMove1325)]⟩,
     ⟨(blockIndex 97), (blockIndex 219), mark97, mark219, template508, [
       (EN.Certificate.SharedKeys.v33634, maskMove647), (EN.Certificate.SharedKeys.v33803,
       maskMove1327)]⟩,
     ⟨(blockIndex 97), (blockIndex 220), mark97, mark220, template508, [
       (EN.Certificate.SharedKeys.v33635, maskMove647), (EN.Certificate.SharedKeys.v33804,
       maskMove1327)]⟩,
     ⟨(blockIndex 97), (blockIndex 221), mark97, mark221, template508, [
       (EN.Certificate.SharedKeys.v33636, maskMove647), (EN.Certificate.SharedKeys.v33805,
       maskMove1327)]⟩,
     ⟨(blockIndex 97), (blockIndex 222), mark97, mark222, template508, [
       (EN.Certificate.SharedKeys.v33589, maskMove647), (EN.Certificate.SharedKeys.v33746,
       maskMove1327)]⟩,
     ⟨(blockIndex 97), (blockIndex 223), mark97, mark223, template508, [
       (EN.Certificate.SharedKeys.v33640, maskMove647), (EN.Certificate.SharedKeys.v33809,
       maskMove1327)]⟩,
     ⟨(blockIndex 97), (blockIndex 224), mark97, mark224, template508, [
       (EN.Certificate.SharedKeys.v33600, maskMove647), (EN.Certificate.SharedKeys.v33769,
       maskMove1327)]⟩,
     ⟨(blockIndex 97), (blockIndex 225), mark97, mark225, template508, [
       (EN.Certificate.SharedKeys.v33610, maskMove647), (EN.Certificate.SharedKeys.v33779,
       maskMove1327)]⟩,
     ⟨(blockIndex 97), (blockIndex 226), mark97, mark226, template508, [
       (EN.Certificate.SharedKeys.v33619, maskMove647), (EN.Certificate.SharedKeys.v33788,
       maskMove1327)]⟩,
     ⟨(blockIndex 97), (blockIndex 227), mark97, mark227, template508, [
       (EN.Certificate.SharedKeys.v33627, maskMove647), (EN.Certificate.SharedKeys.v33796,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 98), mark98, mark98, template497, [
       (EN.Certificate.SharedKeys.v30492, maskMove307), (EN.Certificate.SharedKeys.v30983,
       maskMove961)]⟩,
     ⟨(blockIndex 98), (blockIndex 99), mark98, mark99, template497, [
       (EN.Certificate.SharedKeys.v30493, maskMove307), (EN.Certificate.SharedKeys.v30984,
       maskMove961)]⟩,
     ⟨(blockIndex 98), (blockIndex 100), mark98, mark100, template497, [
       (EN.Certificate.SharedKeys.v30497, maskMove307), (EN.Certificate.SharedKeys.v30989,
       maskMove961)]⟩,
     ⟨(blockIndex 98), (blockIndex 101), mark98, mark101, template497, [
       (EN.Certificate.SharedKeys.v30494, maskMove308), (EN.Certificate.SharedKeys.v30986,
       maskMove962)]⟩,
     ⟨(blockIndex 98), (blockIndex 102), mark98, mark102, template497, [
       (EN.Certificate.SharedKeys.v30495, maskMove308), (EN.Certificate.SharedKeys.v30987,
       maskMove962)]⟩,
     ⟨(blockIndex 98), (blockIndex 103), mark98, mark103, template497, [
       (EN.Certificate.SharedKeys.v30496, maskMove308), (EN.Certificate.SharedKeys.v30988,
       maskMove962)]⟩,
     ⟨(blockIndex 98), (blockIndex 104), mark98, mark104, template498, [
       (EN.Certificate.SharedKeys.v30531, maskMove309), (EN.Certificate.SharedKeys.v31030,
       maskMove963)]⟩,
     ⟨(blockIndex 98), (blockIndex 105), mark98, mark105, template498, [
       (EN.Certificate.SharedKeys.v30540, maskMove309), (EN.Certificate.SharedKeys.v31040,
       maskMove963)]⟩,
     ⟨(blockIndex 98), (blockIndex 106), mark98, mark106, template498, [
       (EN.Certificate.SharedKeys.v30541, maskMove309), (EN.Certificate.SharedKeys.v31041,
       maskMove963)]⟩] (by checked_rfl)

end Representatives11872

end EN.Certificate.ReplayFlagActions.Block313
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11904


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 107), mark98, mark107, template498, [
      (EN.Certificate.SharedKeys.v30521, maskMove309), (EN.Certificate.SharedKeys.v31019,
      maskMove963)]⟩,
     ⟨(blockIndex 98), (blockIndex 108), mark98, mark108, template498, [
       (EN.Certificate.SharedKeys.v30548, maskMove309), (EN.Certificate.SharedKeys.v31049,
       maskMove963)]⟩,
     ⟨(blockIndex 98), (blockIndex 109), mark98, mark109, template498, [
       (EN.Certificate.SharedKeys.v30542, maskMove309), (EN.Certificate.SharedKeys.v31043,
       maskMove963)]⟩,
     ⟨(blockIndex 98), (blockIndex 110), mark98, mark110, template498, [
       (EN.Certificate.SharedKeys.v30543, maskMove309), (EN.Certificate.SharedKeys.v31044,
       maskMove963)]⟩,
     ⟨(blockIndex 98), (blockIndex 111), mark98, mark111, template498, [
       (EN.Certificate.SharedKeys.v30544, maskMove309), (EN.Certificate.SharedKeys.v31045,
       maskMove963)]⟩,
     ⟨(blockIndex 98), (blockIndex 154), mark98, mark154, template499, [
       (EN.Certificate.SharedKeys.v31382, maskMove448), (EN.Certificate.SharedKeys.v31738,
       maskMove1084)]⟩,
     ⟨(blockIndex 98), (blockIndex 155), mark98, mark155, template499, [
       (EN.Certificate.SharedKeys.v31383, maskMove449), (EN.Certificate.SharedKeys.v31739,
       maskMove1085)]⟩,
     ⟨(blockIndex 98), (blockIndex 156), mark98, mark156, template499, [
       (EN.Certificate.SharedKeys.v31390, maskMove448), (EN.Certificate.SharedKeys.v31747,
       maskMove1084)]⟩,
     ⟨(blockIndex 98), (blockIndex 157), mark98, mark157, template499, [
       (EN.Certificate.SharedKeys.v31384, maskMove448), (EN.Certificate.SharedKeys.v31741,
       maskMove1084)]⟩,
     ⟨(blockIndex 98), (blockIndex 158), mark98, mark158, template499, [
       (EN.Certificate.SharedKeys.v31385, maskMove448), (EN.Certificate.SharedKeys.v31742,
       maskMove1084)]⟩,
     ⟨(blockIndex 98), (blockIndex 159), mark98, mark159, template499, [
       (EN.Certificate.SharedKeys.v31386, maskMove448), (EN.Certificate.SharedKeys.v31743,
       maskMove1084)]⟩,
     ⟨(blockIndex 98), (blockIndex 160), mark98, mark160, template500, [
       (EN.Certificate.SharedKeys.v31419, maskMove450), (EN.Certificate.SharedKeys.v31782,
       maskMove1086)]⟩,
     ⟨(blockIndex 98), (blockIndex 161), mark98, mark161, template500, [
       (EN.Certificate.SharedKeys.v31428, maskMove450), (EN.Certificate.SharedKeys.v31792,
       maskMove1086)]⟩,
     ⟨(blockIndex 98), (blockIndex 162), mark98, mark162, template500, [
       (EN.Certificate.SharedKeys.v31429, maskMove450), (EN.Certificate.SharedKeys.v31793,
       maskMove1086)]⟩,
     ⟨(blockIndex 98), (blockIndex 163), mark98, mark163, template500, [
       (EN.Certificate.SharedKeys.v31409, maskMove450), (EN.Certificate.SharedKeys.v31771,
       maskMove1086)]⟩,
     ⟨(blockIndex 98), (blockIndex 164), mark98, mark164, template500, [
       (EN.Certificate.SharedKeys.v31436, maskMove450), (EN.Certificate.SharedKeys.v31801,
       maskMove1086)]⟩,
     ⟨(blockIndex 98), (blockIndex 165), mark98, mark165, template500, [
       (EN.Certificate.SharedKeys.v31430, maskMove450), (EN.Certificate.SharedKeys.v31795,
       maskMove1086)]⟩,
     ⟨(blockIndex 98), (blockIndex 166), mark98, mark166, template500, [
       (EN.Certificate.SharedKeys.v31431, maskMove450), (EN.Certificate.SharedKeys.v31796,
       maskMove1086)]⟩,
     ⟨(blockIndex 98), (blockIndex 167), mark98, mark167, template500, [
       (EN.Certificate.SharedKeys.v31432, maskMove450), (EN.Certificate.SharedKeys.v31797,
       maskMove1086)]⟩,
     ⟨(blockIndex 98), (blockIndex 168), mark98, mark168, template501, [
       (EN.Certificate.SharedKeys.v32129, maskMove584), (EN.Certificate.SharedKeys.v32588,
       maskMove1267)]⟩,
     ⟨(blockIndex 98), (blockIndex 169), mark98, mark169, template501, [
       (EN.Certificate.SharedKeys.v32137, maskMove585), (EN.Certificate.SharedKeys.v32597,
       maskMove1267)]⟩,
     ⟨(blockIndex 98), (blockIndex 170), mark98, mark170, template501, [
       (EN.Certificate.SharedKeys.v32138, maskMove584), (EN.Certificate.SharedKeys.v32598,
       maskMove1267)]⟩,
     ⟨(blockIndex 98), (blockIndex 171), mark98, mark171, template501, [
       (EN.Certificate.SharedKeys.v32141, maskMove585), (EN.Certificate.SharedKeys.v32605,
       maskMove1267)]⟩,
     ⟨(blockIndex 98), (blockIndex 172), mark98, mark172, template501, [
       (EN.Certificate.SharedKeys.v32138, maskMove585), (EN.Certificate.SharedKeys.v32600,
       maskMove1267)]⟩,
     ⟨(blockIndex 98), (blockIndex 173), mark98, mark173, template501, [
       (EN.Certificate.SharedKeys.v32139, maskMove585), (EN.Certificate.SharedKeys.v32601,
       maskMove1267)]⟩,
     ⟨(blockIndex 98), (blockIndex 174), mark98, mark174, template502, [
       (EN.Certificate.SharedKeys.v32166, maskMove587), (EN.Certificate.SharedKeys.v32654,
       maskMove1269)]⟩,
     ⟨(blockIndex 98), (blockIndex 175), mark98, mark175, template502, [
       (EN.Certificate.SharedKeys.v32174, maskMove587), (EN.Certificate.SharedKeys.v32663,
       maskMove1269)]⟩,
     ⟨(blockIndex 98), (blockIndex 176), mark98, mark176, template502, [
       (EN.Certificate.SharedKeys.v32175, maskMove587), (EN.Certificate.SharedKeys.v32664,
       maskMove1269)]⟩,
     ⟨(blockIndex 98), (blockIndex 177), mark98, mark177, template502, [
       (EN.Certificate.SharedKeys.v32157, maskMove587), (EN.Certificate.SharedKeys.v32644,
       maskMove1269)]⟩,
     ⟨(blockIndex 98), (blockIndex 178), mark98, mark178, template502, [
       (EN.Certificate.SharedKeys.v32181, maskMove587), (EN.Certificate.SharedKeys.v32671,
       maskMove1269)]⟩,
     ⟨(blockIndex 98), (blockIndex 179), mark98, mark179, template502, [
       (EN.Certificate.SharedKeys.v32176, maskMove587), (EN.Certificate.SharedKeys.v32666,
       maskMove1269)]⟩,
     ⟨(blockIndex 98), (blockIndex 180), mark98, mark180, template502, [
       (EN.Certificate.SharedKeys.v32177, maskMove587), (EN.Certificate.SharedKeys.v32667,
       maskMove1269)]⟩] (by checked_rfl)

end Representatives11904

namespace Representatives11936


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 181), mark98, mark181, template503, [
      (EN.Certificate.SharedKeys.v33086, maskMove599), (EN.Certificate.SharedKeys.v33200,
      maskMove1277)]⟩,
     ⟨(blockIndex 98), (blockIndex 182), mark98, mark182, template503, [
       (EN.Certificate.SharedKeys.v33095, maskMove599), (EN.Certificate.SharedKeys.v33206,
       maskMove1277)]⟩,
     ⟨(blockIndex 98), (blockIndex 183), mark98, mark183, template503, [
       (EN.Certificate.SharedKeys.v33096, maskMove599), (EN.Certificate.SharedKeys.v33207,
       maskMove1277)]⟩,
     ⟨(blockIndex 98), (blockIndex 184), mark98, mark184, template503, [
       (EN.Certificate.SharedKeys.v33102, maskMove599), (EN.Certificate.SharedKeys.v33211,
       maskMove1277)]⟩,
     ⟨(blockIndex 98), (blockIndex 185), mark98, mark185, template503, [
       (EN.Certificate.SharedKeys.v33089, maskMove600), (EN.Certificate.SharedKeys.v33176,
       maskMove1277)]⟩,
     ⟨(blockIndex 98), (blockIndex 186), mark98, mark186, template503, [
       (EN.Certificate.SharedKeys.v33097, maskMove599), (EN.Certificate.SharedKeys.v33185,
       maskMove1277)]⟩,
     ⟨(blockIndex 98), (blockIndex 187), mark98, mark187, template503, [
       (EN.Certificate.SharedKeys.v33098, maskMove599), (EN.Certificate.SharedKeys.v33193,
       maskMove1277)]⟩,
     ⟨(blockIndex 98), (blockIndex 188), mark98, mark188, template504, [
       (EN.Certificate.SharedKeys.v33128, maskMove602), (EN.Certificate.SharedKeys.v33278,
       maskMove1280)]⟩,
     ⟨(blockIndex 98), (blockIndex 189), mark98, mark189, template504, [
       (EN.Certificate.SharedKeys.v33137, maskMove602), (EN.Certificate.SharedKeys.v33284,
       maskMove1280)]⟩,
     ⟨(blockIndex 98), (blockIndex 190), mark98, mark190, template504, [
       (EN.Certificate.SharedKeys.v33138, maskMove602), (EN.Certificate.SharedKeys.v33285,
       maskMove1280)]⟩,
     ⟨(blockIndex 98), (blockIndex 191), mark98, mark191, template504, [
       (EN.Certificate.SharedKeys.v33121, maskMove602), (EN.Certificate.SharedKeys.v33233,
       maskMove1280)]⟩,
     ⟨(blockIndex 98), (blockIndex 192), mark98, mark192, template504, [
       (EN.Certificate.SharedKeys.v33144, maskMove602), (EN.Certificate.SharedKeys.v33289,
       maskMove1280)]⟩,
     ⟨(blockIndex 98), (blockIndex 193), mark98, mark193, template504, [
       (EN.Certificate.SharedKeys.v33131, maskMove603), (EN.Certificate.SharedKeys.v33254,
       maskMove1280)]⟩,
     ⟨(blockIndex 98), (blockIndex 194), mark98, mark194, template504, [
       (EN.Certificate.SharedKeys.v33139, maskMove602), (EN.Certificate.SharedKeys.v33263,
       maskMove1280)]⟩,
     ⟨(blockIndex 98), (blockIndex 195), mark98, mark195, template504, [
       (EN.Certificate.SharedKeys.v33140, maskMove602), (EN.Certificate.SharedKeys.v33271,
       maskMove1280)]⟩,
     ⟨(blockIndex 98), (blockIndex 196), mark98, mark196, template505, [
       (EN.Certificate.SharedKeys.v33306, maskMove633), (EN.Certificate.SharedKeys.v33413,
       maskMove1313)]⟩,
     ⟨(blockIndex 98), (blockIndex 197), mark98, mark197, template505, [
       (EN.Certificate.SharedKeys.v33315, maskMove633), (EN.Certificate.SharedKeys.v33419,
       maskMove1313)]⟩,
     ⟨(blockIndex 98), (blockIndex 198), mark98, mark198, template505, [
       (EN.Certificate.SharedKeys.v33316, maskMove633), (EN.Certificate.SharedKeys.v33420,
       maskMove1313)]⟩,
     ⟨(blockIndex 98), (blockIndex 199), mark98, mark199, template505, [
       (EN.Certificate.SharedKeys.v33322, maskMove633), (EN.Certificate.SharedKeys.v33424,
       maskMove1313)]⟩,
     ⟨(blockIndex 98), (blockIndex 200), mark98, mark200, template505, [
       (EN.Certificate.SharedKeys.v33309, maskMove634), (EN.Certificate.SharedKeys.v33389,
       maskMove1313)]⟩,
     ⟨(blockIndex 98), (blockIndex 201), mark98, mark201, template505, [
       (EN.Certificate.SharedKeys.v33317, maskMove633), (EN.Certificate.SharedKeys.v33398,
       maskMove1313)]⟩,
     ⟨(blockIndex 98), (blockIndex 202), mark98, mark202, template505, [
       (EN.Certificate.SharedKeys.v33318, maskMove633), (EN.Certificate.SharedKeys.v33406,
       maskMove1313)]⟩,
     ⟨(blockIndex 98), (blockIndex 203), mark98, mark203, template506, [
       (EN.Certificate.SharedKeys.v33344, maskMove636), (EN.Certificate.SharedKeys.v33491,
       maskMove1316)]⟩,
     ⟨(blockIndex 98), (blockIndex 204), mark98, mark204, template506, [
       (EN.Certificate.SharedKeys.v33353, maskMove636), (EN.Certificate.SharedKeys.v33497,
       maskMove1316)]⟩,
     ⟨(blockIndex 98), (blockIndex 205), mark98, mark205, template506, [
       (EN.Certificate.SharedKeys.v33354, maskMove636), (EN.Certificate.SharedKeys.v33498,
       maskMove1316)]⟩,
     ⟨(blockIndex 98), (blockIndex 206), mark98, mark206, template506, [
       (EN.Certificate.SharedKeys.v33338, maskMove636), (EN.Certificate.SharedKeys.v33446,
       maskMove1316)]⟩,
     ⟨(blockIndex 98), (blockIndex 207), mark98, mark207, template506, [
       (EN.Certificate.SharedKeys.v33360, maskMove636), (EN.Certificate.SharedKeys.v33502,
       maskMove1316)]⟩,
     ⟨(blockIndex 98), (blockIndex 208), mark98, mark208, template506, [
       (EN.Certificate.SharedKeys.v33347, maskMove637), (EN.Certificate.SharedKeys.v33467,
       maskMove1316)]⟩,
     ⟨(blockIndex 98), (blockIndex 209), mark98, mark209, template506, [
       (EN.Certificate.SharedKeys.v33355, maskMove636), (EN.Certificate.SharedKeys.v33476,
       maskMove1316)]⟩,
     ⟨(blockIndex 98), (blockIndex 210), mark98, mark210, template506, [
       (EN.Certificate.SharedKeys.v33356, maskMove636), (EN.Certificate.SharedKeys.v33484,
       maskMove1316)]⟩,
     ⟨(blockIndex 98), (blockIndex 211), mark98, mark211, template507, [
       (EN.Certificate.SharedKeys.v33557, maskMove645), (EN.Certificate.SharedKeys.v33713,
       maskMove1325)]⟩,
     ⟨(blockIndex 98), (blockIndex 212), mark98, mark212, template507, [
       (EN.Certificate.SharedKeys.v33563, maskMove645), (EN.Certificate.SharedKeys.v33719,
       maskMove1325)]⟩] (by checked_rfl)

end Representatives11936

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives11968


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 213), mark98, mark213, template507, [
      (EN.Certificate.SharedKeys.v33564, maskMove645), (EN.Certificate.SharedKeys.v33720,
      maskMove1325)]⟩,
     ⟨(blockIndex 98), (blockIndex 214), mark98, mark214, template507, [
       (EN.Certificate.SharedKeys.v33568, maskMove645), (EN.Certificate.SharedKeys.v33724,
       maskMove1325)]⟩,
     ⟨(blockIndex 98), (blockIndex 215), mark98, mark215, template507, [
       (EN.Certificate.SharedKeys.v33523, maskMove645), (EN.Certificate.SharedKeys.v33679,
       maskMove1325)]⟩,
     ⟨(blockIndex 98), (blockIndex 216), mark98, mark216, template507, [
       (EN.Certificate.SharedKeys.v33533, maskMove645), (EN.Certificate.SharedKeys.v33689,
       maskMove1325)]⟩,
     ⟨(blockIndex 98), (blockIndex 217), mark98, mark217, template507, [
       (EN.Certificate.SharedKeys.v33542, maskMove645), (EN.Certificate.SharedKeys.v33698,
       maskMove1325)]⟩,
     ⟨(blockIndex 98), (blockIndex 218), mark98, mark218, template507, [
       (EN.Certificate.SharedKeys.v33550, maskMove645), (EN.Certificate.SharedKeys.v33706,
       maskMove1325)]⟩,
     ⟨(blockIndex 98), (blockIndex 219), mark98, mark219, template508, [
       (EN.Certificate.SharedKeys.v33635, maskMove647), (EN.Certificate.SharedKeys.v33804,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 220), mark98, mark220, template508, [
       (EN.Certificate.SharedKeys.v33641, maskMove647), (EN.Certificate.SharedKeys.v33810,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 221), mark98, mark221, template508, [
       (EN.Certificate.SharedKeys.v33642, maskMove647), (EN.Certificate.SharedKeys.v33811,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 222), mark98, mark222, template508, [
       (EN.Certificate.SharedKeys.v33590, maskMove647), (EN.Certificate.SharedKeys.v33747,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 223), mark98, mark223, template508, [
       (EN.Certificate.SharedKeys.v33646, maskMove647), (EN.Certificate.SharedKeys.v33815,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 224), mark98, mark224, template508, [
       (EN.Certificate.SharedKeys.v33601, maskMove647), (EN.Certificate.SharedKeys.v33770,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 225), mark98, mark225, template508, [
       (EN.Certificate.SharedKeys.v33611, maskMove647), (EN.Certificate.SharedKeys.v33780,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 226), mark98, mark226, template508, [
       (EN.Certificate.SharedKeys.v33620, maskMove647), (EN.Certificate.SharedKeys.v33789,
       maskMove1327)]⟩,
     ⟨(blockIndex 98), (blockIndex 227), mark98, mark227, template508, [
       (EN.Certificate.SharedKeys.v33628, maskMove647), (EN.Certificate.SharedKeys.v33797,
       maskMove1327)]⟩,
     ⟨(blockIndex 99), (blockIndex 99), mark99, mark99, template497, [
       (EN.Certificate.SharedKeys.v30498, maskMove307), (EN.Certificate.SharedKeys.v30990,
       maskMove961)]⟩,
     ⟨(blockIndex 99), (blockIndex 100), mark99, mark100, template497, [
       (EN.Certificate.SharedKeys.v30502, maskMove307), (EN.Certificate.SharedKeys.v30995,
       maskMove961)]⟩,
     ⟨(blockIndex 99), (blockIndex 101), mark99, mark101, template497, [
       (EN.Certificate.SharedKeys.v30499, maskMove308), (EN.Certificate.SharedKeys.v30992,
       maskMove962)]⟩,
     ⟨(blockIndex 99), (blockIndex 102), mark99, mark102, template497, [
       (EN.Certificate.SharedKeys.v30500, maskMove308), (EN.Certificate.SharedKeys.v30993,
       maskMove962)]⟩,
     ⟨(blockIndex 99), (blockIndex 103), mark99, mark103, template497, [
       (EN.Certificate.SharedKeys.v30501, maskMove308), (EN.Certificate.SharedKeys.v30994,
       maskMove962)]⟩,
     ⟨(blockIndex 99), (blockIndex 104), mark99, mark104, template498, [
       (EN.Certificate.SharedKeys.v30532, maskMove309), (EN.Certificate.SharedKeys.v31031,
       maskMove963)]⟩,
     ⟨(blockIndex 99), (blockIndex 105), mark99, mark105, template498, [
       (EN.Certificate.SharedKeys.v30541, maskMove309), (EN.Certificate.SharedKeys.v31041,
       maskMove963)]⟩,
     ⟨(blockIndex 99), (blockIndex 106), mark99, mark106, template498, [
       (EN.Certificate.SharedKeys.v30549, maskMove309), (EN.Certificate.SharedKeys.v31050,
       maskMove963)]⟩,
     ⟨(blockIndex 99), (blockIndex 107), mark99, mark107, template498, [
       (EN.Certificate.SharedKeys.v30522, maskMove309), (EN.Certificate.SharedKeys.v31020,
       maskMove963)]⟩,
     ⟨(blockIndex 99), (blockIndex 108), mark99, mark108, template498, [
       (EN.Certificate.SharedKeys.v30556, maskMove309), (EN.Certificate.SharedKeys.v31058,
       maskMove963)]⟩,
     ⟨(blockIndex 99), (blockIndex 109), mark99, mark109, template498, [
       (EN.Certificate.SharedKeys.v30550, maskMove309), (EN.Certificate.SharedKeys.v31052,
       maskMove963)]⟩,
     ⟨(blockIndex 99), (blockIndex 110), mark99, mark110, template498, [
       (EN.Certificate.SharedKeys.v30551, maskMove309), (EN.Certificate.SharedKeys.v31053,
       maskMove963)]⟩,
     ⟨(blockIndex 99), (blockIndex 111), mark99, mark111, template498, [
       (EN.Certificate.SharedKeys.v30552, maskMove309), (EN.Certificate.SharedKeys.v31054,
       maskMove963)]⟩,
     ⟨(blockIndex 99), (blockIndex 154), mark99, mark154, template499, [
       (EN.Certificate.SharedKeys.v31383, maskMove449), (EN.Certificate.SharedKeys.v31739,
       maskMove1085)]⟩,
     ⟨(blockIndex 99), (blockIndex 156), mark99, mark156, template499, [
       (EN.Certificate.SharedKeys.v31390, maskMove449), (EN.Certificate.SharedKeys.v31747,
       maskMove1085)]⟩,
     ⟨(blockIndex 99), (blockIndex 157), mark99, mark157, template499, [
       (EN.Certificate.SharedKeys.v31387, maskMove449), (EN.Certificate.SharedKeys.v31744,
       maskMove1085)]⟩,
     ⟨(blockIndex 99), (blockIndex 158), mark99, mark158, template499, [
       (EN.Certificate.SharedKeys.v31388, maskMove449), (EN.Certificate.SharedKeys.v31745,
       maskMove1085)]⟩] (by checked_rfl)

end Representatives11968

namespace Representatives12000


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 159), mark99, mark159, template499, [
      (EN.Certificate.SharedKeys.v31389, maskMove449), (EN.Certificate.SharedKeys.v31746,
      maskMove1085)]⟩,
     ⟨(blockIndex 99), (blockIndex 160), mark99, mark160, template500, [
       (EN.Certificate.SharedKeys.v31420, maskMove450), (EN.Certificate.SharedKeys.v31783,
       maskMove1086)]⟩,
     ⟨(blockIndex 99), (blockIndex 161), mark99, mark161, template500, [
       (EN.Certificate.SharedKeys.v31429, maskMove450), (EN.Certificate.SharedKeys.v31793,
       maskMove1086)]⟩,
     ⟨(blockIndex 99), (blockIndex 162), mark99, mark162, template500, [
       (EN.Certificate.SharedKeys.v31437, maskMove450), (EN.Certificate.SharedKeys.v31802,
       maskMove1086)]⟩,
     ⟨(blockIndex 99), (blockIndex 163), mark99, mark163, template500, [
       (EN.Certificate.SharedKeys.v31410, maskMove450), (EN.Certificate.SharedKeys.v31772,
       maskMove1086)]⟩,
     ⟨(blockIndex 99), (blockIndex 164), mark99, mark164, template500, [
       (EN.Certificate.SharedKeys.v31444, maskMove450), (EN.Certificate.SharedKeys.v31810,
       maskMove1086)]⟩,
     ⟨(blockIndex 99), (blockIndex 165), mark99, mark165, template500, [
       (EN.Certificate.SharedKeys.v31438, maskMove450), (EN.Certificate.SharedKeys.v31804,
       maskMove1086)]⟩,
     ⟨(blockIndex 99), (blockIndex 166), mark99, mark166, template500, [
       (EN.Certificate.SharedKeys.v31439, maskMove450), (EN.Certificate.SharedKeys.v31805,
       maskMove1086)]⟩,
     ⟨(blockIndex 99), (blockIndex 167), mark99, mark167, template500, [
       (EN.Certificate.SharedKeys.v31440, maskMove450), (EN.Certificate.SharedKeys.v31806,
       maskMove1086)]⟩,
     ⟨(blockIndex 99), (blockIndex 168), mark99, mark168, template501, [
       (EN.Certificate.SharedKeys.v32130, maskMove584), (EN.Certificate.SharedKeys.v32589,
       maskMove1267)]⟩,
     ⟨(blockIndex 99), (blockIndex 169), mark99, mark169, template501, [
       (EN.Certificate.SharedKeys.v32138, maskMove584), (EN.Certificate.SharedKeys.v32598,
       maskMove1267)]⟩,
     ⟨(blockIndex 99), (blockIndex 170), mark99, mark170, template501, [
       (EN.Certificate.SharedKeys.v32142, maskMove584), (EN.Certificate.SharedKeys.v32606,
       maskMove1267)]⟩,
     ⟨(blockIndex 99), (blockIndex 171), mark99, mark171, template501, [
       (EN.Certificate.SharedKeys.v32147, maskMove584), (EN.Certificate.SharedKeys.v32613,
       maskMove1267)]⟩,
     ⟨(blockIndex 99), (blockIndex 172), mark99, mark172, template501, [
       (EN.Certificate.SharedKeys.v32143, maskMove585), (EN.Certificate.SharedKeys.v32608,
       maskMove1267)]⟩,
     ⟨(blockIndex 99), (blockIndex 173), mark99, mark173, template501, [
       (EN.Certificate.SharedKeys.v32144, maskMove584), (EN.Certificate.SharedKeys.v32609,
       maskMove1267)]⟩,
     ⟨(blockIndex 99), (blockIndex 174), mark99, mark174, template502, [
       (EN.Certificate.SharedKeys.v32167, maskMove587), (EN.Certificate.SharedKeys.v32655,
       maskMove1269)]⟩,
     ⟨(blockIndex 99), (blockIndex 175), mark99, mark175, template502, [
       (EN.Certificate.SharedKeys.v32175, maskMove587), (EN.Certificate.SharedKeys.v32664,
       maskMove1269)]⟩,
     ⟨(blockIndex 99), (blockIndex 176), mark99, mark176, template502, [
       (EN.Certificate.SharedKeys.v32182, maskMove587), (EN.Certificate.SharedKeys.v32672,
       maskMove1269)]⟩,
     ⟨(blockIndex 99), (blockIndex 177), mark99, mark177, template502, [
       (EN.Certificate.SharedKeys.v32158, maskMove587), (EN.Certificate.SharedKeys.v32645,
       maskMove1269)]⟩,
     ⟨(blockIndex 99), (blockIndex 178), mark99, mark178, template502, [
       (EN.Certificate.SharedKeys.v32188, maskMove587), (EN.Certificate.SharedKeys.v32679,
       maskMove1269)]⟩,
     ⟨(blockIndex 99), (blockIndex 179), mark99, mark179, template502, [
       (EN.Certificate.SharedKeys.v32183, maskMove587), (EN.Certificate.SharedKeys.v32674,
       maskMove1269)]⟩,
     ⟨(blockIndex 99), (blockIndex 180), mark99, mark180, template502, [
       (EN.Certificate.SharedKeys.v32184, maskMove587), (EN.Certificate.SharedKeys.v32675,
       maskMove1269)]⟩,
     ⟨(blockIndex 99), (blockIndex 181), mark99, mark181, template503, [
       (EN.Certificate.SharedKeys.v33087, maskMove599), (EN.Certificate.SharedKeys.v33201,
       maskMove1277)]⟩,
     ⟨(blockIndex 99), (blockIndex 182), mark99, mark182, template503, [
       (EN.Certificate.SharedKeys.v33096, maskMove599), (EN.Certificate.SharedKeys.v33207,
       maskMove1277)]⟩,
     ⟨(blockIndex 99), (blockIndex 183), mark99, mark183, template503, [
       (EN.Certificate.SharedKeys.v33103, maskMove599), (EN.Certificate.SharedKeys.v33212,
       maskMove1277)]⟩,
     ⟨(blockIndex 99), (blockIndex 184), mark99, mark184, template503, [
       (EN.Certificate.SharedKeys.v33108, maskMove599), (EN.Certificate.SharedKeys.v33216,
       maskMove1277)]⟩,
     ⟨(blockIndex 99), (blockIndex 185), mark99, mark185, template503, [
       (EN.Certificate.SharedKeys.v33090, maskMove600), (EN.Certificate.SharedKeys.v33177,
       maskMove1277)]⟩,
     ⟨(blockIndex 99), (blockIndex 186), mark99, mark186, template503, [
       (EN.Certificate.SharedKeys.v33098, maskMove600), (EN.Certificate.SharedKeys.v33186,
       maskMove1277)]⟩,
     ⟨(blockIndex 99), (blockIndex 187), mark99, mark187, template503, [
       (EN.Certificate.SharedKeys.v33104, maskMove599), (EN.Certificate.SharedKeys.v33194,
       maskMove1277)]⟩,
     ⟨(blockIndex 99), (blockIndex 188), mark99, mark188, template504, [
       (EN.Certificate.SharedKeys.v33129, maskMove602), (EN.Certificate.SharedKeys.v33279,
       maskMove1280)]⟩,
     ⟨(blockIndex 99), (blockIndex 189), mark99, mark189, template504, [
       (EN.Certificate.SharedKeys.v33138, maskMove602), (EN.Certificate.SharedKeys.v33285,
       maskMove1280)]⟩,
     ⟨(blockIndex 99), (blockIndex 190), mark99, mark190, template504, [
       (EN.Certificate.SharedKeys.v33145, maskMove602), (EN.Certificate.SharedKeys.v33290,
       maskMove1280)]⟩] (by checked_rfl)

end Representatives12000

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives12032


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 191), mark99, mark191, template504, [
      (EN.Certificate.SharedKeys.v33122, maskMove602), (EN.Certificate.SharedKeys.v33234,
      maskMove1280)]⟩,
     ⟨(blockIndex 99), (blockIndex 192), mark99, mark192, template504, [
       (EN.Certificate.SharedKeys.v33150, maskMove602), (EN.Certificate.SharedKeys.v33294,
       maskMove1280)]⟩,
     ⟨(blockIndex 99), (blockIndex 193), mark99, mark193, template504, [
       (EN.Certificate.SharedKeys.v33132, maskMove603), (EN.Certificate.SharedKeys.v33255,
       maskMove1280)]⟩,
     ⟨(blockIndex 99), (blockIndex 194), mark99, mark194, template504, [
       (EN.Certificate.SharedKeys.v33140, maskMove603), (EN.Certificate.SharedKeys.v33264,
       maskMove1280)]⟩,
     ⟨(blockIndex 99), (blockIndex 195), mark99, mark195, template504, [
       (EN.Certificate.SharedKeys.v33146, maskMove602), (EN.Certificate.SharedKeys.v33272,
       maskMove1280)]⟩,
     ⟨(blockIndex 99), (blockIndex 196), mark99, mark196, template505, [
       (EN.Certificate.SharedKeys.v33307, maskMove633), (EN.Certificate.SharedKeys.v33414,
       maskMove1313)]⟩,
     ⟨(blockIndex 99), (blockIndex 197), mark99, mark197, template505, [
       (EN.Certificate.SharedKeys.v33316, maskMove633), (EN.Certificate.SharedKeys.v33420,
       maskMove1313)]⟩,
     ⟨(blockIndex 99), (blockIndex 198), mark99, mark198, template505, [
       (EN.Certificate.SharedKeys.v33323, maskMove633), (EN.Certificate.SharedKeys.v33425,
       maskMove1313)]⟩,
     ⟨(blockIndex 99), (blockIndex 199), mark99, mark199, template505, [
       (EN.Certificate.SharedKeys.v33328, maskMove633), (EN.Certificate.SharedKeys.v33429,
       maskMove1313)]⟩,
     ⟨(blockIndex 99), (blockIndex 200), mark99, mark200, template505, [
       (EN.Certificate.SharedKeys.v33310, maskMove634), (EN.Certificate.SharedKeys.v33390,
       maskMove1313)]⟩,
     ⟨(blockIndex 99), (blockIndex 201), mark99, mark201, template505, [
       (EN.Certificate.SharedKeys.v33318, maskMove634), (EN.Certificate.SharedKeys.v33399,
       maskMove1313)]⟩,
     ⟨(blockIndex 99), (blockIndex 202), mark99, mark202, template505, [
       (EN.Certificate.SharedKeys.v33324, maskMove633), (EN.Certificate.SharedKeys.v33407,
       maskMove1313)]⟩,
     ⟨(blockIndex 99), (blockIndex 203), mark99, mark203, template506, [
       (EN.Certificate.SharedKeys.v33345, maskMove636), (EN.Certificate.SharedKeys.v33492,
       maskMove1316)]⟩,
     ⟨(blockIndex 99), (blockIndex 204), mark99, mark204, template506, [
       (EN.Certificate.SharedKeys.v33354, maskMove636), (EN.Certificate.SharedKeys.v33498,
       maskMove1316)]⟩,
     ⟨(blockIndex 99), (blockIndex 205), mark99, mark205, template506, [
       (EN.Certificate.SharedKeys.v33361, maskMove636), (EN.Certificate.SharedKeys.v33503,
       maskMove1316)]⟩,
     ⟨(blockIndex 99), (blockIndex 206), mark99, mark206, template506, [
       (EN.Certificate.SharedKeys.v33339, maskMove636), (EN.Certificate.SharedKeys.v33447,
       maskMove1316)]⟩,
     ⟨(blockIndex 99), (blockIndex 207), mark99, mark207, template506, [
       (EN.Certificate.SharedKeys.v33366, maskMove636), (EN.Certificate.SharedKeys.v33507,
       maskMove1316)]⟩,
     ⟨(blockIndex 99), (blockIndex 208), mark99, mark208, template506, [
       (EN.Certificate.SharedKeys.v33348, maskMove637), (EN.Certificate.SharedKeys.v33468,
       maskMove1316)]⟩,
     ⟨(blockIndex 99), (blockIndex 209), mark99, mark209, template506, [
       (EN.Certificate.SharedKeys.v33356, maskMove637), (EN.Certificate.SharedKeys.v33477,
       maskMove1316)]⟩,
     ⟨(blockIndex 99), (blockIndex 210), mark99, mark210, template506, [
       (EN.Certificate.SharedKeys.v33362, maskMove636), (EN.Certificate.SharedKeys.v33485,
       maskMove1316)]⟩,
     ⟨(blockIndex 99), (blockIndex 211), mark99, mark211, template507, [
       (EN.Certificate.SharedKeys.v33558, maskMove645), (EN.Certificate.SharedKeys.v33714,
       maskMove1325)]⟩,
     ⟨(blockIndex 99), (blockIndex 212), mark99, mark212, template507, [
       (EN.Certificate.SharedKeys.v33564, maskMove645), (EN.Certificate.SharedKeys.v33720,
       maskMove1325)]⟩,
     ⟨(blockIndex 99), (blockIndex 213), mark99, mark213, template507, [
       (EN.Certificate.SharedKeys.v33569, maskMove645), (EN.Certificate.SharedKeys.v33725,
       maskMove1325)]⟩,
     ⟨(blockIndex 99), (blockIndex 214), mark99, mark214, template507, [
       (EN.Certificate.SharedKeys.v33573, maskMove645), (EN.Certificate.SharedKeys.v33729,
       maskMove1325)]⟩,
     ⟨(blockIndex 99), (blockIndex 215), mark99, mark215, template507, [
       (EN.Certificate.SharedKeys.v33524, maskMove645), (EN.Certificate.SharedKeys.v33680,
       maskMove1325)]⟩,
     ⟨(blockIndex 99), (blockIndex 216), mark99, mark216, template507, [
       (EN.Certificate.SharedKeys.v33534, maskMove645), (EN.Certificate.SharedKeys.v33690,
       maskMove1325)]⟩,
     ⟨(blockIndex 99), (blockIndex 217), mark99, mark217, template507, [
       (EN.Certificate.SharedKeys.v33543, maskMove645), (EN.Certificate.SharedKeys.v33699,
       maskMove1325)]⟩,
     ⟨(blockIndex 99), (blockIndex 218), mark99, mark218, template507, [
       (EN.Certificate.SharedKeys.v33551, maskMove645), (EN.Certificate.SharedKeys.v33707,
       maskMove1325)]⟩,
     ⟨(blockIndex 99), (blockIndex 219), mark99, mark219, template508, [
       (EN.Certificate.SharedKeys.v33636, maskMove647), (EN.Certificate.SharedKeys.v33805,
       maskMove1327)]⟩,
     ⟨(blockIndex 99), (blockIndex 220), mark99, mark220, template508, [
       (EN.Certificate.SharedKeys.v33642, maskMove647), (EN.Certificate.SharedKeys.v33811,
       maskMove1327)]⟩,
     ⟨(blockIndex 99), (blockIndex 221), mark99, mark221, template508, [
       (EN.Certificate.SharedKeys.v33647, maskMove647), (EN.Certificate.SharedKeys.v33816,
       maskMove1327)]⟩,
     ⟨(blockIndex 99), (blockIndex 222), mark99, mark222, template508, [
       (EN.Certificate.SharedKeys.v33591, maskMove647), (EN.Certificate.SharedKeys.v33748,
       maskMove1327)]⟩] (by checked_rfl)

end Representatives12032

namespace Representatives12064


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 99), (blockIndex 223), mark99, mark223, template508, [
      (EN.Certificate.SharedKeys.v33651, maskMove647), (EN.Certificate.SharedKeys.v33820,
      maskMove1327)]⟩,
     ⟨(blockIndex 99), (blockIndex 224), mark99, mark224, template508, [
       (EN.Certificate.SharedKeys.v33602, maskMove647), (EN.Certificate.SharedKeys.v33771,
       maskMove1327)]⟩,
     ⟨(blockIndex 99), (blockIndex 225), mark99, mark225, template508, [
       (EN.Certificate.SharedKeys.v33612, maskMove647), (EN.Certificate.SharedKeys.v33781,
       maskMove1327)]⟩,
     ⟨(blockIndex 99), (blockIndex 226), mark99, mark226, template508, [
       (EN.Certificate.SharedKeys.v33621, maskMove647), (EN.Certificate.SharedKeys.v33790,
       maskMove1327)]⟩,
     ⟨(blockIndex 99), (blockIndex 227), mark99, mark227, template508, [
       (EN.Certificate.SharedKeys.v33629, maskMove647), (EN.Certificate.SharedKeys.v33798,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 100), mark100, mark100, template497, [
       (EN.Certificate.SharedKeys.v30518, maskMove307), (EN.Certificate.SharedKeys.v31016,
       maskMove961)]⟩,
     ⟨(blockIndex 100), (blockIndex 101), mark100, mark101, template497, [
       (EN.Certificate.SharedKeys.v30509, maskMove308), (EN.Certificate.SharedKeys.v31007,
       maskMove962)]⟩,
     ⟨(blockIndex 100), (blockIndex 102), mark100, mark102, template497, [
       (EN.Certificate.SharedKeys.v30514, maskMove308), (EN.Certificate.SharedKeys.v31012,
       maskMove962)]⟩,
     ⟨(blockIndex 100), (blockIndex 103), mark100, mark103, template497, [
       (EN.Certificate.SharedKeys.v30517, maskMove308), (EN.Certificate.SharedKeys.v31015,
       maskMove962)]⟩,
     ⟨(blockIndex 100), (blockIndex 104), mark100, mark104, template498, [
       (EN.Certificate.SharedKeys.v30539, maskMove309), (EN.Certificate.SharedKeys.v31039,
       maskMove963)]⟩,
     ⟨(blockIndex 100), (blockIndex 105), mark100, mark105, template498, [
       (EN.Certificate.SharedKeys.v30548, maskMove309), (EN.Certificate.SharedKeys.v31049,
       maskMove963)]⟩,
     ⟨(blockIndex 100), (blockIndex 106), mark100, mark106, template498, [
       (EN.Certificate.SharedKeys.v30556, maskMove309), (EN.Certificate.SharedKeys.v31058,
       maskMove963)]⟩,
     ⟨(blockIndex 100), (blockIndex 107), mark100, mark107, template498, [
       (EN.Certificate.SharedKeys.v30529, maskMove309), (EN.Certificate.SharedKeys.v31028,
       maskMove963)]⟩,
     ⟨(blockIndex 100), (blockIndex 108), mark100, mark108, template498, [
       (EN.Certificate.SharedKeys.v30584, maskMove309), (EN.Certificate.SharedKeys.v31094,
       maskMove963)]⟩,
     ⟨(blockIndex 100), (blockIndex 109), mark100, mark109, template498, [
       (EN.Certificate.SharedKeys.v30563, maskMove309), (EN.Certificate.SharedKeys.v31073,
       maskMove963)]⟩,
     ⟨(blockIndex 100), (blockIndex 110), mark100, mark110, template498, [
       (EN.Certificate.SharedKeys.v30569, maskMove309), (EN.Certificate.SharedKeys.v31079,
       maskMove963)]⟩,
     ⟨(blockIndex 100), (blockIndex 111), mark100, mark111, template498, [
       (EN.Certificate.SharedKeys.v30574, maskMove309), (EN.Certificate.SharedKeys.v31084,
       maskMove963)]⟩,
     ⟨(blockIndex 100), (blockIndex 156), mark100, mark156, template499, [
       (EN.Certificate.SharedKeys.v31406, maskMove449), (EN.Certificate.SharedKeys.v31768,
       maskMove1085)]⟩,
     ⟨(blockIndex 100), (blockIndex 157), mark100, mark157, template499, [
       (EN.Certificate.SharedKeys.v31397, maskMove448), (EN.Certificate.SharedKeys.v31759,
       maskMove1084)]⟩,
     ⟨(blockIndex 100), (blockIndex 158), mark100, mark158, template499, [
       (EN.Certificate.SharedKeys.v31402, maskMove448), (EN.Certificate.SharedKeys.v31764,
       maskMove1084)]⟩,
     ⟨(blockIndex 100), (blockIndex 159), mark100, mark159, template499, [
       (EN.Certificate.SharedKeys.v31405, maskMove448), (EN.Certificate.SharedKeys.v31767,
       maskMove1084)]⟩,
     ⟨(blockIndex 100), (blockIndex 160), mark100, mark160, template500, [
       (EN.Certificate.SharedKeys.v31427, maskMove450), (EN.Certificate.SharedKeys.v31791,
       maskMove1086)]⟩,
     ⟨(blockIndex 100), (blockIndex 161), mark100, mark161, template500, [
       (EN.Certificate.SharedKeys.v31436, maskMove450), (EN.Certificate.SharedKeys.v31801,
       maskMove1086)]⟩,
     ⟨(blockIndex 100), (blockIndex 162), mark100, mark162, template500, [
       (EN.Certificate.SharedKeys.v31444, maskMove450), (EN.Certificate.SharedKeys.v31810,
       maskMove1086)]⟩,
     ⟨(blockIndex 100), (blockIndex 163), mark100, mark163, template500, [
       (EN.Certificate.SharedKeys.v31417, maskMove450), (EN.Certificate.SharedKeys.v31780,
       maskMove1086)]⟩,
     ⟨(blockIndex 100), (blockIndex 164), mark100, mark164, template500, [
       (EN.Certificate.SharedKeys.v31472, maskMove450), (EN.Certificate.SharedKeys.v31846,
       maskMove1086)]⟩,
     ⟨(blockIndex 100), (blockIndex 165), mark100, mark165, template500, [
       (EN.Certificate.SharedKeys.v31451, maskMove450), (EN.Certificate.SharedKeys.v31825,
       maskMove1086)]⟩,
     ⟨(blockIndex 100), (blockIndex 166), mark100, mark166, template500, [
       (EN.Certificate.SharedKeys.v31457, maskMove450), (EN.Certificate.SharedKeys.v31831,
       maskMove1086)]⟩,
     ⟨(blockIndex 100), (blockIndex 167), mark100, mark167, template500, [
       (EN.Certificate.SharedKeys.v31462, maskMove450), (EN.Certificate.SharedKeys.v31836,
       maskMove1086)]⟩,
     ⟨(blockIndex 100), (blockIndex 168), mark100, mark168, template501, [
       (EN.Certificate.SharedKeys.v32136, maskMove584), (EN.Certificate.SharedKeys.v32596,
       maskMove1267)]⟩,
     ⟨(blockIndex 100), (blockIndex 169), mark100, mark169, template501, [
       (EN.Certificate.SharedKeys.v32141, maskMove585), (EN.Certificate.SharedKeys.v32605,
       maskMove1267)]⟩,
     ⟨(blockIndex 100), (blockIndex 170), mark100, mark170, template501, [
       (EN.Certificate.SharedKeys.v32147, maskMove584), (EN.Certificate.SharedKeys.v32613,
       maskMove1267)]⟩] (by checked_rfl)

end Representatives12064

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives12096


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 171), mark100, mark171, template501, [
      (EN.Certificate.SharedKeys.v32153, maskMove585), (EN.Certificate.SharedKeys.v32641,
      maskMove1267)]⟩,
     ⟨(blockIndex 100), (blockIndex 172), mark100, mark172, template501, [
       (EN.Certificate.SharedKeys.v32146, maskMove585), (EN.Certificate.SharedKeys.v32626,
       maskMove1267)]⟩,
     ⟨(blockIndex 100), (blockIndex 173), mark100, mark173, template501, [
       (EN.Certificate.SharedKeys.v32150, maskMove585), (EN.Certificate.SharedKeys.v32631,
       maskMove1267)]⟩,
     ⟨(blockIndex 100), (blockIndex 174), mark100, mark174, template502, [
       (EN.Certificate.SharedKeys.v32173, maskMove587), (EN.Certificate.SharedKeys.v32662,
       maskMove1269)]⟩,
     ⟨(blockIndex 100), (blockIndex 175), mark100, mark175, template502, [
       (EN.Certificate.SharedKeys.v32181, maskMove587), (EN.Certificate.SharedKeys.v32671,
       maskMove1269)]⟩,
     ⟨(blockIndex 100), (blockIndex 176), mark100, mark176, template502, [
       (EN.Certificate.SharedKeys.v32188, maskMove587), (EN.Certificate.SharedKeys.v32679,
       maskMove1269)]⟩,
     ⟨(blockIndex 100), (blockIndex 177), mark100, mark177, template502, [
       (EN.Certificate.SharedKeys.v32164, maskMove587), (EN.Certificate.SharedKeys.v32652,
       maskMove1269)]⟩,
     ⟨(blockIndex 100), (blockIndex 178), mark100, mark178, template502, [
       (EN.Certificate.SharedKeys.v32209, maskMove587), (EN.Certificate.SharedKeys.v32707,
       maskMove1269)]⟩,
     ⟨(blockIndex 100), (blockIndex 179), mark100, mark179, template502, [
       (EN.Certificate.SharedKeys.v32194, maskMove587), (EN.Certificate.SharedKeys.v32692,
       maskMove1269)]⟩,
     ⟨(blockIndex 100), (blockIndex 180), mark100, mark180, template502, [
       (EN.Certificate.SharedKeys.v32199, maskMove587), (EN.Certificate.SharedKeys.v32697,
       maskMove1269)]⟩,
     ⟨(blockIndex 100), (blockIndex 181), mark100, mark181, template503, [
       (EN.Certificate.SharedKeys.v33094, maskMove599), (EN.Certificate.SharedKeys.v33205,
       maskMove1277)]⟩,
     ⟨(blockIndex 100), (blockIndex 182), mark100, mark182, template503, [
       (EN.Certificate.SharedKeys.v33102, maskMove599), (EN.Certificate.SharedKeys.v33211,
       maskMove1277)]⟩,
     ⟨(blockIndex 100), (blockIndex 183), mark100, mark183, template503, [
       (EN.Certificate.SharedKeys.v33108, maskMove599), (EN.Certificate.SharedKeys.v33216,
       maskMove1277)]⟩,
     ⟨(blockIndex 100), (blockIndex 184), mark100, mark184, template503, [
       (EN.Certificate.SharedKeys.v33118, maskMove599), (EN.Certificate.SharedKeys.v33226,
       maskMove1277)]⟩,
     ⟨(blockIndex 100), (blockIndex 185), mark100, mark185, template503, [
       (EN.Certificate.SharedKeys.v33094, maskMove600), (EN.Certificate.SharedKeys.v33181,
       maskMove1277)]⟩,
     ⟨(blockIndex 100), (blockIndex 186), mark100, mark186, template503, [
       (EN.Certificate.SharedKeys.v33102, maskMove600), (EN.Certificate.SharedKeys.v33190,
       maskMove1277)]⟩,
     ⟨(blockIndex 100), (blockIndex 187), mark100, mark187, template503, [
       (EN.Certificate.SharedKeys.v33108, maskMove600), (EN.Certificate.SharedKeys.v33198,
       maskMove1277)]⟩,
     ⟨(blockIndex 100), (blockIndex 188), mark100, mark188, template504, [
       (EN.Certificate.SharedKeys.v33136, maskMove602), (EN.Certificate.SharedKeys.v33283,
       maskMove1280)]⟩,
     ⟨(blockIndex 100), (blockIndex 189), mark100, mark189, template504, [
       (EN.Certificate.SharedKeys.v33144, maskMove602), (EN.Certificate.SharedKeys.v33289,
       maskMove1280)]⟩,
     ⟨(blockIndex 100), (blockIndex 190), mark100, mark190, template504, [
       (EN.Certificate.SharedKeys.v33150, maskMove602), (EN.Certificate.SharedKeys.v33294,
       maskMove1280)]⟩,
     ⟨(blockIndex 100), (blockIndex 191), mark100, mark191, template504, [
       (EN.Certificate.SharedKeys.v33126, maskMove602), (EN.Certificate.SharedKeys.v33238,
       maskMove1280)]⟩,
     ⟨(blockIndex 100), (blockIndex 192), mark100, mark192, template504, [
       (EN.Certificate.SharedKeys.v33160, maskMove602), (EN.Certificate.SharedKeys.v33304,
       maskMove1280)]⟩,
     ⟨(blockIndex 100), (blockIndex 193), mark100, mark193, template504, [
       (EN.Certificate.SharedKeys.v33136, maskMove603), (EN.Certificate.SharedKeys.v33259,
       maskMove1280)]⟩,
     ⟨(blockIndex 100), (blockIndex 194), mark100, mark194, template504, [
       (EN.Certificate.SharedKeys.v33144, maskMove603), (EN.Certificate.SharedKeys.v33268,
       maskMove1280)]⟩,
     ⟨(blockIndex 100), (blockIndex 195), mark100, mark195, template504, [
       (EN.Certificate.SharedKeys.v33150, maskMove603), (EN.Certificate.SharedKeys.v33276,
       maskMove1280)]⟩,
     ⟨(blockIndex 100), (blockIndex 196), mark100, mark196, template505, [
       (EN.Certificate.SharedKeys.v33314, maskMove633), (EN.Certificate.SharedKeys.v33418,
       maskMove1313)]⟩,
     ⟨(blockIndex 100), (blockIndex 197), mark100, mark197, template505, [
       (EN.Certificate.SharedKeys.v33322, maskMove633), (EN.Certificate.SharedKeys.v33424,
       maskMove1313)]⟩,
     ⟨(blockIndex 100), (blockIndex 198), mark100, mark198, template505, [
       (EN.Certificate.SharedKeys.v33328, maskMove633), (EN.Certificate.SharedKeys.v33429,
       maskMove1313)]⟩,
     ⟨(blockIndex 100), (blockIndex 199), mark100, mark199, template505, [
       (EN.Certificate.SharedKeys.v33335, maskMove633), (EN.Certificate.SharedKeys.v33439,
       maskMove1313)]⟩,
     ⟨(blockIndex 100), (blockIndex 200), mark100, mark200, template505, [
       (EN.Certificate.SharedKeys.v33314, maskMove634), (EN.Certificate.SharedKeys.v33394,
       maskMove1313)]⟩,
     ⟨(blockIndex 100), (blockIndex 201), mark100, mark201, template505, [
       (EN.Certificate.SharedKeys.v33322, maskMove634), (EN.Certificate.SharedKeys.v33403,
       maskMove1313)]⟩,
     ⟨(blockIndex 100), (blockIndex 202), mark100, mark202, template505, [
       (EN.Certificate.SharedKeys.v33328, maskMove634), (EN.Certificate.SharedKeys.v33411,
       maskMove1313)]⟩] (by checked_rfl)

end Representatives12096

namespace Representatives12128


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 203), mark100, mark203, template506, [
      (EN.Certificate.SharedKeys.v33352, maskMove636), (EN.Certificate.SharedKeys.v33496,
      maskMove1316)]⟩,
     ⟨(blockIndex 100), (blockIndex 204), mark100, mark204, template506, [
       (EN.Certificate.SharedKeys.v33360, maskMove636), (EN.Certificate.SharedKeys.v33502,
       maskMove1316)]⟩,
     ⟨(blockIndex 100), (blockIndex 205), mark100, mark205, template506, [
       (EN.Certificate.SharedKeys.v33366, maskMove636), (EN.Certificate.SharedKeys.v33507,
       maskMove1316)]⟩,
     ⟨(blockIndex 100), (blockIndex 206), mark100, mark206, template506, [
       (EN.Certificate.SharedKeys.v33342, maskMove636), (EN.Certificate.SharedKeys.v33451,
       maskMove1316)]⟩,
     ⟨(blockIndex 100), (blockIndex 207), mark100, mark207, template506, [
       (EN.Certificate.SharedKeys.v33373, maskMove636), (EN.Certificate.SharedKeys.v33517,
       maskMove1316)]⟩,
     ⟨(blockIndex 100), (blockIndex 208), mark100, mark208, template506, [
       (EN.Certificate.SharedKeys.v33352, maskMove637), (EN.Certificate.SharedKeys.v33472,
       maskMove1316)]⟩,
     ⟨(blockIndex 100), (blockIndex 209), mark100, mark209, template506, [
       (EN.Certificate.SharedKeys.v33360, maskMove637), (EN.Certificate.SharedKeys.v33481,
       maskMove1316)]⟩,
     ⟨(blockIndex 100), (blockIndex 210), mark100, mark210, template506, [
       (EN.Certificate.SharedKeys.v33366, maskMove637), (EN.Certificate.SharedKeys.v33489,
       maskMove1316)]⟩,
     ⟨(blockIndex 100), (blockIndex 211), mark100, mark211, template507, [
       (EN.Certificate.SharedKeys.v33562, maskMove645), (EN.Certificate.SharedKeys.v33718,
       maskMove1325)]⟩,
     ⟨(blockIndex 100), (blockIndex 212), mark100, mark212, template507, [
       (EN.Certificate.SharedKeys.v33568, maskMove645), (EN.Certificate.SharedKeys.v33724,
       maskMove1325)]⟩,
     ⟨(blockIndex 100), (blockIndex 213), mark100, mark213, template507, [
       (EN.Certificate.SharedKeys.v33573, maskMove645), (EN.Certificate.SharedKeys.v33729,
       maskMove1325)]⟩,
     ⟨(blockIndex 100), (blockIndex 214), mark100, mark214, template507, [
       (EN.Certificate.SharedKeys.v33583, maskMove645), (EN.Certificate.SharedKeys.v33739,
       maskMove1325)]⟩,
     ⟨(blockIndex 100), (blockIndex 215), mark100, mark215, template507, [
       (EN.Certificate.SharedKeys.v33528, maskMove645), (EN.Certificate.SharedKeys.v33684,
       maskMove1325)]⟩,
     ⟨(blockIndex 100), (blockIndex 216), mark100, mark216, template507, [
       (EN.Certificate.SharedKeys.v33538, maskMove645), (EN.Certificate.SharedKeys.v33694,
       maskMove1325)]⟩,
     ⟨(blockIndex 100), (blockIndex 217), mark100, mark217, template507, [
       (EN.Certificate.SharedKeys.v33547, maskMove645), (EN.Certificate.SharedKeys.v33703,
       maskMove1325)]⟩,
     ⟨(blockIndex 100), (blockIndex 218), mark100, mark218, template507, [
       (EN.Certificate.SharedKeys.v33555, maskMove645), (EN.Certificate.SharedKeys.v33711,
       maskMove1325)]⟩,
     ⟨(blockIndex 100), (blockIndex 219), mark100, mark219, template508, [
       (EN.Certificate.SharedKeys.v33640, maskMove647), (EN.Certificate.SharedKeys.v33809,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 220), mark100, mark220, template508, [
       (EN.Certificate.SharedKeys.v33646, maskMove647), (EN.Certificate.SharedKeys.v33815,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 221), mark100, mark221, template508, [
       (EN.Certificate.SharedKeys.v33651, maskMove647), (EN.Certificate.SharedKeys.v33820,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 222), mark100, mark222, template508, [
       (EN.Certificate.SharedKeys.v33595, maskMove647), (EN.Certificate.SharedKeys.v33752,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 223), mark100, mark223, template508, [
       (EN.Certificate.SharedKeys.v33661, maskMove647), (EN.Certificate.SharedKeys.v33830,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 224), mark100, mark224, template508, [
       (EN.Certificate.SharedKeys.v33606, maskMove647), (EN.Certificate.SharedKeys.v33775,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 225), mark100, mark225, template508, [
       (EN.Certificate.SharedKeys.v33616, maskMove647), (EN.Certificate.SharedKeys.v33785,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 226), mark100, mark226, template508, [
       (EN.Certificate.SharedKeys.v33625, maskMove647), (EN.Certificate.SharedKeys.v33794,
       maskMove1327)]⟩,
     ⟨(blockIndex 100), (blockIndex 227), mark100, mark227, template508, [
       (EN.Certificate.SharedKeys.v33633, maskMove647), (EN.Certificate.SharedKeys.v33802,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 101), mark101, mark101, template497, [
       (EN.Certificate.SharedKeys.v30506, maskMove307), (EN.Certificate.SharedKeys.v31004,
       maskMove961)]⟩,
     ⟨(blockIndex 101), (blockIndex 102), mark101, mark102, template497, [
       (EN.Certificate.SharedKeys.v30507, maskMove307), (EN.Certificate.SharedKeys.v31005,
       maskMove961)]⟩,
     ⟨(blockIndex 101), (blockIndex 103), mark101, mark103, template497, [
       (EN.Certificate.SharedKeys.v30508, maskMove307), (EN.Certificate.SharedKeys.v31006,
       maskMove961)]⟩,
     ⟨(blockIndex 101), (blockIndex 104), mark101, mark104, template498, [
       (EN.Certificate.SharedKeys.v30536, maskMove309), (EN.Certificate.SharedKeys.v31036,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 105), mark101, mark105, template498, [
       (EN.Certificate.SharedKeys.v30545, maskMove309), (EN.Certificate.SharedKeys.v31046,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 106), mark101, mark106, template498, [
       (EN.Certificate.SharedKeys.v30553, maskMove309), (EN.Certificate.SharedKeys.v31055,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 107), mark101, mark107, template498, [
       (EN.Certificate.SharedKeys.v30526, maskMove309), (EN.Certificate.SharedKeys.v31025,
       maskMove963)]⟩] (by checked_rfl)

end Representatives12128

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives1216


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 204), mark7, mark204, template88, [
      (EN.Certificate.SharedKeys.v17148, maskMove506), (EN.Certificate.SharedKeys.v17562,
      maskMove1160)]⟩,
     ⟨(blockIndex 7), (blockIndex 205), mark7, mark205, template88, [
       (EN.Certificate.SharedKeys.v17149, maskMove506), (EN.Certificate.SharedKeys.v17563,
       maskMove1160)]⟩,
     ⟨(blockIndex 7), (blockIndex 206), mark7, mark206, template88, [
       (EN.Certificate.SharedKeys.v17137, maskMove506), (EN.Certificate.SharedKeys.v17555,
       maskMove1160)]⟩,
     ⟨(blockIndex 7), (blockIndex 207), mark7, mark207, template88, [
       (EN.Certificate.SharedKeys.v17154, maskMove506), (EN.Certificate.SharedKeys.v17566,
       maskMove1160)]⟩,
     ⟨(blockIndex 7), (blockIndex 208), mark7, mark208, template88, [
       (EN.Certificate.SharedKeys.v17151, maskMove506), (EN.Certificate.SharedKeys.v17560,
       maskMove1163)]⟩,
     ⟨(blockIndex 7), (blockIndex 209), mark7, mark209, template88, [
       (EN.Certificate.SharedKeys.v17152, maskMove506), (EN.Certificate.SharedKeys.v17564,
       maskMove1160)]⟩,
     ⟨(blockIndex 7), (blockIndex 210), mark7, mark210, template88, [
       (EN.Certificate.SharedKeys.v17153, maskMove506), (EN.Certificate.SharedKeys.v17565,
       maskMove1160)]⟩,
     ⟨(blockIndex 7), (blockIndex 211), mark7, mark211, template89, [
       (EN.Certificate.SharedKeys.v17322, maskMove513), (EN.Certificate.SharedKeys.v17586,
       maskMove1178)]⟩,
     ⟨(blockIndex 7), (blockIndex 212), mark7, mark212, template89, [
       (EN.Certificate.SharedKeys.v17328, maskMove513), (EN.Certificate.SharedKeys.v17588,
       maskMove1178)]⟩,
     ⟨(blockIndex 7), (blockIndex 213), mark7, mark213, template89, [
       (EN.Certificate.SharedKeys.v17329, maskMove513), (EN.Certificate.SharedKeys.v17589,
       maskMove1178)]⟩,
     ⟨(blockIndex 7), (blockIndex 214), mark7, mark214, template89, [
       (EN.Certificate.SharedKeys.v17335, maskMove513), (EN.Certificate.SharedKeys.v17590,
       maskMove1178)]⟩,
     ⟨(blockIndex 7), (blockIndex 215), mark7, mark215, template89, [
       (EN.Certificate.SharedKeys.v17331, maskMove513), (EN.Certificate.SharedKeys.v17572,
       maskMove1178)]⟩,
     ⟨(blockIndex 7), (blockIndex 216), mark7, mark216, template89, [
       (EN.Certificate.SharedKeys.v17332, maskMove513), (EN.Certificate.SharedKeys.v17577,
       maskMove1178)]⟩,
     ⟨(blockIndex 7), (blockIndex 217), mark7, mark217, template89, [
       (EN.Certificate.SharedKeys.v17333, maskMove513), (EN.Certificate.SharedKeys.v17582,
       maskMove1178)]⟩,
     ⟨(blockIndex 7), (blockIndex 218), mark7, mark218, template89, [
       (EN.Certificate.SharedKeys.v17334, maskMove513), (EN.Certificate.SharedKeys.v17583,
       maskMove1180)]⟩,
     ⟨(blockIndex 7), (blockIndex 219), mark7, mark219, template90, [
       (EN.Certificate.SharedKeys.v17361, maskMove514), (EN.Certificate.SharedKeys.v17617,
       maskMove1182)]⟩,
     ⟨(blockIndex 7), (blockIndex 220), mark7, mark220, template90, [
       (EN.Certificate.SharedKeys.v17367, maskMove514), (EN.Certificate.SharedKeys.v17619,
       maskMove1182)]⟩,
     ⟨(blockIndex 7), (blockIndex 221), mark7, mark221, template90, [
       (EN.Certificate.SharedKeys.v17368, maskMove514), (EN.Certificate.SharedKeys.v17620,
       maskMove1182)]⟩,
     ⟨(blockIndex 7), (blockIndex 222), mark7, mark222, template90, [
       (EN.Certificate.SharedKeys.v17354, maskMove514), (EN.Certificate.SharedKeys.v17597,
       maskMove1182)]⟩,
     ⟨(blockIndex 7), (blockIndex 223), mark7, mark223, template90, [
       (EN.Certificate.SharedKeys.v17374, maskMove514), (EN.Certificate.SharedKeys.v17621,
       maskMove1182)]⟩,
     ⟨(blockIndex 7), (blockIndex 224), mark7, mark224, template90, [
       (EN.Certificate.SharedKeys.v17370, maskMove514), (EN.Certificate.SharedKeys.v17603,
       maskMove1182)]⟩,
     ⟨(blockIndex 7), (blockIndex 225), mark7, mark225, template90, [
       (EN.Certificate.SharedKeys.v17371, maskMove514), (EN.Certificate.SharedKeys.v17608,
       maskMove1182)]⟩,
     ⟨(blockIndex 7), (blockIndex 226), mark7, mark226, template90, [
       (EN.Certificate.SharedKeys.v17372, maskMove514), (EN.Certificate.SharedKeys.v17613,
       maskMove1182)]⟩,
     ⟨(blockIndex 7), (blockIndex 227), mark7, mark227, template90, [
       (EN.Certificate.SharedKeys.v17373, maskMove514), (EN.Certificate.SharedKeys.v17614,
       maskMove1184)]⟩,
     ⟨(blockIndex 10), (blockIndex 10), mark10, mark10, template64, [
       (EN.Certificate.SharedKeys.v15945, maskMove84), (EN.Certificate.SharedKeys.v16192,
       maskMove758)]⟩,
     ⟨(blockIndex 10), (blockIndex 11), mark10, mark11, template65, [
       (EN.Certificate.SharedKeys.v03828, maskMove5)]⟩,
     ⟨(blockIndex 10), (blockIndex 12), mark10, mark12, template64, [
       (EN.Certificate.SharedKeys.v15946, maskMove82), (EN.Certificate.SharedKeys.v16194,
       maskMove758)]⟩,
     ⟨(blockIndex 10), (blockIndex 13), mark10, mark13, template66, [
       (EN.Certificate.SharedKeys.v03804, maskMove5)]⟩,
     ⟨(blockIndex 10), (blockIndex 14), mark10, mark14, template67, [
       (EN.Certificate.SharedKeys.v15957, maskMove87), (EN.Certificate.SharedKeys.v16261,
       maskMove760)]⟩,
     ⟨(blockIndex 10), (blockIndex 15), mark10, mark15, template66, [
       (EN.Certificate.SharedKeys.v03821, maskMove3)]⟩,
     ⟨(blockIndex 10), (blockIndex 16), mark10, mark16, template67, [
       (EN.Certificate.SharedKeys.v15960, maskMove86), (EN.Certificate.SharedKeys.v16267,
       maskMove760)]⟩,
     ⟨(blockIndex 10), (blockIndex 19), mark10, mark19, template66, [
       (EN.Certificate.SharedKeys.v03827, maskMove5)]⟩] (by checked_rfl)

end Representatives1216

namespace Representatives1248


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 20), mark10, mark20, template67, [
      (EN.Certificate.SharedKeys.v15961, maskMove87), (EN.Certificate.SharedKeys.v16269,
      maskMove760)]⟩,
     ⟨(blockIndex 10), (blockIndex 21), mark10, mark21, template67, [
       (EN.Certificate.SharedKeys.v15961, maskMove89), (EN.Certificate.SharedKeys.v16268,
       maskMove760)]⟩,
     ⟨(blockIndex 10), (blockIndex 22), mark10, mark22, template68, [
       (EN.Certificate.SharedKeys.v15977, maskMove92), (EN.Certificate.SharedKeys.v16306,
       maskMove761)]⟩,
     ⟨(blockIndex 10), (blockIndex 23), mark10, mark23, template68, [
       (EN.Certificate.SharedKeys.v15985, maskMove91), (EN.Certificate.SharedKeys.v16318,
       maskMove761)]⟩,
     ⟨(blockIndex 10), (blockIndex 25), mark10, mark25, template68, [
       (EN.Certificate.SharedKeys.v15981, maskMove92), (EN.Certificate.SharedKeys.v16312,
       maskMove761)]⟩,
     ⟨(blockIndex 10), (blockIndex 26), mark10, mark26, template68, [
       (EN.Certificate.SharedKeys.v15987, maskMove92), (EN.Certificate.SharedKeys.v16320,
       maskMove761)]⟩,
     ⟨(blockIndex 10), (blockIndex 27), mark10, mark27, template68, [
       (EN.Certificate.SharedKeys.v15986, maskMove92), (EN.Certificate.SharedKeys.v16319,
       maskMove761)]⟩,
     ⟨(blockIndex 10), (blockIndex 28), mark10, mark28, template69, [
       (EN.Certificate.SharedKeys.v03803, maskMove5)]⟩,
     ⟨(blockIndex 10), (blockIndex 29), mark10, mark29, template70, [
       (EN.Certificate.SharedKeys.v15965, maskMove105), (EN.Certificate.SharedKeys.v16334,
       maskMove768)]⟩,
     ⟨(blockIndex 10), (blockIndex 30), mark10, mark30, template69, [
       (EN.Certificate.SharedKeys.v03820, maskMove3)]⟩,
     ⟨(blockIndex 10), (blockIndex 31), mark10, mark31, template70, [
       (EN.Certificate.SharedKeys.v15969, maskMove104), (EN.Certificate.SharedKeys.v16335,
       maskMove768)]⟩,
     ⟨(blockIndex 10), (blockIndex 34), mark10, mark34, template69, [
       (EN.Certificate.SharedKeys.v03826, maskMove5)]⟩,
     ⟨(blockIndex 10), (blockIndex 35), mark10, mark35, template70, [
       (EN.Certificate.SharedKeys.v15970, maskMove105), (EN.Certificate.SharedKeys.v16337,
       maskMove768)]⟩,
     ⟨(blockIndex 10), (blockIndex 36), mark10, mark36, template70, [
       (EN.Certificate.SharedKeys.v15971, maskMove105), (EN.Certificate.SharedKeys.v16336,
       maskMove768)]⟩,
     ⟨(blockIndex 10), (blockIndex 37), mark10, mark37, template71, [
       (EN.Certificate.SharedKeys.v15993, maskMove108), (EN.Certificate.SharedKeys.v16355,
       maskMove769)]⟩,
     ⟨(blockIndex 10), (blockIndex 38), mark10, mark38, template71, [
       (EN.Certificate.SharedKeys.v15997, maskMove107), (EN.Certificate.SharedKeys.v16361,
       maskMove769)]⟩,
     ⟨(blockIndex 10), (blockIndex 40), mark10, mark40, template71, [
       (EN.Certificate.SharedKeys.v15993, maskMove110), (EN.Certificate.SharedKeys.v16349,
       maskMove769)]⟩,
     ⟨(blockIndex 10), (blockIndex 41), mark10, mark41, template71, [
       (EN.Certificate.SharedKeys.v15998, maskMove108), (EN.Certificate.SharedKeys.v16364,
       maskMove769)]⟩,
     ⟨(blockIndex 10), (blockIndex 42), mark10, mark42, template71, [
       (EN.Certificate.SharedKeys.v15998, maskMove110), (EN.Certificate.SharedKeys.v16362,
       maskMove769)]⟩,
     ⟨(blockIndex 10), (blockIndex 43), mark10, mark43, template72, [
       (EN.Certificate.SharedKeys.v16141, maskMove117), (EN.Certificate.SharedKeys.v16551,
       maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 44), mark10, mark44, template72, [
       (EN.Certificate.SharedKeys.v16145, maskMove116), (EN.Certificate.SharedKeys.v16558,
       maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 46), mark10, mark46, template72, [
       (EN.Certificate.SharedKeys.v16146, maskMove117), (EN.Certificate.SharedKeys.v16562,
       maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 47), mark10, mark47, template72, [
       (EN.Certificate.SharedKeys.v16146, maskMove119), (EN.Certificate.SharedKeys.v16559,
       maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 48), mark10, mark48, template72, [
       (EN.Certificate.SharedKeys.v16147, maskMove117), (EN.Certificate.SharedKeys.v16560,
       maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 49), mark10, mark49, template73, [
       (EN.Certificate.SharedKeys.v16154, maskMove122), (EN.Certificate.SharedKeys.v16588,
       maskMove781)]⟩,
     ⟨(blockIndex 10), (blockIndex 50), mark10, mark50, template73, [
       (EN.Certificate.SharedKeys.v16159, maskMove121), (EN.Certificate.SharedKeys.v16595,
       maskMove781)]⟩,
     ⟨(blockIndex 10), (blockIndex 52), mark10, mark52, template73, [
       (EN.Certificate.SharedKeys.v16154, maskMove124), (EN.Certificate.SharedKeys.v16581,
       maskMove781)]⟩,
     ⟨(blockIndex 10), (blockIndex 53), mark10, mark53, template73, [
       (EN.Certificate.SharedKeys.v16161, maskMove122), (EN.Certificate.SharedKeys.v16599,
       maskMove781)]⟩,
     ⟨(blockIndex 10), (blockIndex 54), mark10, mark54, template73, [
       (EN.Certificate.SharedKeys.v16160, maskMove122), (EN.Certificate.SharedKeys.v16596,
       maskMove781)]⟩,
     ⟨(blockIndex 10), (blockIndex 55), mark10, mark55, template73, [
       (EN.Certificate.SharedKeys.v16161, maskMove124), (EN.Certificate.SharedKeys.v16597,
       maskMove781)]⟩,
     ⟨(blockIndex 10), (blockIndex 56), mark10, mark56, template74, [
       (EN.Certificate.SharedKeys.v03801, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 57), mark10, mark57, template75, [
       (EN.Certificate.SharedKeys.v16178, maskMove155), (EN.Certificate.SharedKeys.v16774,
       maskMove821)]⟩] (by checked_rfl)

end Representatives1248

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives12160


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 108), mark101, mark108, template498, [
      (EN.Certificate.SharedKeys.v30578, maskMove309), (EN.Certificate.SharedKeys.v31088,
      maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 109), mark101, mark109, template498, [
       (EN.Certificate.SharedKeys.v30560, maskMove309), (EN.Certificate.SharedKeys.v31070,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 110), mark101, mark110, template498, [
       (EN.Certificate.SharedKeys.v30566, maskMove309), (EN.Certificate.SharedKeys.v31076,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 111), mark101, mark111, template498, [
       (EN.Certificate.SharedKeys.v30571, maskMove309), (EN.Certificate.SharedKeys.v31081,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 157), mark101, mark157, template499, [
       (EN.Certificate.SharedKeys.v31394, maskMove449), (EN.Certificate.SharedKeys.v31756,
       maskMove1085)]⟩,
     ⟨(blockIndex 101), (blockIndex 158), mark101, mark158, template499, [
       (EN.Certificate.SharedKeys.v31395, maskMove449), (EN.Certificate.SharedKeys.v31757,
       maskMove1085)]⟩,
     ⟨(blockIndex 101), (blockIndex 159), mark101, mark159, template499, [
       (EN.Certificate.SharedKeys.v31396, maskMove449), (EN.Certificate.SharedKeys.v31758,
       maskMove1085)]⟩,
     ⟨(blockIndex 101), (blockIndex 160), mark101, mark160, template500, [
       (EN.Certificate.SharedKeys.v31424, maskMove450), (EN.Certificate.SharedKeys.v31788,
       maskMove1086)]⟩,
     ⟨(blockIndex 101), (blockIndex 161), mark101, mark161, template500, [
       (EN.Certificate.SharedKeys.v31433, maskMove450), (EN.Certificate.SharedKeys.v31798,
       maskMove1086)]⟩,
     ⟨(blockIndex 101), (blockIndex 162), mark101, mark162, template500, [
       (EN.Certificate.SharedKeys.v31441, maskMove450), (EN.Certificate.SharedKeys.v31807,
       maskMove1086)]⟩,
     ⟨(blockIndex 101), (blockIndex 163), mark101, mark163, template500, [
       (EN.Certificate.SharedKeys.v31414, maskMove450), (EN.Certificate.SharedKeys.v31777,
       maskMove1086)]⟩,
     ⟨(blockIndex 101), (blockIndex 164), mark101, mark164, template500, [
       (EN.Certificate.SharedKeys.v31466, maskMove450), (EN.Certificate.SharedKeys.v31840,
       maskMove1086)]⟩,
     ⟨(blockIndex 101), (blockIndex 165), mark101, mark165, template500, [
       (EN.Certificate.SharedKeys.v31448, maskMove450), (EN.Certificate.SharedKeys.v31822,
       maskMove1086)]⟩,
     ⟨(blockIndex 101), (blockIndex 166), mark101, mark166, template500, [
       (EN.Certificate.SharedKeys.v31454, maskMove450), (EN.Certificate.SharedKeys.v31828,
       maskMove1086)]⟩,
     ⟨(blockIndex 101), (blockIndex 167), mark101, mark167, template500, [
       (EN.Certificate.SharedKeys.v31459, maskMove450), (EN.Certificate.SharedKeys.v31833,
       maskMove1086)]⟩,
     ⟨(blockIndex 101), (blockIndex 168), mark101, mark168, template501, [
       (EN.Certificate.SharedKeys.v32133, maskMove584), (EN.Certificate.SharedKeys.v32593,
       maskMove1267)]⟩,
     ⟨(blockIndex 101), (blockIndex 169), mark101, mark169, template501, [
       (EN.Certificate.SharedKeys.v32140, maskMove585), (EN.Certificate.SharedKeys.v32602,
       maskMove1267)]⟩,
     ⟨(blockIndex 101), (blockIndex 170), mark101, mark170, template501, [
       (EN.Certificate.SharedKeys.v32145, maskMove584), (EN.Certificate.SharedKeys.v32610,
       maskMove1267)]⟩,
     ⟨(blockIndex 101), (blockIndex 171), mark101, mark171, template501, [
       (EN.Certificate.SharedKeys.v32152, maskMove585), (EN.Certificate.SharedKeys.v32635,
       maskMove1267)]⟩,
     ⟨(blockIndex 101), (blockIndex 172), mark101, mark172, template501, [
       (EN.Certificate.SharedKeys.v32145, maskMove585), (EN.Certificate.SharedKeys.v32623,
       maskMove1267)]⟩,
     ⟨(blockIndex 101), (blockIndex 173), mark101, mark173, template501, [
       (EN.Certificate.SharedKeys.v32149, maskMove585), (EN.Certificate.SharedKeys.v32628,
       maskMove1267)]⟩,
     ⟨(blockIndex 101), (blockIndex 174), mark101, mark174, template502, [
       (EN.Certificate.SharedKeys.v32170, maskMove587), (EN.Certificate.SharedKeys.v32659,
       maskMove1269)]⟩,
     ⟨(blockIndex 101), (blockIndex 175), mark101, mark175, template502, [
       (EN.Certificate.SharedKeys.v32178, maskMove587), (EN.Certificate.SharedKeys.v32668,
       maskMove1269)]⟩,
     ⟨(blockIndex 101), (blockIndex 176), mark101, mark176, template502, [
       (EN.Certificate.SharedKeys.v32185, maskMove587), (EN.Certificate.SharedKeys.v32676,
       maskMove1269)]⟩,
     ⟨(blockIndex 101), (blockIndex 177), mark101, mark177, template502, [
       (EN.Certificate.SharedKeys.v32161, maskMove587), (EN.Certificate.SharedKeys.v32649,
       maskMove1269)]⟩,
     ⟨(blockIndex 101), (blockIndex 178), mark101, mark178, template502, [
       (EN.Certificate.SharedKeys.v32203, maskMove587), (EN.Certificate.SharedKeys.v32701,
       maskMove1269)]⟩,
     ⟨(blockIndex 101), (blockIndex 179), mark101, mark179, template502, [
       (EN.Certificate.SharedKeys.v32191, maskMove587), (EN.Certificate.SharedKeys.v32689,
       maskMove1269)]⟩,
     ⟨(blockIndex 101), (blockIndex 180), mark101, mark180, template502, [
       (EN.Certificate.SharedKeys.v32196, maskMove587), (EN.Certificate.SharedKeys.v32694,
       maskMove1269)]⟩,
     ⟨(blockIndex 101), (blockIndex 181), mark101, mark181, template503, [
       (EN.Certificate.SharedKeys.v33091, maskMove599), (EN.Certificate.SharedKeys.v33202,
       maskMove1277)]⟩,
     ⟨(blockIndex 101), (blockIndex 182), mark101, mark182, template503, [
       (EN.Certificate.SharedKeys.v33099, maskMove599), (EN.Certificate.SharedKeys.v33208,
       maskMove1277)]⟩,
     ⟨(blockIndex 101), (blockIndex 183), mark101, mark183, template503, [
       (EN.Certificate.SharedKeys.v33105, maskMove599), (EN.Certificate.SharedKeys.v33213,
       maskMove1277)]⟩,
     ⟨(blockIndex 101), (blockIndex 184), mark101, mark184, template503, [
       (EN.Certificate.SharedKeys.v33112, maskMove599), (EN.Certificate.SharedKeys.v33220,
       maskMove1277)]⟩] (by checked_rfl)

end Representatives12160

namespace Representatives12192


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 185), mark101, mark185, template503, [
      (EN.Certificate.SharedKeys.v33091, maskMove600), (EN.Certificate.SharedKeys.v33178,
      maskMove1277)]⟩,
     ⟨(blockIndex 101), (blockIndex 186), mark101, mark186, template503, [
       (EN.Certificate.SharedKeys.v33099, maskMove600), (EN.Certificate.SharedKeys.v33187,
       maskMove1277)]⟩,
     ⟨(blockIndex 101), (blockIndex 187), mark101, mark187, template503, [
       (EN.Certificate.SharedKeys.v33105, maskMove600), (EN.Certificate.SharedKeys.v33195,
       maskMove1277)]⟩,
     ⟨(blockIndex 101), (blockIndex 188), mark101, mark188, template504, [
       (EN.Certificate.SharedKeys.v33133, maskMove602), (EN.Certificate.SharedKeys.v33280,
       maskMove1280)]⟩,
     ⟨(blockIndex 101), (blockIndex 189), mark101, mark189, template504, [
       (EN.Certificate.SharedKeys.v33141, maskMove602), (EN.Certificate.SharedKeys.v33286,
       maskMove1280)]⟩,
     ⟨(blockIndex 101), (blockIndex 190), mark101, mark190, template504, [
       (EN.Certificate.SharedKeys.v33147, maskMove602), (EN.Certificate.SharedKeys.v33291,
       maskMove1280)]⟩,
     ⟨(blockIndex 101), (blockIndex 191), mark101, mark191, template504, [
       (EN.Certificate.SharedKeys.v33123, maskMove602), (EN.Certificate.SharedKeys.v33235,
       maskMove1280)]⟩,
     ⟨(blockIndex 101), (blockIndex 192), mark101, mark192, template504, [
       (EN.Certificate.SharedKeys.v33154, maskMove602), (EN.Certificate.SharedKeys.v33298,
       maskMove1280)]⟩,
     ⟨(blockIndex 101), (blockIndex 193), mark101, mark193, template504, [
       (EN.Certificate.SharedKeys.v33133, maskMove603), (EN.Certificate.SharedKeys.v33256,
       maskMove1280)]⟩,
     ⟨(blockIndex 101), (blockIndex 194), mark101, mark194, template504, [
       (EN.Certificate.SharedKeys.v33141, maskMove603), (EN.Certificate.SharedKeys.v33265,
       maskMove1280)]⟩,
     ⟨(blockIndex 101), (blockIndex 195), mark101, mark195, template504, [
       (EN.Certificate.SharedKeys.v33147, maskMove603), (EN.Certificate.SharedKeys.v33273,
       maskMove1280)]⟩,
     ⟨(blockIndex 101), (blockIndex 196), mark101, mark196, template505, [
       (EN.Certificate.SharedKeys.v33312, maskMove633), (EN.Certificate.SharedKeys.v33415,
       maskMove1313)]⟩,
     ⟨(blockIndex 101), (blockIndex 197), mark101, mark197, template505, [
       (EN.Certificate.SharedKeys.v33320, maskMove633), (EN.Certificate.SharedKeys.v33421,
       maskMove1313)]⟩,
     ⟨(blockIndex 101), (blockIndex 198), mark101, mark198, template505, [
       (EN.Certificate.SharedKeys.v33326, maskMove633), (EN.Certificate.SharedKeys.v33426,
       maskMove1313)]⟩,
     ⟨(blockIndex 101), (blockIndex 199), mark101, mark199, template505, [
       (EN.Certificate.SharedKeys.v33332, maskMove634), (EN.Certificate.SharedKeys.v33433,
       maskMove1313)]⟩,
     ⟨(blockIndex 101), (blockIndex 200), mark101, mark200, template505, [
       (EN.Certificate.SharedKeys.v33311, maskMove634), (EN.Certificate.SharedKeys.v33391,
       maskMove1313)]⟩,
     ⟨(blockIndex 101), (blockIndex 201), mark101, mark201, template505, [
       (EN.Certificate.SharedKeys.v33319, maskMove634), (EN.Certificate.SharedKeys.v33400,
       maskMove1313)]⟩,
     ⟨(blockIndex 101), (blockIndex 202), mark101, mark202, template505, [
       (EN.Certificate.SharedKeys.v33325, maskMove634), (EN.Certificate.SharedKeys.v33408,
       maskMove1313)]⟩,
     ⟨(blockIndex 101), (blockIndex 203), mark101, mark203, template506, [
       (EN.Certificate.SharedKeys.v33350, maskMove636), (EN.Certificate.SharedKeys.v33493,
       maskMove1316)]⟩,
     ⟨(blockIndex 101), (blockIndex 204), mark101, mark204, template506, [
       (EN.Certificate.SharedKeys.v33358, maskMove636), (EN.Certificate.SharedKeys.v33499,
       maskMove1316)]⟩,
     ⟨(blockIndex 101), (blockIndex 205), mark101, mark205, template506, [
       (EN.Certificate.SharedKeys.v33364, maskMove636), (EN.Certificate.SharedKeys.v33504,
       maskMove1316)]⟩,
     ⟨(blockIndex 101), (blockIndex 206), mark101, mark206, template506, [
       (EN.Certificate.SharedKeys.v33340, maskMove637), (EN.Certificate.SharedKeys.v33448,
       maskMove1316)]⟩,
     ⟨(blockIndex 101), (blockIndex 207), mark101, mark207, template506, [
       (EN.Certificate.SharedKeys.v33370, maskMove637), (EN.Certificate.SharedKeys.v33511,
       maskMove1316)]⟩,
     ⟨(blockIndex 101), (blockIndex 208), mark101, mark208, template506, [
       (EN.Certificate.SharedKeys.v33349, maskMove637), (EN.Certificate.SharedKeys.v33469,
       maskMove1316)]⟩,
     ⟨(blockIndex 101), (blockIndex 209), mark101, mark209, template506, [
       (EN.Certificate.SharedKeys.v33357, maskMove637), (EN.Certificate.SharedKeys.v33478,
       maskMove1316)]⟩,
     ⟨(blockIndex 101), (blockIndex 210), mark101, mark210, template506, [
       (EN.Certificate.SharedKeys.v33363, maskMove637), (EN.Certificate.SharedKeys.v33486,
       maskMove1316)]⟩,
     ⟨(blockIndex 101), (blockIndex 211), mark101, mark211, template507, [
       (EN.Certificate.SharedKeys.v33559, maskMove645), (EN.Certificate.SharedKeys.v33715,
       maskMove1325)]⟩,
     ⟨(blockIndex 101), (blockIndex 212), mark101, mark212, template507, [
       (EN.Certificate.SharedKeys.v33565, maskMove645), (EN.Certificate.SharedKeys.v33721,
       maskMove1325)]⟩,
     ⟨(blockIndex 101), (blockIndex 213), mark101, mark213, template507, [
       (EN.Certificate.SharedKeys.v33570, maskMove645), (EN.Certificate.SharedKeys.v33726,
       maskMove1325)]⟩,
     ⟨(blockIndex 101), (blockIndex 214), mark101, mark214, template507, [
       (EN.Certificate.SharedKeys.v33577, maskMove645), (EN.Certificate.SharedKeys.v33733,
       maskMove1325)]⟩,
     ⟨(blockIndex 101), (blockIndex 215), mark101, mark215, template507, [
       (EN.Certificate.SharedKeys.v33525, maskMove645), (EN.Certificate.SharedKeys.v33681,
       maskMove1325)]⟩,
     ⟨(blockIndex 101), (blockIndex 216), mark101, mark216, template507, [
       (EN.Certificate.SharedKeys.v33535, maskMove645), (EN.Certificate.SharedKeys.v33691,
       maskMove1325)]⟩] (by checked_rfl)

end Representatives12192

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives12224


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 217), mark101, mark217, template507, [
      (EN.Certificate.SharedKeys.v33544, maskMove645), (EN.Certificate.SharedKeys.v33700,
      maskMove1325)]⟩,
     ⟨(blockIndex 101), (blockIndex 218), mark101, mark218, template507, [
       (EN.Certificate.SharedKeys.v33552, maskMove645), (EN.Certificate.SharedKeys.v33708,
       maskMove1325)]⟩,
     ⟨(blockIndex 101), (blockIndex 219), mark101, mark219, template508, [
       (EN.Certificate.SharedKeys.v33637, maskMove647), (EN.Certificate.SharedKeys.v33806,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 220), mark101, mark220, template508, [
       (EN.Certificate.SharedKeys.v33643, maskMove647), (EN.Certificate.SharedKeys.v33812,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 221), mark101, mark221, template508, [
       (EN.Certificate.SharedKeys.v33648, maskMove647), (EN.Certificate.SharedKeys.v33817,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 222), mark101, mark222, template508, [
       (EN.Certificate.SharedKeys.v33592, maskMove647), (EN.Certificate.SharedKeys.v33749,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 223), mark101, mark223, template508, [
       (EN.Certificate.SharedKeys.v33655, maskMove647), (EN.Certificate.SharedKeys.v33824,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 224), mark101, mark224, template508, [
       (EN.Certificate.SharedKeys.v33603, maskMove647), (EN.Certificate.SharedKeys.v33772,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 225), mark101, mark225, template508, [
       (EN.Certificate.SharedKeys.v33613, maskMove647), (EN.Certificate.SharedKeys.v33782,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 226), mark101, mark226, template508, [
       (EN.Certificate.SharedKeys.v33622, maskMove647), (EN.Certificate.SharedKeys.v33791,
       maskMove1327)]⟩,
     ⟨(blockIndex 101), (blockIndex 227), mark101, mark227, template508, [
       (EN.Certificate.SharedKeys.v33630, maskMove647), (EN.Certificate.SharedKeys.v33799,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 102), mark102, mark102, template497, [
       (EN.Certificate.SharedKeys.v30512, maskMove307), (EN.Certificate.SharedKeys.v31010,
       maskMove961)]⟩,
     ⟨(blockIndex 102), (blockIndex 103), mark102, mark103, template497, [
       (EN.Certificate.SharedKeys.v30513, maskMove307), (EN.Certificate.SharedKeys.v31011,
       maskMove961)]⟩,
     ⟨(blockIndex 102), (blockIndex 104), mark102, mark104, template498, [
       (EN.Certificate.SharedKeys.v30537, maskMove309), (EN.Certificate.SharedKeys.v31037,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 105), mark102, mark105, template498, [
       (EN.Certificate.SharedKeys.v30546, maskMove309), (EN.Certificate.SharedKeys.v31047,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 106), mark102, mark106, template498, [
       (EN.Certificate.SharedKeys.v30554, maskMove309), (EN.Certificate.SharedKeys.v31056,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 107), mark102, mark107, template498, [
       (EN.Certificate.SharedKeys.v30527, maskMove309), (EN.Certificate.SharedKeys.v31026,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 108), mark102, mark108, template498, [
       (EN.Certificate.SharedKeys.v30581, maskMove309), (EN.Certificate.SharedKeys.v31091,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 109), mark102, mark109, template498, [
       (EN.Certificate.SharedKeys.v30561, maskMove309), (EN.Certificate.SharedKeys.v31071,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 110), mark102, mark110, template498, [
       (EN.Certificate.SharedKeys.v30567, maskMove309), (EN.Certificate.SharedKeys.v31077,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 111), mark102, mark111, template498, [
       (EN.Certificate.SharedKeys.v30572, maskMove309), (EN.Certificate.SharedKeys.v31082,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 158), mark102, mark158, template499, [
       (EN.Certificate.SharedKeys.v31400, maskMove449), (EN.Certificate.SharedKeys.v31762,
       maskMove1085)]⟩,
     ⟨(blockIndex 102), (blockIndex 159), mark102, mark159, template499, [
       (EN.Certificate.SharedKeys.v31401, maskMove449), (EN.Certificate.SharedKeys.v31763,
       maskMove1085)]⟩,
     ⟨(blockIndex 102), (blockIndex 160), mark102, mark160, template500, [
       (EN.Certificate.SharedKeys.v31425, maskMove450), (EN.Certificate.SharedKeys.v31789,
       maskMove1086)]⟩,
     ⟨(blockIndex 102), (blockIndex 161), mark102, mark161, template500, [
       (EN.Certificate.SharedKeys.v31434, maskMove450), (EN.Certificate.SharedKeys.v31799,
       maskMove1086)]⟩,
     ⟨(blockIndex 102), (blockIndex 162), mark102, mark162, template500, [
       (EN.Certificate.SharedKeys.v31442, maskMove450), (EN.Certificate.SharedKeys.v31808,
       maskMove1086)]⟩,
     ⟨(blockIndex 102), (blockIndex 163), mark102, mark163, template500, [
       (EN.Certificate.SharedKeys.v31415, maskMove450), (EN.Certificate.SharedKeys.v31778,
       maskMove1086)]⟩,
     ⟨(blockIndex 102), (blockIndex 164), mark102, mark164, template500, [
       (EN.Certificate.SharedKeys.v31469, maskMove450), (EN.Certificate.SharedKeys.v31843,
       maskMove1086)]⟩,
     ⟨(blockIndex 102), (blockIndex 165), mark102, mark165, template500, [
       (EN.Certificate.SharedKeys.v31449, maskMove450), (EN.Certificate.SharedKeys.v31823,
       maskMove1086)]⟩,
     ⟨(blockIndex 102), (blockIndex 166), mark102, mark166, template500, [
       (EN.Certificate.SharedKeys.v31455, maskMove450), (EN.Certificate.SharedKeys.v31829,
       maskMove1086)]⟩,
     ⟨(blockIndex 102), (blockIndex 167), mark102, mark167, template500, [
       (EN.Certificate.SharedKeys.v31460, maskMove450), (EN.Certificate.SharedKeys.v31834,
       maskMove1086)]⟩,
     ⟨(blockIndex 102), (blockIndex 168), mark102, mark168, template501, [
       (EN.Certificate.SharedKeys.v32134, maskMove584), (EN.Certificate.SharedKeys.v32594,
       maskMove1267)]⟩] (by checked_rfl)

end Representatives12224

namespace Representatives12256


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 102), (blockIndex 169), mark102, mark169, template501, [
      (EN.Certificate.SharedKeys.v32141, maskMove584), (EN.Certificate.SharedKeys.v32603,
      maskMove1267)]⟩,
     ⟨(blockIndex 102), (blockIndex 170), mark102, mark170, template501, [
       (EN.Certificate.SharedKeys.v32146, maskMove584), (EN.Certificate.SharedKeys.v32611,
       maskMove1267)]⟩,
     ⟨(blockIndex 102), (blockIndex 171), mark102, mark171, template501, [
       (EN.Certificate.SharedKeys.v32154, maskMove585), (EN.Certificate.SharedKeys.v32638,
       maskMove1267)]⟩,
     ⟨(blockIndex 102), (blockIndex 172), mark102, mark172, template501, [
       (EN.Certificate.SharedKeys.v32147, maskMove585), (EN.Certificate.SharedKeys.v32624,
       maskMove1267)]⟩,
     ⟨(blockIndex 102), (blockIndex 173), mark102, mark173, template501, [
       (EN.Certificate.SharedKeys.v32150, maskMove584), (EN.Certificate.SharedKeys.v32629,
       maskMove1267)]⟩,
     ⟨(blockIndex 102), (blockIndex 174), mark102, mark174, template502, [
       (EN.Certificate.SharedKeys.v32171, maskMove587), (EN.Certificate.SharedKeys.v32660,
       maskMove1269)]⟩,
     ⟨(blockIndex 102), (blockIndex 175), mark102, mark175, template502, [
       (EN.Certificate.SharedKeys.v32179, maskMove587), (EN.Certificate.SharedKeys.v32669,
       maskMove1269)]⟩,
     ⟨(blockIndex 102), (blockIndex 176), mark102, mark176, template502, [
       (EN.Certificate.SharedKeys.v32186, maskMove587), (EN.Certificate.SharedKeys.v32677,
       maskMove1269)]⟩,
     ⟨(blockIndex 102), (blockIndex 177), mark102, mark177, template502, [
       (EN.Certificate.SharedKeys.v32162, maskMove587), (EN.Certificate.SharedKeys.v32650,
       maskMove1269)]⟩,
     ⟨(blockIndex 102), (blockIndex 178), mark102, mark178, template502, [
       (EN.Certificate.SharedKeys.v32206, maskMove587), (EN.Certificate.SharedKeys.v32704,
       maskMove1269)]⟩,
     ⟨(blockIndex 102), (blockIndex 179), mark102, mark179, template502, [
       (EN.Certificate.SharedKeys.v32192, maskMove587), (EN.Certificate.SharedKeys.v32690,
       maskMove1269)]⟩,
     ⟨(blockIndex 102), (blockIndex 180), mark102, mark180, template502, [
       (EN.Certificate.SharedKeys.v32197, maskMove587), (EN.Certificate.SharedKeys.v32695,
       maskMove1269)]⟩,
     ⟨(blockIndex 102), (blockIndex 181), mark102, mark181, template503, [
       (EN.Certificate.SharedKeys.v33092, maskMove599), (EN.Certificate.SharedKeys.v33203,
       maskMove1277)]⟩,
     ⟨(blockIndex 102), (blockIndex 182), mark102, mark182, template503, [
       (EN.Certificate.SharedKeys.v33100, maskMove599), (EN.Certificate.SharedKeys.v33209,
       maskMove1277)]⟩,
     ⟨(blockIndex 102), (blockIndex 183), mark102, mark183, template503, [
       (EN.Certificate.SharedKeys.v33106, maskMove599), (EN.Certificate.SharedKeys.v33214,
       maskMove1277)]⟩,
     ⟨(blockIndex 102), (blockIndex 184), mark102, mark184, template503, [
       (EN.Certificate.SharedKeys.v33115, maskMove599), (EN.Certificate.SharedKeys.v33223,
       maskMove1277)]⟩,
     ⟨(blockIndex 102), (blockIndex 185), mark102, mark185, template503, [
       (EN.Certificate.SharedKeys.v33092, maskMove600), (EN.Certificate.SharedKeys.v33179,
       maskMove1277)]⟩,
     ⟨(blockIndex 102), (blockIndex 186), mark102, mark186, template503, [
       (EN.Certificate.SharedKeys.v33100, maskMove600), (EN.Certificate.SharedKeys.v33188,
       maskMove1277)]⟩,
     ⟨(blockIndex 102), (blockIndex 187), mark102, mark187, template503, [
       (EN.Certificate.SharedKeys.v33106, maskMove600), (EN.Certificate.SharedKeys.v33196,
       maskMove1277)]⟩,
     ⟨(blockIndex 102), (blockIndex 188), mark102, mark188, template504, [
       (EN.Certificate.SharedKeys.v33134, maskMove602), (EN.Certificate.SharedKeys.v33281,
       maskMove1280)]⟩,
     ⟨(blockIndex 102), (blockIndex 189), mark102, mark189, template504, [
       (EN.Certificate.SharedKeys.v33142, maskMove602), (EN.Certificate.SharedKeys.v33287,
       maskMove1280)]⟩,
     ⟨(blockIndex 102), (blockIndex 190), mark102, mark190, template504, [
       (EN.Certificate.SharedKeys.v33148, maskMove602), (EN.Certificate.SharedKeys.v33292,
       maskMove1280)]⟩,
     ⟨(blockIndex 102), (blockIndex 191), mark102, mark191, template504, [
       (EN.Certificate.SharedKeys.v33124, maskMove602), (EN.Certificate.SharedKeys.v33236,
       maskMove1280)]⟩,
     ⟨(blockIndex 102), (blockIndex 192), mark102, mark192, template504, [
       (EN.Certificate.SharedKeys.v33157, maskMove602), (EN.Certificate.SharedKeys.v33301,
       maskMove1280)]⟩,
     ⟨(blockIndex 102), (blockIndex 193), mark102, mark193, template504, [
       (EN.Certificate.SharedKeys.v33134, maskMove603), (EN.Certificate.SharedKeys.v33257,
       maskMove1280)]⟩,
     ⟨(blockIndex 102), (blockIndex 194), mark102, mark194, template504, [
       (EN.Certificate.SharedKeys.v33142, maskMove603), (EN.Certificate.SharedKeys.v33266,
       maskMove1280)]⟩,
     ⟨(blockIndex 102), (blockIndex 195), mark102, mark195, template504, [
       (EN.Certificate.SharedKeys.v33148, maskMove603), (EN.Certificate.SharedKeys.v33274,
       maskMove1280)]⟩,
     ⟨(blockIndex 102), (blockIndex 196), mark102, mark196, template505, [
       (EN.Certificate.SharedKeys.v33311, maskMove633), (EN.Certificate.SharedKeys.v33416,
       maskMove1313)]⟩,
     ⟨(blockIndex 102), (blockIndex 197), mark102, mark197, template505, [
       (EN.Certificate.SharedKeys.v33319, maskMove633), (EN.Certificate.SharedKeys.v33422,
       maskMove1313)]⟩,
     ⟨(blockIndex 102), (blockIndex 198), mark102, mark198, template505, [
       (EN.Certificate.SharedKeys.v33325, maskMove633), (EN.Certificate.SharedKeys.v33427,
       maskMove1313)]⟩,
     ⟨(blockIndex 102), (blockIndex 199), mark102, mark199, template505, [
       (EN.Certificate.SharedKeys.v33332, maskMove633), (EN.Certificate.SharedKeys.v33436,
       maskMove1313)]⟩,
     ⟨(blockIndex 102), (blockIndex 200), mark102, mark200, template505, [
       (EN.Certificate.SharedKeys.v33312, maskMove634), (EN.Certificate.SharedKeys.v33392,
       maskMove1313)]⟩] (by checked_rfl)

end Representatives12256

end EN.Certificate.ReplayFlagActions.Block313
end

section
namespace EN.Certificate.ReplayFlagActions.Block313

namespace Representatives12288


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 102), (blockIndex 201), mark102, mark201, template505, [
      (EN.Certificate.SharedKeys.v33320, maskMove634), (EN.Certificate.SharedKeys.v33401,
      maskMove1313)]⟩,
     ⟨(blockIndex 102), (blockIndex 202), mark102, mark202, template505, [
       (EN.Certificate.SharedKeys.v33326, maskMove634), (EN.Certificate.SharedKeys.v33409,
       maskMove1313)]⟩,
     ⟨(blockIndex 102), (blockIndex 203), mark102, mark203, template506, [
       (EN.Certificate.SharedKeys.v33349, maskMove636), (EN.Certificate.SharedKeys.v33494,
       maskMove1316)]⟩,
     ⟨(blockIndex 102), (blockIndex 204), mark102, mark204, template506, [
       (EN.Certificate.SharedKeys.v33357, maskMove636), (EN.Certificate.SharedKeys.v33500,
       maskMove1316)]⟩,
     ⟨(blockIndex 102), (blockIndex 205), mark102, mark205, template506, [
       (EN.Certificate.SharedKeys.v33363, maskMove636), (EN.Certificate.SharedKeys.v33505,
       maskMove1316)]⟩,
     ⟨(blockIndex 102), (blockIndex 206), mark102, mark206, template506, [
       (EN.Certificate.SharedKeys.v33340, maskMove636), (EN.Certificate.SharedKeys.v33449,
       maskMove1316)]⟩,
     ⟨(blockIndex 102), (blockIndex 207), mark102, mark207, template506, [
       (EN.Certificate.SharedKeys.v33370, maskMove636), (EN.Certificate.SharedKeys.v33514,
       maskMove1316)]⟩,
     ⟨(blockIndex 102), (blockIndex 208), mark102, mark208, template506, [
       (EN.Certificate.SharedKeys.v33350, maskMove637), (EN.Certificate.SharedKeys.v33470,
       maskMove1316)]⟩,
     ⟨(blockIndex 102), (blockIndex 209), mark102, mark209, template506, [
       (EN.Certificate.SharedKeys.v33358, maskMove637), (EN.Certificate.SharedKeys.v33479,
       maskMove1316)]⟩,
     ⟨(blockIndex 102), (blockIndex 210), mark102, mark210, template506, [
       (EN.Certificate.SharedKeys.v33364, maskMove637), (EN.Certificate.SharedKeys.v33487,
       maskMove1316)]⟩,
     ⟨(blockIndex 102), (blockIndex 211), mark102, mark211, template507, [
       (EN.Certificate.SharedKeys.v33560, maskMove645), (EN.Certificate.SharedKeys.v33716,
       maskMove1325)]⟩,
     ⟨(blockIndex 102), (blockIndex 212), mark102, mark212, template507, [
       (EN.Certificate.SharedKeys.v33566, maskMove645), (EN.Certificate.SharedKeys.v33722,
       maskMove1325)]⟩,
     ⟨(blockIndex 102), (blockIndex 213), mark102, mark213, template507, [
       (EN.Certificate.SharedKeys.v33571, maskMove645), (EN.Certificate.SharedKeys.v33727,
       maskMove1325)]⟩,
     ⟨(blockIndex 102), (blockIndex 214), mark102, mark214, template507, [
       (EN.Certificate.SharedKeys.v33580, maskMove645), (EN.Certificate.SharedKeys.v33736,
       maskMove1325)]⟩,
     ⟨(blockIndex 102), (blockIndex 215), mark102, mark215, template507, [
       (EN.Certificate.SharedKeys.v33526, maskMove645), (EN.Certificate.SharedKeys.v33682,
       maskMove1325)]⟩,
     ⟨(blockIndex 102), (blockIndex 216), mark102, mark216, template507, [
       (EN.Certificate.SharedKeys.v33536, maskMove645), (EN.Certificate.SharedKeys.v33692,
       maskMove1325)]⟩,
     ⟨(blockIndex 102), (blockIndex 217), mark102, mark217, template507, [
       (EN.Certificate.SharedKeys.v33545, maskMove645), (EN.Certificate.SharedKeys.v33701,
       maskMove1325)]⟩,
     ⟨(blockIndex 102), (blockIndex 218), mark102, mark218, template507, [
       (EN.Certificate.SharedKeys.v33553, maskMove645), (EN.Certificate.SharedKeys.v33709,
       maskMove1325)]⟩,
     ⟨(blockIndex 102), (blockIndex 219), mark102, mark219, template508, [
       (EN.Certificate.SharedKeys.v33638, maskMove647), (EN.Certificate.SharedKeys.v33807,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 220), mark102, mark220, template508, [
       (EN.Certificate.SharedKeys.v33644, maskMove647), (EN.Certificate.SharedKeys.v33813,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 221), mark102, mark221, template508, [
       (EN.Certificate.SharedKeys.v33649, maskMove647), (EN.Certificate.SharedKeys.v33818,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 222), mark102, mark222, template508, [
       (EN.Certificate.SharedKeys.v33593, maskMove647), (EN.Certificate.SharedKeys.v33750,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 223), mark102, mark223, template508, [
       (EN.Certificate.SharedKeys.v33658, maskMove647), (EN.Certificate.SharedKeys.v33827,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 224), mark102, mark224, template508, [
       (EN.Certificate.SharedKeys.v33604, maskMove647), (EN.Certificate.SharedKeys.v33773,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 225), mark102, mark225, template508, [
       (EN.Certificate.SharedKeys.v33614, maskMove647), (EN.Certificate.SharedKeys.v33783,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 226), mark102, mark226, template508, [
       (EN.Certificate.SharedKeys.v33623, maskMove647), (EN.Certificate.SharedKeys.v33792,
       maskMove1327)]⟩,
     ⟨(blockIndex 102), (blockIndex 227), mark102, mark227, template508, [
       (EN.Certificate.SharedKeys.v33631, maskMove647), (EN.Certificate.SharedKeys.v33800,
       maskMove1327)]⟩,
     ⟨(blockIndex 103), (blockIndex 103), mark103, mark103, template497, [
       (EN.Certificate.SharedKeys.v30516, maskMove307), (EN.Certificate.SharedKeys.v31014,
       maskMove961)]⟩,
     ⟨(blockIndex 103), (blockIndex 104), mark103, mark104, template498, [
       (EN.Certificate.SharedKeys.v30538, maskMove309), (EN.Certificate.SharedKeys.v31038,
       maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 105), mark103, mark105, template498, [
       (EN.Certificate.SharedKeys.v30547, maskMove309), (EN.Certificate.SharedKeys.v31048,
       maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 106), mark103, mark106, template498, [
       (EN.Certificate.SharedKeys.v30555, maskMove309), (EN.Certificate.SharedKeys.v31057,
       maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 107), mark103, mark107, template498, [
       (EN.Certificate.SharedKeys.v30528, maskMove309), (EN.Certificate.SharedKeys.v31027,
       maskMove963)]⟩] (by checked_rfl)

end Representatives12288

namespace Representatives12320


open EN.Certificate.ReplayGluingRows.Block313

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block313.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block313.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block313.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 103), (blockIndex 108), mark103, mark108, template498, [
      (EN.Certificate.SharedKeys.v30583, maskMove309), (EN.Certificate.SharedKeys.v31093,
      maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 109), mark103, mark109, template498, [
       (EN.Certificate.SharedKeys.v30562, maskMove309), (EN.Certificate.SharedKeys.v31072,
       maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 110), mark103, mark110, template498, [
       (EN.Certificate.SharedKeys.v30568, maskMove309), (EN.Certificate.SharedKeys.v31078,
       maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 111), mark103, mark111, template498, [
       (EN.Certificate.SharedKeys.v30573, maskMove309), (EN.Certificate.SharedKeys.v31083,
       maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 159), mark103, mark159, template499, [
       (EN.Certificate.SharedKeys.v31404, maskMove449), (EN.Certificate.SharedKeys.v31766,
       maskMove1085)]⟩,
     ⟨(blockIndex 103), (blockIndex 160), mark103, mark160, template500, [
       (EN.Certificate.SharedKeys.v31426, maskMove450), (EN.Certificate.SharedKeys.v31790,
       maskMove1086)]⟩,
     ⟨(blockIndex 103), (blockIndex 161), mark103, mark161, template500, [
       (EN.Certificate.SharedKeys.v31435, maskMove450), (EN.Certificate.SharedKeys.v31800,
       maskMove1086)]⟩,
     ⟨(blockIndex 103), (blockIndex 162), mark103, mark162, template500, [
       (EN.Certificate.SharedKeys.v31443, maskMove450), (EN.Certificate.SharedKeys.v31809,
       maskMove1086)]⟩,
     ⟨(blockIndex 103), (blockIndex 163), mark103, mark163, template500, [
       (EN.Certificate.SharedKeys.v31416, maskMove450), (EN.Certificate.SharedKeys.v31779,
       maskMove1086)]⟩,
     ⟨(blockIndex 103), (blockIndex 164), mark103, mark164, template500, [
       (EN.Certificate.SharedKeys.v31471, maskMove450), (EN.Certificate.SharedKeys.v31845,
       maskMove1086)]⟩,
     ⟨(blockIndex 103), (blockIndex 165), mark103, mark165, template500, [
       (EN.Certificate.SharedKeys.v31450, maskMove450), (EN.Certificate.SharedKeys.v31824,
       maskMove1086)]⟩,
     ⟨(blockIndex 103), (blockIndex 166), mark103, mark166, template500, [
       (EN.Certificate.SharedKeys.v31456, maskMove450), (EN.Certificate.SharedKeys.v31830,
       maskMove1086)]⟩,
     ⟨(blockIndex 103), (blockIndex 167), mark103, mark167, template500, [
       (EN.Certificate.SharedKeys.v31461, maskMove450), (EN.Certificate.SharedKeys.v31835,
       maskMove1086)]⟩,
     ⟨(blockIndex 103), (blockIndex 168), mark103, mark168, template501, [
       (EN.Certificate.SharedKeys.v32135, maskMove585), (EN.Certificate.SharedKeys.v32595,
       maskMove1267)]⟩,
     ⟨(blockIndex 103), (blockIndex 169), mark103, mark169, template501, [
       (EN.Certificate.SharedKeys.v32129, maskMove585), (EN.Certificate.SharedKeys.v32604,
       maskMove1267)]⟩,
     ⟨(blockIndex 103), (blockIndex 170), mark103, mark170, template501, [
       (EN.Certificate.SharedKeys.v32131, maskMove585), (EN.Certificate.SharedKeys.v32612,
       maskMove1267)]⟩,
     ⟨(blockIndex 103), (blockIndex 171), mark103, mark171, template501, [
       (EN.Certificate.SharedKeys.v32134, maskMove585), (EN.Certificate.SharedKeys.v32640,
       maskMove1267)]⟩,
     ⟨(blockIndex 103), (blockIndex 172), mark103, mark172, template501, [
       (EN.Certificate.SharedKeys.v32130, maskMove585), (EN.Certificate.SharedKeys.v32625,
       maskMove1267)]⟩,
     ⟨(blockIndex 103), (blockIndex 173), mark103, mark173, template501, [
       (EN.Certificate.SharedKeys.v32132, maskMove585), (EN.Certificate.SharedKeys.v32630,
       maskMove1267)]⟩,
     ⟨(blockIndex 103), (blockIndex 174), mark103, mark174, template502, [
       (EN.Certificate.SharedKeys.v32172, maskMove587), (EN.Certificate.SharedKeys.v32661,
       maskMove1269)]⟩,
     ⟨(blockIndex 103), (blockIndex 175), mark103, mark175, template502, [
       (EN.Certificate.SharedKeys.v32180, maskMove587), (EN.Certificate.SharedKeys.v32670,
       maskMove1269)]⟩,
     ⟨(blockIndex 103), (blockIndex 176), mark103, mark176, template502, [
       (EN.Certificate.SharedKeys.v32187, maskMove587), (EN.Certificate.SharedKeys.v32678,
       maskMove1269)]⟩,
     ⟨(blockIndex 103), (blockIndex 177), mark103, mark177, template502, [
       (EN.Certificate.SharedKeys.v32163, maskMove587), (EN.Certificate.SharedKeys.v32651,
       maskMove1269)]⟩,
     ⟨(blockIndex 103), (blockIndex 178), mark103, mark178, template502, [
       (EN.Certificate.SharedKeys.v32208, maskMove587), (EN.Certificate.SharedKeys.v32706,
       maskMove1269)]⟩,
     ⟨(blockIndex 103), (blockIndex 179), mark103, mark179, template502, [
       (EN.Certificate.SharedKeys.v32193, maskMove587), (EN.Certificate.SharedKeys.v32691,
       maskMove1269)]⟩,
     ⟨(blockIndex 103), (blockIndex 180), mark103, mark180, template502, [
       (EN.Certificate.SharedKeys.v32198, maskMove587), (EN.Certificate.SharedKeys.v32696,
       maskMove1269)]⟩,
     ⟨(blockIndex 103), (blockIndex 181), mark103, mark181, template503, [
       (EN.Certificate.SharedKeys.v33093, maskMove599), (EN.Certificate.SharedKeys.v33204,
       maskMove1277)]⟩,
     ⟨(blockIndex 103), (blockIndex 182), mark103, mark182, template503, [
       (EN.Certificate.SharedKeys.v33101, maskMove599), (EN.Certificate.SharedKeys.v33210,
       maskMove1277)]⟩,
     ⟨(blockIndex 103), (blockIndex 183), mark103, mark183, template503, [
       (EN.Certificate.SharedKeys.v33107, maskMove599), (EN.Certificate.SharedKeys.v33215,
       maskMove1277)]⟩,
     ⟨(blockIndex 103), (blockIndex 184), mark103, mark184, template503, [
       (EN.Certificate.SharedKeys.v33117, maskMove599), (EN.Certificate.SharedKeys.v33225,
       maskMove1277)]⟩,
     ⟨(blockIndex 103), (blockIndex 185), mark103, mark185, template503, [
       (EN.Certificate.SharedKeys.v33093, maskMove600), (EN.Certificate.SharedKeys.v33180,
       maskMove1277)]⟩,
     ⟨(blockIndex 103), (blockIndex 186), mark103, mark186, template503, [
       (EN.Certificate.SharedKeys.v33101, maskMove600), (EN.Certificate.SharedKeys.v33189,
       maskMove1277)]⟩] (by checked_rfl)

end Representatives12320

end EN.Certificate.ReplayFlagActions.Block313
end
end
end
end
