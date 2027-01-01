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
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P045

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock332.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0000


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v01446, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v01462, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), mark0, mark3, template0, [
       (EN.Certificate.SharedKeys.v01483, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), mark0, mark4, template0, [
       (EN.Certificate.SharedKeys.v01499, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), mark0, mark6, template1, [
       (EN.Certificate.SharedKeys.v01457, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), mark0, mark7, template2, [
       (EN.Certificate.SharedKeys.v04127, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), mark0, mark8, template1, [
       (EN.Certificate.SharedKeys.v01477, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), mark0, mark9, template2, [
       (EN.Certificate.SharedKeys.v04132, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), mark0, mark12, template1, [
       (EN.Certificate.SharedKeys.v01494, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), mark0, mark13, template2, [
       (EN.Certificate.SharedKeys.v04138, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), mark0, mark14, template2, [
       (EN.Certificate.SharedKeys.v04138, maskMove3)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), mark0, mark15, template1, [
       (EN.Certificate.SharedKeys.v01514, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), mark0, mark16, template2, [
       (EN.Certificate.SharedKeys.v04144, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), mark0, mark19, template3, [
       (EN.Certificate.SharedKeys.v01453, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), mark0, mark20, template4, [
       (EN.Certificate.SharedKeys.v04255, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), mark0, mark21, template3, [
       (EN.Certificate.SharedKeys.v01472, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), mark0, mark22, template4, [
       (EN.Certificate.SharedKeys.v04259, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), mark0, mark25, template3, [
       (EN.Certificate.SharedKeys.v01490, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), mark0, mark26, template4, [
       (EN.Certificate.SharedKeys.v04266, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), mark0, mark27, template3, [
       (EN.Certificate.SharedKeys.v01509, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), mark0, mark28, template4, [
       (EN.Certificate.SharedKeys.v04259, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), mark0, mark31, template4, [
       (EN.Certificate.SharedKeys.v04266, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 32), mark0, mark32, template5, [
       (EN.Certificate.SharedKeys.v04372, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), mark0, mark33, template5, [
       (EN.Certificate.SharedKeys.v04377, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), mark0, mark35, template5, [
       (EN.Certificate.SharedKeys.v04383, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), mark0, mark36, template5, [
       (EN.Certificate.SharedKeys.v04377, maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), mark0, mark37, template5, [
       (EN.Certificate.SharedKeys.v04388, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), mark0, mark39, template5, [
       (EN.Certificate.SharedKeys.v04388, maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), mark0, mark40, template6, [
       (EN.Certificate.SharedKeys.v01449, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template7, [
       (EN.Certificate.SharedKeys.v05262, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), mark0, mark42, template6, [
       (EN.Certificate.SharedKeys.v01468, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), mark0, mark43, template7, [
       (EN.Certificate.SharedKeys.v05220, maskMove16)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0032


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 44), mark0, mark44, template6, [
      (EN.Certificate.SharedKeys.v01465, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), mark0, mark45, template7, [
       (EN.Certificate.SharedKeys.v05269, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template6, [
       (EN.Certificate.SharedKeys.v01486, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template7, [
       (EN.Certificate.SharedKeys.v05276, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), mark0, mark48, template6, [
       (EN.Certificate.SharedKeys.v01505, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), mark0, mark49, template7, [
       (EN.Certificate.SharedKeys.v05283, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), mark0, mark50, template6, [
       (EN.Certificate.SharedKeys.v01502, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), mark0, mark51, template7, [
       (EN.Certificate.SharedKeys.v05297, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), mark0, mark52, template7, [
       (EN.Certificate.SharedKeys.v05290, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), mark0, mark53, template8, [
       (EN.Certificate.SharedKeys.v05686, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), mark0, mark54, template8, [
       (EN.Certificate.SharedKeys.v05693, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), mark0, mark55, template8, [
       (EN.Certificate.SharedKeys.v05705, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), mark0, mark56, template8, [
       (EN.Certificate.SharedKeys.v05712, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), mark0, mark57, template8, [
       (EN.Certificate.SharedKeys.v05698, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), mark0, mark58, template8, [
       (EN.Certificate.SharedKeys.v05719, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), mark0, mark59, template8, [
       (EN.Certificate.SharedKeys.v05726, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), mark0, mark60, template8, [
       (EN.Certificate.SharedKeys.v05733, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), mark0, mark61, template9, [
       (EN.Certificate.SharedKeys.v06403, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), mark0, mark62, template9, [
       (EN.Certificate.SharedKeys.v06410, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), mark0, mark63, template9, [
       (EN.Certificate.SharedKeys.v06417, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), mark0, mark64, template9, [
       (EN.Certificate.SharedKeys.v06424, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), mark0, mark65, template9, [
       (EN.Certificate.SharedKeys.v06431, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), mark0, mark66, template9, [
       (EN.Certificate.SharedKeys.v06445, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), mark0, mark67, template9, [
       (EN.Certificate.SharedKeys.v06438, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), mark0, mark68, template9, [
       (EN.Certificate.SharedKeys.v06452, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), mark0, mark69, template10, [
       (EN.Certificate.SharedKeys.v06811, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), mark0, mark70, template10, [
       (EN.Certificate.SharedKeys.v06817, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), mark0, mark71, template10, [
       (EN.Certificate.SharedKeys.v06824, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), mark0, mark72, template10, [
       (EN.Certificate.SharedKeys.v06830, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), mark0, mark73, template10, [
       (EN.Certificate.SharedKeys.v06817, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), mark0, mark74, template10, [
       (EN.Certificate.SharedKeys.v06836, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 75), mark0, mark75, template10, [
       (EN.Certificate.SharedKeys.v06843, maskMove20)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0032
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0064


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 76), mark0, mark76, template10, [
      (EN.Certificate.SharedKeys.v06836, maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), mark0, mark77, template10, [
       (EN.Certificate.SharedKeys.v06849, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), mark0, mark116, template11, [
       (EN.Certificate.SharedKeys.v08392, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), mark0, mark117, template11, [
       (EN.Certificate.SharedKeys.v08350, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), mark0, mark119, template11, [
       (EN.Certificate.SharedKeys.v08398, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 120), mark0, mark120, template11, [
       (EN.Certificate.SharedKeys.v08404, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), mark0, mark122, template11, [
       (EN.Certificate.SharedKeys.v08411, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), mark0, mark124, template12, [
       (EN.Certificate.SharedKeys.v08478, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), mark0, mark125, template12, [
       (EN.Certificate.SharedKeys.v08489, maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), mark0, mark127, template12, [
       (EN.Certificate.SharedKeys.v08494, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 128), mark0, mark128, template12, [
       (EN.Certificate.SharedKeys.v08484, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), mark0, mark129, template12, [
       (EN.Certificate.SharedKeys.v08500, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), mark0, mark131, template12, [
       (EN.Certificate.SharedKeys.v08507, maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 133), mark0, mark133, template13, [
       (EN.Certificate.SharedKeys.v09178, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 134), mark0, mark134, template13, [
       (EN.Certificate.SharedKeys.v09184, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 136), mark0, mark136, template13, [
       (EN.Certificate.SharedKeys.v09191, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 137), mark0, mark137, template13, [
       (EN.Certificate.SharedKeys.v09203, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 139), mark0, mark139, template13, [
       (EN.Certificate.SharedKeys.v09197, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 140), mark0, mark140, template13, [
       (EN.Certificate.SharedKeys.v09210, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), mark0, mark142, template14, [
       (EN.Certificate.SharedKeys.v09358, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 143), mark0, mark143, template14, [
       (EN.Certificate.SharedKeys.v09369, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), mark0, mark145, template14, [
       (EN.Certificate.SharedKeys.v09376, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 146), mark0, mark146, template14, [
       (EN.Certificate.SharedKeys.v09364, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 147), mark0, mark147, template14, [
       (EN.Certificate.SharedKeys.v09388, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), mark0, mark149, template14, [
       (EN.Certificate.SharedKeys.v09382, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 150), mark0, mark150, template14, [
       (EN.Certificate.SharedKeys.v09395, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 152), mark0, mark152, template15, [
       (EN.Certificate.SharedKeys.v01447, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 153), mark0, mark153, template16, [
       (EN.Certificate.SharedKeys.v07097, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 154), mark0, mark154, template15, [
       (EN.Certificate.SharedKeys.v01463, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 155), mark0, mark155, template16, [
       (EN.Certificate.SharedKeys.v07109, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 158), mark0, mark158, template15, [
       (EN.Certificate.SharedKeys.v01484, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 159), mark0, mark159, template16, [
       (EN.Certificate.SharedKeys.v07103, maskMove44)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0064
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0096


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 160), mark0, mark160, template15, [
      (EN.Certificate.SharedKeys.v01500, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 161), mark0, mark161, template16, [
       (EN.Certificate.SharedKeys.v07116, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 164), mark0, mark164, template16, [
       (EN.Certificate.SharedKeys.v07123, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 165), mark0, mark165, template17, [
       (EN.Certificate.SharedKeys.v07297, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 166), mark0, mark166, template17, [
       (EN.Certificate.SharedKeys.v07308, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 168), mark0, mark168, template17, [
       (EN.Certificate.SharedKeys.v07302, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 169), mark0, mark169, template17, [
       (EN.Certificate.SharedKeys.v07302, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 170), mark0, mark170, template17, [
       (EN.Certificate.SharedKeys.v07314, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 172), mark0, mark172, template17, [
       (EN.Certificate.SharedKeys.v07320, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 173), mark0, mark173, template18, [
       (EN.Certificate.SharedKeys.v07627, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 174), mark0, mark174, template18, [
       (EN.Certificate.SharedKeys.v07637, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 176), mark0, mark176, template18, [
       (EN.Certificate.SharedKeys.v07631, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 177), mark0, mark177, template18, [
       (EN.Certificate.SharedKeys.v07637, maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 179), mark0, mark179, template18, [
       (EN.Certificate.SharedKeys.v07631, maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 180), mark0, mark180, template18, [
       (EN.Certificate.SharedKeys.v07644, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 181), mark0, mark181, template19, [
       (EN.Certificate.SharedKeys.v07867, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 182), mark0, mark182, template19, [
       (EN.Certificate.SharedKeys.v07885, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 184), mark0, mark184, template19, [
       (EN.Certificate.SharedKeys.v07879, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 185), mark0, mark185, template19, [
       (EN.Certificate.SharedKeys.v07873, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 186), mark0, mark186, template19, [
       (EN.Certificate.SharedKeys.v07898, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 188), mark0, mark188, template19, [
       (EN.Certificate.SharedKeys.v07892, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 189), mark0, mark189, template19, [
       (EN.Certificate.SharedKeys.v07905, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 190), mark0, mark190, template20, [
       (EN.Certificate.SharedKeys.v09799, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 191), mark0, mark191, template20, [
       (EN.Certificate.SharedKeys.v09806, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 192), mark0, mark192, template20, [
       (EN.Certificate.SharedKeys.v09820, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 193), mark0, mark193, template20, [
       (EN.Certificate.SharedKeys.v09813, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 194), mark0, mark194, template20, [
       (EN.Certificate.SharedKeys.v09827, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 195), mark0, mark195, template20, [
       (EN.Certificate.SharedKeys.v09834, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 196), mark0, mark196, template20, [
       (EN.Certificate.SharedKeys.v09841, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 197), mark0, mark197, template20, [
       (EN.Certificate.SharedKeys.v09848, maskMove56)]⟩,
     ⟨(blockIndex 0), (blockIndex 198), mark0, mark198, template21, [
       (EN.Certificate.SharedKeys.v10051, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 199), mark0, mark199, template21, [
       (EN.Certificate.SharedKeys.v10063, maskMove57)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0096
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0128


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 200), mark0, mark200, template21, [
      (EN.Certificate.SharedKeys.v10077, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 201), mark0, mark201, template21, [
       (EN.Certificate.SharedKeys.v10070, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 202), mark0, mark202, template21, [
       (EN.Certificate.SharedKeys.v10058, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 203), mark0, mark203, template21, [
       (EN.Certificate.SharedKeys.v10084, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 204), mark0, mark204, template21, [
       (EN.Certificate.SharedKeys.v10091, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 205), mark0, mark205, template21, [
       (EN.Certificate.SharedKeys.v10098, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 206), mark0, mark206, template21, [
       (EN.Certificate.SharedKeys.v10105, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 207), mark0, mark207, template22, [
       (EN.Certificate.SharedKeys.v10411, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 208), mark0, mark208, template22, [
       (EN.Certificate.SharedKeys.v10418, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 209), mark0, mark209, template22, [
       (EN.Certificate.SharedKeys.v10432, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 210), mark0, mark210, template22, [
       (EN.Certificate.SharedKeys.v10425, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 211), mark0, mark211, template22, [
       (EN.Certificate.SharedKeys.v10446, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 212), mark0, mark212, template22, [
       (EN.Certificate.SharedKeys.v10453, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 213), mark0, mark213, template22, [
       (EN.Certificate.SharedKeys.v10439, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 214), mark0, mark214, template22, [
       (EN.Certificate.SharedKeys.v10460, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 215), mark0, mark215, template22, [
       (EN.Certificate.SharedKeys.v10467, maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 216), mark0, mark216, template23, [
       (EN.Certificate.SharedKeys.v10726, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 217), mark0, mark217, template23, [
       (EN.Certificate.SharedKeys.v10738, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 218), mark0, mark218, template23, [
       (EN.Certificate.SharedKeys.v10752, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 219), mark0, mark219, template23, [
       (EN.Certificate.SharedKeys.v10745, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 220), mark0, mark220, template23, [
       (EN.Certificate.SharedKeys.v10733, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 221), mark0, mark221, template23, [
       (EN.Certificate.SharedKeys.v10766, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 222), mark0, mark222, template23, [
       (EN.Certificate.SharedKeys.v10773, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 223), mark0, mark223, template23, [
       (EN.Certificate.SharedKeys.v10759, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 224), mark0, mark224, template23, [
       (EN.Certificate.SharedKeys.v10780, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 225), mark0, mark225, template23, [
       (EN.Certificate.SharedKeys.v10787, maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 262), mark0, mark262, template24, [
       (EN.Certificate.SharedKeys.v11076, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 263), mark0, mark263, template24, [
       (EN.Certificate.SharedKeys.v11082, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 265), mark0, mark265, template24, [
       (EN.Certificate.SharedKeys.v11089, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 266), mark0, mark266, template24, [
       (EN.Certificate.SharedKeys.v11108, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 268), mark0, mark268, template24, [
       (EN.Certificate.SharedKeys.v11095, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 270), mark0, mark270, template24, [
       (EN.Certificate.SharedKeys.v11102, maskMove68)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0128
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0160


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 271), mark0, mark271, template25, [
      (EN.Certificate.SharedKeys.v11301, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 272), mark0, mark272, template25, [
       (EN.Certificate.SharedKeys.v11307, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 274), mark0, mark274, template25, [
       (EN.Certificate.SharedKeys.v11314, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 275), mark0, mark275, template25, [
       (EN.Certificate.SharedKeys.v11262, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 276), mark0, mark276, template25, [
       (EN.Certificate.SharedKeys.v11333, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 278), mark0, mark278, template25, [
       (EN.Certificate.SharedKeys.v11320, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 280), mark0, mark280, template25, [
       (EN.Certificate.SharedKeys.v11327, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 281), mark0, mark281, template26, [
       (EN.Certificate.SharedKeys.v11481, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 282), mark0, mark282, template26, [
       (EN.Certificate.SharedKeys.v11487, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 284), mark0, mark284, template26, [
       (EN.Certificate.SharedKeys.v11494, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 285), mark0, mark285, template26, [
       (EN.Certificate.SharedKeys.v11518, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 287), mark0, mark287, template26, [
       (EN.Certificate.SharedKeys.v11500, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 288), mark0, mark288, template26, [
       (EN.Certificate.SharedKeys.v11505, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 290), mark0, mark290, template26, [
       (EN.Certificate.SharedKeys.v11512, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 291), mark0, mark291, template27, [
       (EN.Certificate.SharedKeys.v11636, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 292), mark0, mark292, template27, [
       (EN.Certificate.SharedKeys.v11642, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 294), mark0, mark294, template27, [
       (EN.Certificate.SharedKeys.v11649, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 295), mark0, mark295, template27, [
       (EN.Certificate.SharedKeys.v11611, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 296), mark0, mark296, template27, [
       (EN.Certificate.SharedKeys.v11673, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 298), mark0, mark298, template27, [
       (EN.Certificate.SharedKeys.v11655, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 299), mark0, mark299, template27, [
       (EN.Certificate.SharedKeys.v11660, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 301), mark0, mark301, template27, [
       (EN.Certificate.SharedKeys.v11667, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 1), mark1, mark1, template0, [
       (EN.Certificate.SharedKeys.v01520, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 2), mark1, mark2, template0, [
       (EN.Certificate.SharedKeys.v01541, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 3), mark1, mark3, template0, [
       (EN.Certificate.SharedKeys.v01557, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 4), mark1, mark4, template0, [
       (EN.Certificate.SharedKeys.v01578, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 5), mark1, mark5, template0, [
       (EN.Certificate.SharedKeys.v01599, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 6), mark1, mark6, template1, [
       (EN.Certificate.SharedKeys.v01477, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 7), mark1, mark7, template2, [
       (EN.Certificate.SharedKeys.v04132, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 8), mark1, mark8, template1, [
       (EN.Certificate.SharedKeys.v01535, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 9), mark1, mark9, template2, [
       (EN.Certificate.SharedKeys.v04150, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 10), mark1, mark10, template1, [
       (EN.Certificate.SharedKeys.v01552, maskMove0)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0160
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0192


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 11), mark1, mark11, template2, [
      (EN.Certificate.SharedKeys.v04156, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 12), mark1, mark12, template1, [
       (EN.Certificate.SharedKeys.v01572, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 13), mark1, mark13, template2, [
       (EN.Certificate.SharedKeys.v04161, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 14), mark1, mark14, template2, [
       (EN.Certificate.SharedKeys.v04161, maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 15), mark1, mark15, template1, [
       (EN.Certificate.SharedKeys.v01593, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 16), mark1, mark16, template2, [
       (EN.Certificate.SharedKeys.v04168, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 17), mark1, mark17, template1, [
       (EN.Certificate.SharedKeys.v01614, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 18), mark1, mark18, template2, [
       (EN.Certificate.SharedKeys.v04174, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 19), mark1, mark19, template3, [
       (EN.Certificate.SharedKeys.v01472, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 20), mark1, mark20, template4, [
       (EN.Certificate.SharedKeys.v04259, maskMove6)]⟩,
     ⟨(blockIndex 1), (blockIndex 21), mark1, mark21, template3, [
       (EN.Certificate.SharedKeys.v01530, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 22), mark1, mark22, template4, [
       (EN.Certificate.SharedKeys.v04272, maskMove6)]⟩,
     ⟨(blockIndex 1), (blockIndex 23), mark1, mark23, template3, [
       (EN.Certificate.SharedKeys.v01548, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 24), mark1, mark24, template4, [
       (EN.Certificate.SharedKeys.v04279, maskMove6)]⟩,
     ⟨(blockIndex 1), (blockIndex 25), mark1, mark25, template3, [
       (EN.Certificate.SharedKeys.v01567, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 26), mark1, mark26, template4, [
       (EN.Certificate.SharedKeys.v04285, maskMove6)]⟩,
     ⟨(blockIndex 1), (blockIndex 27), mark1, mark27, template3, [
       (EN.Certificate.SharedKeys.v01588, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 28), mark1, mark28, template4, [
       (EN.Certificate.SharedKeys.v04292, maskMove6)]⟩,
     ⟨(blockIndex 1), (blockIndex 29), mark1, mark29, template3, [
       (EN.Certificate.SharedKeys.v01609, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 30), mark1, mark30, template4, [
       (EN.Certificate.SharedKeys.v04297, maskMove6)]⟩,
     ⟨(blockIndex 1), (blockIndex 31), mark1, mark31, template4, [
       (EN.Certificate.SharedKeys.v04301, maskMove6)]⟩,
     ⟨(blockIndex 1), (blockIndex 32), mark1, mark32, template5, [
       (EN.Certificate.SharedKeys.v04377, maskMove10)]⟩,
     ⟨(blockIndex 1), (blockIndex 33), mark1, mark33, template5, [
       (EN.Certificate.SharedKeys.v04394, maskMove10)]⟩,
     ⟨(blockIndex 1), (blockIndex 34), mark1, mark34, template5, [
       (EN.Certificate.SharedKeys.v04400, maskMove10)]⟩,
     ⟨(blockIndex 1), (blockIndex 35), mark1, mark35, template5, [
       (EN.Certificate.SharedKeys.v04406, maskMove10)]⟩,
     ⟨(blockIndex 1), (blockIndex 36), mark1, mark36, template5, [
       (EN.Certificate.SharedKeys.v04400, maskMove11)]⟩,
     ⟨(blockIndex 1), (blockIndex 37), mark1, mark37, template5, [
       (EN.Certificate.SharedKeys.v04412, maskMove10)]⟩,
     ⟨(blockIndex 1), (blockIndex 38), mark1, mark38, template5, [
       (EN.Certificate.SharedKeys.v04418, maskMove10)]⟩,
     ⟨(blockIndex 1), (blockIndex 39), mark1, mark39, template5, [
       (EN.Certificate.SharedKeys.v04418, maskMove11)]⟩,
     ⟨(blockIndex 1), (blockIndex 40), mark1, mark40, template6, [
       (EN.Certificate.SharedKeys.v01468, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 41), mark1, mark41, template7, [
       (EN.Certificate.SharedKeys.v05220, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 42), mark1, mark42, template6, [
       (EN.Certificate.SharedKeys.v01526, maskMove0)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0192
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0224


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 43), mark1, mark43, template7, [
      (EN.Certificate.SharedKeys.v05213, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 44), mark1, mark44, template6, [
       (EN.Certificate.SharedKeys.v01544, maskMove1)]⟩,
     ⟨(blockIndex 1), (blockIndex 45), mark1, mark45, template7, [
       (EN.Certificate.SharedKeys.v05227, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 46), mark1, mark46, template6, [
       (EN.Certificate.SharedKeys.v01563, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 47), mark1, mark47, template7, [
       (EN.Certificate.SharedKeys.v05234, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 48), mark1, mark48, template6, [
       (EN.Certificate.SharedKeys.v01584, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 49), mark1, mark49, template7, [
       (EN.Certificate.SharedKeys.v05241, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 50), mark1, mark50, template6, [
       (EN.Certificate.SharedKeys.v01605, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 51), mark1, mark51, template7, [
       (EN.Certificate.SharedKeys.v05255, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 52), mark1, mark52, template7, [
       (EN.Certificate.SharedKeys.v05248, maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 53), mark1, mark53, template8, [
       (EN.Certificate.SharedKeys.v05693, maskMove17)]⟩,
     ⟨(blockIndex 1), (blockIndex 54), mark1, mark54, template8, [
       (EN.Certificate.SharedKeys.v05686, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 55), mark1, mark55, template8, [
       (EN.Certificate.SharedKeys.v05698, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 56), mark1, mark56, template8, [
       (EN.Certificate.SharedKeys.v05712, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 57), mark1, mark57, template8, [
       (EN.Certificate.SharedKeys.v05705, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 58), mark1, mark58, template8, [
       (EN.Certificate.SharedKeys.v05719, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 59), mark1, mark59, template8, [
       (EN.Certificate.SharedKeys.v05733, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 60), mark1, mark60, template8, [
       (EN.Certificate.SharedKeys.v05726, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 61), mark1, mark61, template9, [
       (EN.Certificate.SharedKeys.v06410, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 62), mark1, mark62, template9, [
       (EN.Certificate.SharedKeys.v06459, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 63), mark1, mark63, template9, [
       (EN.Certificate.SharedKeys.v06466, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 64), mark1, mark64, template9, [
       (EN.Certificate.SharedKeys.v06473, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 65), mark1, mark65, template9, [
       (EN.Certificate.SharedKeys.v06480, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 66), mark1, mark66, template9, [
       (EN.Certificate.SharedKeys.v06494, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 67), mark1, mark67, template9, [
       (EN.Certificate.SharedKeys.v06487, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 68), mark1, mark68, template9, [
       (EN.Certificate.SharedKeys.v06501, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 69), mark1, mark69, template10, [
       (EN.Certificate.SharedKeys.v06817, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 70), mark1, mark70, template10, [
       (EN.Certificate.SharedKeys.v06855, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 71), mark1, mark71, template10, [
       (EN.Certificate.SharedKeys.v06868, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 72), mark1, mark72, template10, [
       (EN.Certificate.SharedKeys.v06875, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 73), mark1, mark73, template10, [
       (EN.Certificate.SharedKeys.v06862, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 74), mark1, mark74, template10, [
       (EN.Certificate.SharedKeys.v06882, maskMove20)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0224
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0256


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 75), mark1, mark75, template10, [
      (EN.Certificate.SharedKeys.v06896, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 76), mark1, mark76, template10, [
       (EN.Certificate.SharedKeys.v06889, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 77), mark1, mark77, template10, [
       (EN.Certificate.SharedKeys.v06903, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 78), mark1, mark78, template28, [
       (EN.Certificate.SharedKeys.v01465, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 79), mark1, mark79, template29, [
       (EN.Certificate.SharedKeys.v05269, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 80), mark1, mark80, template28, [
       (EN.Certificate.SharedKeys.v01523, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 81), mark1, mark81, template29, [
       (EN.Certificate.SharedKeys.v05304, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 82), mark1, mark82, template28, [
       (EN.Certificate.SharedKeys.v01544, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 83), mark1, mark83, template29, [
       (EN.Certificate.SharedKeys.v05227, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 84), mark1, mark84, template28, [
       (EN.Certificate.SharedKeys.v01560, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 85), mark1, mark85, template29, [
       (EN.Certificate.SharedKeys.v05311, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 86), mark1, mark86, template28, [
       (EN.Certificate.SharedKeys.v01581, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 87), mark1, mark87, template29, [
       (EN.Certificate.SharedKeys.v05332, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 88), mark1, mark88, template28, [
       (EN.Certificate.SharedKeys.v01602, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 89), mark1, mark89, template29, [
       (EN.Certificate.SharedKeys.v05318, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 90), mark1, mark90, template29, [
       (EN.Certificate.SharedKeys.v05325, maskMove22)]⟩,
     ⟨(blockIndex 1), (blockIndex 91), mark1, mark91, template30, [
       (EN.Certificate.SharedKeys.v05705, maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 92), mark1, mark92, template30, [
       (EN.Certificate.SharedKeys.v05740, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 93), mark1, mark93, template30, [
       (EN.Certificate.SharedKeys.v05698, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 94), mark1, mark94, template30, [
       (EN.Certificate.SharedKeys.v05752, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 95), mark1, mark95, template30, [
       (EN.Certificate.SharedKeys.v05747, maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 96), mark1, mark96, template30, [
       (EN.Certificate.SharedKeys.v05773, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 97), mark1, mark97, template30, [
       (EN.Certificate.SharedKeys.v05759, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 98), mark1, mark98, template30, [
       (EN.Certificate.SharedKeys.v05766, maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 99), mark1, mark99, template31, [
       (EN.Certificate.SharedKeys.v06417, maskMove25)]⟩,
     ⟨(blockIndex 1), (blockIndex 100), mark1, mark100, template31, [
       (EN.Certificate.SharedKeys.v06508, maskMove25)]⟩,
     ⟨(blockIndex 1), (blockIndex 101), mark1, mark101, template31, [
       (EN.Certificate.SharedKeys.v06466, maskMove25)]⟩,
     ⟨(blockIndex 1), (blockIndex 102), mark1, mark102, template31, [
       (EN.Certificate.SharedKeys.v06515, maskMove25)]⟩,
     ⟨(blockIndex 1), (blockIndex 103), mark1, mark103, template31, [
       (EN.Certificate.SharedKeys.v06536, maskMove25)]⟩,
     ⟨(blockIndex 1), (blockIndex 104), mark1, mark104, template31, [
       (EN.Certificate.SharedKeys.v06522, maskMove25)]⟩,
     ⟨(blockIndex 1), (blockIndex 105), mark1, mark105, template31, [
       (EN.Certificate.SharedKeys.v06529, maskMove25)]⟩,
     ⟨(blockIndex 1), (blockIndex 106), mark1, mark106, template31, [
       (EN.Certificate.SharedKeys.v06543, maskMove25)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0256
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0288


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 107), mark1, mark107, template32, [
      (EN.Certificate.SharedKeys.v06824, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 108), mark1, mark108, template32, [
       (EN.Certificate.SharedKeys.v06910, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 109), mark1, mark109, template32, [
       (EN.Certificate.SharedKeys.v06868, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 110), mark1, mark110, template32, [
       (EN.Certificate.SharedKeys.v06916, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 111), mark1, mark111, template32, [
       (EN.Certificate.SharedKeys.v06868, maskMove27)]⟩,
     ⟨(blockIndex 1), (blockIndex 112), mark1, mark112, template32, [
       (EN.Certificate.SharedKeys.v06929, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 113), mark1, mark113, template32, [
       (EN.Certificate.SharedKeys.v06922, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 114), mark1, mark114, template32, [
       (EN.Certificate.SharedKeys.v06922, maskMove27)]⟩,
     ⟨(blockIndex 1), (blockIndex 115), mark1, mark115, template32, [
       (EN.Certificate.SharedKeys.v06935, maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 116), mark1, mark116, template11, [
       (EN.Certificate.SharedKeys.v08350, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 117), mark1, mark117, template11, [
       (EN.Certificate.SharedKeys.v08337, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 118), mark1, mark118, template11, [
       (EN.Certificate.SharedKeys.v08344, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 119), mark1, mark119, template11, [
       (EN.Certificate.SharedKeys.v08357, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 120), mark1, mark120, template11, [
       (EN.Certificate.SharedKeys.v08364, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 121), mark1, mark121, template11, [
       (EN.Certificate.SharedKeys.v08378, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 122), mark1, mark122, template11, [
       (EN.Certificate.SharedKeys.v08371, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 123), mark1, mark123, template11, [
       (EN.Certificate.SharedKeys.v08385, maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 124), mark1, mark124, template12, [
       (EN.Certificate.SharedKeys.v08489, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 125), mark1, mark125, template12, [
       (EN.Certificate.SharedKeys.v08478, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 126), mark1, mark126, template12, [
       (EN.Certificate.SharedKeys.v08484, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 127), mark1, mark127, template12, [
       (EN.Certificate.SharedKeys.v08494, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 128), mark1, mark128, template12, [
       (EN.Certificate.SharedKeys.v08489, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 129), mark1, mark129, template12, [
       (EN.Certificate.SharedKeys.v08500, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 130), mark1, mark130, template12, [
       (EN.Certificate.SharedKeys.v08507, maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 131), mark1, mark131, template12, [
       (EN.Certificate.SharedKeys.v08500, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 132), mark1, mark132, template12, [
       (EN.Certificate.SharedKeys.v08507, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 133), mark1, mark133, template13, [
       (EN.Certificate.SharedKeys.v09184, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 134), mark1, mark134, template13, [
       (EN.Certificate.SharedKeys.v09217, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 135), mark1, mark135, template13, [
       (EN.Certificate.SharedKeys.v09224, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 136), mark1, mark136, template13, [
       (EN.Certificate.SharedKeys.v09230, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 137), mark1, mark137, template13, [
       (EN.Certificate.SharedKeys.v09244, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 138), mark1, mark138, template13, [
       (EN.Certificate.SharedKeys.v09251, maskMove38)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0288
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0320


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 139), mark1, mark139, template13, [
      (EN.Certificate.SharedKeys.v09237, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 140), mark1, mark140, template13, [
       (EN.Certificate.SharedKeys.v09258, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 141), mark1, mark141, template13, [
       (EN.Certificate.SharedKeys.v09265, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 142), mark1, mark142, template14, [
       (EN.Certificate.SharedKeys.v09369, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 143), mark1, mark143, template14, [
       (EN.Certificate.SharedKeys.v09402, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 144), mark1, mark144, template14, [
       (EN.Certificate.SharedKeys.v09408, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 145), mark1, mark145, template14, [
       (EN.Certificate.SharedKeys.v09413, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 146), mark1, mark146, template14, [
       (EN.Certificate.SharedKeys.v09369, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 147), mark1, mark147, template14, [
       (EN.Certificate.SharedKeys.v09425, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 148), mark1, mark148, template14, [
       (EN.Certificate.SharedKeys.v09432, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 149), mark1, mark149, template14, [
       (EN.Certificate.SharedKeys.v09419, maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 150), mark1, mark150, template14, [
       (EN.Certificate.SharedKeys.v09425, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 151), mark1, mark151, template14, [
       (EN.Certificate.SharedKeys.v09432, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 152), mark1, mark152, template15, [
       (EN.Certificate.SharedKeys.v01463, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 153), mark1, mark153, template16, [
       (EN.Certificate.SharedKeys.v07109, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 154), mark1, mark154, template15, [
       (EN.Certificate.SharedKeys.v01521, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 155), mark1, mark155, template16, [
       (EN.Certificate.SharedKeys.v07155, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 156), mark1, mark156, template15, [
       (EN.Certificate.SharedKeys.v01542, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 157), mark1, mark157, template16, [
       (EN.Certificate.SharedKeys.v07162, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 158), mark1, mark158, template15, [
       (EN.Certificate.SharedKeys.v01558, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 159), mark1, mark159, template16, [
       (EN.Certificate.SharedKeys.v07135, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 160), mark1, mark160, template15, [
       (EN.Certificate.SharedKeys.v01579, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 161), mark1, mark161, template16, [
       (EN.Certificate.SharedKeys.v07168, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 162), mark1, mark162, template15, [
       (EN.Certificate.SharedKeys.v01600, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 163), mark1, mark163, template16, [
       (EN.Certificate.SharedKeys.v07175, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 164), mark1, mark164, template16, [
       (EN.Certificate.SharedKeys.v07182, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 165), mark1, mark165, template17, [
       (EN.Certificate.SharedKeys.v07308, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 166), mark1, mark166, template17, [
       (EN.Certificate.SharedKeys.v07356, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 167), mark1, mark167, template17, [
       (EN.Certificate.SharedKeys.v07362, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 168), mark1, mark168, template17, [
       (EN.Certificate.SharedKeys.v07336, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 169), mark1, mark169, template17, [
       (EN.Certificate.SharedKeys.v07336, maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 170), mark1, mark170, template17, [
       (EN.Certificate.SharedKeys.v07367, maskMove46)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0320
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0352


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 171), mark1, mark171, template17, [
      (EN.Certificate.SharedKeys.v07373, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 172), mark1, mark172, template17, [
       (EN.Certificate.SharedKeys.v07379, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 173), mark1, mark173, template18, [
       (EN.Certificate.SharedKeys.v07637, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 174), mark1, mark174, template18, [
       (EN.Certificate.SharedKeys.v07678, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 175), mark1, mark175, template18, [
       (EN.Certificate.SharedKeys.v07685, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 176), mark1, mark176, template18, [
       (EN.Certificate.SharedKeys.v07654, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 177), mark1, mark177, template18, [
       (EN.Certificate.SharedKeys.v07691, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 178), mark1, mark178, template18, [
       (EN.Certificate.SharedKeys.v07696, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 179), mark1, mark179, template18, [
       (EN.Certificate.SharedKeys.v07665, maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 180), mark1, mark180, template18, [
       (EN.Certificate.SharedKeys.v07700, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 181), mark1, mark181, template19, [
       (EN.Certificate.SharedKeys.v07885, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 182), mark1, mark182, template19, [
       (EN.Certificate.SharedKeys.v07981, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 183), mark1, mark183, template19, [
       (EN.Certificate.SharedKeys.v07988, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 184), mark1, mark184, template19, [
       (EN.Certificate.SharedKeys.v07955, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 185), mark1, mark185, template19, [
       (EN.Certificate.SharedKeys.v07923, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 186), mark1, mark186, template19, [
       (EN.Certificate.SharedKeys.v08001, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 187), mark1, mark187, template19, [
       (EN.Certificate.SharedKeys.v08008, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 188), mark1, mark188, template19, [
       (EN.Certificate.SharedKeys.v07994, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 189), mark1, mark189, template19, [
       (EN.Certificate.SharedKeys.v08015, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 190), mark1, mark190, template20, [
       (EN.Certificate.SharedKeys.v09806, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 191), mark1, mark191, template20, [
       (EN.Certificate.SharedKeys.v09855, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 192), mark1, mark192, template20, [
       (EN.Certificate.SharedKeys.v09869, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 193), mark1, mark193, template20, [
       (EN.Certificate.SharedKeys.v09862, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 194), mark1, mark194, template20, [
       (EN.Certificate.SharedKeys.v09876, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 195), mark1, mark195, template20, [
       (EN.Certificate.SharedKeys.v09883, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 196), mark1, mark196, template20, [
       (EN.Certificate.SharedKeys.v09890, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 197), mark1, mark197, template20, [
       (EN.Certificate.SharedKeys.v09897, maskMove56)]⟩,
     ⟨(blockIndex 1), (blockIndex 198), mark1, mark198, template21, [
       (EN.Certificate.SharedKeys.v10063, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 199), mark1, mark199, template21, [
       (EN.Certificate.SharedKeys.v10112, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 200), mark1, mark200, template21, [
       (EN.Certificate.SharedKeys.v10117, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 201), mark1, mark201, template21, [
       (EN.Certificate.SharedKeys.v10117, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 202), mark1, mark202, template21, [
       (EN.Certificate.SharedKeys.v10063, maskMove58)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0352
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0384


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 203), mark1, mark203, template21, [
      (EN.Certificate.SharedKeys.v10124, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 204), mark1, mark204, template21, [
       (EN.Certificate.SharedKeys.v10131, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 205), mark1, mark205, template21, [
       (EN.Certificate.SharedKeys.v10124, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 206), mark1, mark206, template21, [
       (EN.Certificate.SharedKeys.v10131, maskMove58)]⟩,
     ⟨(blockIndex 1), (blockIndex 207), mark1, mark207, template22, [
       (EN.Certificate.SharedKeys.v10418, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 208), mark1, mark208, template22, [
       (EN.Certificate.SharedKeys.v10474, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 209), mark1, mark209, template22, [
       (EN.Certificate.SharedKeys.v10488, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 210), mark1, mark210, template22, [
       (EN.Certificate.SharedKeys.v10481, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 211), mark1, mark211, template22, [
       (EN.Certificate.SharedKeys.v10502, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 212), mark1, mark212, template22, [
       (EN.Certificate.SharedKeys.v10509, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 213), mark1, mark213, template22, [
       (EN.Certificate.SharedKeys.v10495, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 214), mark1, mark214, template22, [
       (EN.Certificate.SharedKeys.v10516, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 215), mark1, mark215, template22, [
       (EN.Certificate.SharedKeys.v10523, maskMove59)]⟩,
     ⟨(blockIndex 1), (blockIndex 216), mark1, mark216, template23, [
       (EN.Certificate.SharedKeys.v10738, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 217), mark1, mark217, template23, [
       (EN.Certificate.SharedKeys.v10794, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 218), mark1, mark218, template23, [
       (EN.Certificate.SharedKeys.v10799, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 219), mark1, mark219, template23, [
       (EN.Certificate.SharedKeys.v10799, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 220), mark1, mark220, template23, [
       (EN.Certificate.SharedKeys.v10738, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 221), mark1, mark221, template23, [
       (EN.Certificate.SharedKeys.v10811, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 222), mark1, mark222, template23, [
       (EN.Certificate.SharedKeys.v10818, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 223), mark1, mark223, template23, [
       (EN.Certificate.SharedKeys.v10806, maskMove60)]⟩,
     ⟨(blockIndex 1), (blockIndex 224), mark1, mark224, template23, [
       (EN.Certificate.SharedKeys.v10811, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 225), mark1, mark225, template23, [
       (EN.Certificate.SharedKeys.v10818, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 226), mark1, mark226, template33, [
       (EN.Certificate.SharedKeys.v09820, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 227), mark1, mark227, template33, [
       (EN.Certificate.SharedKeys.v09946, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 228), mark1, mark228, template33, [
       (EN.Certificate.SharedKeys.v09869, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 229), mark1, mark229, template33, [
       (EN.Certificate.SharedKeys.v09911, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 230), mark1, mark230, template33, [
       (EN.Certificate.SharedKeys.v09960, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 231), mark1, mark231, template33, [
       (EN.Certificate.SharedKeys.v09953, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 232), mark1, mark232, template33, [
       (EN.Certificate.SharedKeys.v09967, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 233), mark1, mark233, template33, [
       (EN.Certificate.SharedKeys.v09974, maskMove62)]⟩,
     ⟨(blockIndex 1), (blockIndex 234), mark1, mark234, template34, [
       (EN.Certificate.SharedKeys.v10077, maskMove63)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0384
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0416


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 235), mark1, mark235, template34, [
      (EN.Certificate.SharedKeys.v10138, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 236), mark1, mark236, template34, [
       (EN.Certificate.SharedKeys.v10117, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 237), mark1, mark237, template34, [
       (EN.Certificate.SharedKeys.v10145, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 238), mark1, mark238, template34, [
       (EN.Certificate.SharedKeys.v10070, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 239), mark1, mark239, template34, [
       (EN.Certificate.SharedKeys.v10171, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 240), mark1, mark240, template34, [
       (EN.Certificate.SharedKeys.v10164, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 241), mark1, mark241, template34, [
       (EN.Certificate.SharedKeys.v10150, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 242), mark1, mark242, template34, [
       (EN.Certificate.SharedKeys.v10157, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 243), mark1, mark243, template35, [
       (EN.Certificate.SharedKeys.v10432, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 244), mark1, mark244, template35, [
       (EN.Certificate.SharedKeys.v10579, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 245), mark1, mark245, template35, [
       (EN.Certificate.SharedKeys.v10488, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 246), mark1, mark246, template35, [
       (EN.Certificate.SharedKeys.v10537, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 247), mark1, mark247, template35, [
       (EN.Certificate.SharedKeys.v10600, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 248), mark1, mark248, template35, [
       (EN.Certificate.SharedKeys.v10593, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 249), mark1, mark249, template35, [
       (EN.Certificate.SharedKeys.v10586, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 250), mark1, mark250, template35, [
       (EN.Certificate.SharedKeys.v10607, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 251), mark1, mark251, template35, [
       (EN.Certificate.SharedKeys.v10614, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 252), mark1, mark252, template36, [
       (EN.Certificate.SharedKeys.v10752, maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 253), mark1, mark253, template36, [
       (EN.Certificate.SharedKeys.v10825, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 254), mark1, mark254, template36, [
       (EN.Certificate.SharedKeys.v10799, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 255), mark1, mark255, template36, [
       (EN.Certificate.SharedKeys.v10832, maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 256), mark1, mark256, template36, [
       (EN.Certificate.SharedKeys.v10745, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 257), mark1, mark257, template36, [
       (EN.Certificate.SharedKeys.v10865, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 258), mark1, mark258, template36, [
       (EN.Certificate.SharedKeys.v10858, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 259), mark1, mark259, template36, [
       (EN.Certificate.SharedKeys.v10837, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 260), mark1, mark260, template36, [
       (EN.Certificate.SharedKeys.v10844, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 261), mark1, mark261, template36, [
       (EN.Certificate.SharedKeys.v10851, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 262), mark1, mark262, template24, [
       (EN.Certificate.SharedKeys.v11082, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 263), mark1, mark263, template24, [
       (EN.Certificate.SharedKeys.v11115, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 264), mark1, mark264, template24, [
       (EN.Certificate.SharedKeys.v11122, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 265), mark1, mark265, template24, [
       (EN.Certificate.SharedKeys.v11128, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 266), mark1, mark266, template24, [
       (EN.Certificate.SharedKeys.v11156, maskMove68)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0416
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0448


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 267), mark1, mark267, template24, [
      (EN.Certificate.SharedKeys.v11163, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 268), mark1, mark268, template24, [
       (EN.Certificate.SharedKeys.v11135, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 269), mark1, mark269, template24, [
       (EN.Certificate.SharedKeys.v11142, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 270), mark1, mark270, template24, [
       (EN.Certificate.SharedKeys.v11149, maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 271), mark1, mark271, template25, [
       (EN.Certificate.SharedKeys.v11307, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 272), mark1, mark272, template25, [
       (EN.Certificate.SharedKeys.v11340, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 273), mark1, mark273, template25, [
       (EN.Certificate.SharedKeys.v11347, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 274), mark1, mark274, template25, [
       (EN.Certificate.SharedKeys.v11353, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 275), mark1, mark275, template25, [
       (EN.Certificate.SharedKeys.v11268, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 276), mark1, mark276, template25, [
       (EN.Certificate.SharedKeys.v11381, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 277), mark1, mark277, template25, [
       (EN.Certificate.SharedKeys.v11388, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 278), mark1, mark278, template25, [
       (EN.Certificate.SharedKeys.v11360, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 279), mark1, mark279, template25, [
       (EN.Certificate.SharedKeys.v11367, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 280), mark1, mark280, template25, [
       (EN.Certificate.SharedKeys.v11374, maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 281), mark1, mark281, template26, [
       (EN.Certificate.SharedKeys.v11487, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 282), mark1, mark282, template26, [
       (EN.Certificate.SharedKeys.v11525, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 283), mark1, mark283, template26, [
       (EN.Certificate.SharedKeys.v11532, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 284), mark1, mark284, template26, [
       (EN.Certificate.SharedKeys.v11538, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 285), mark1, mark285, template26, [
       (EN.Certificate.SharedKeys.v11563, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 286), mark1, mark286, template26, [
       (EN.Certificate.SharedKeys.v11570, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 287), mark1, mark287, template26, [
       (EN.Certificate.SharedKeys.v11505, maskMove74)]⟩,
     ⟨(blockIndex 1), (blockIndex 288), mark1, mark288, template26, [
       (EN.Certificate.SharedKeys.v11545, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 289), mark1, mark289, template26, [
       (EN.Certificate.SharedKeys.v11551, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 290), mark1, mark290, template26, [
       (EN.Certificate.SharedKeys.v11556, maskMove72)]⟩,
     ⟨(blockIndex 1), (blockIndex 291), mark1, mark291, template27, [
       (EN.Certificate.SharedKeys.v11642, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 292), mark1, mark292, template27, [
       (EN.Certificate.SharedKeys.v11680, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 293), mark1, mark293, template27, [
       (EN.Certificate.SharedKeys.v11687, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 294), mark1, mark294, template27, [
       (EN.Certificate.SharedKeys.v11693, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 295), mark1, mark295, template27, [
       (EN.Certificate.SharedKeys.v11617, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 296), mark1, mark296, template27, [
       (EN.Certificate.SharedKeys.v11718, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 297), mark1, mark297, template27, [
       (EN.Certificate.SharedKeys.v11725, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 298), mark1, mark298, template27, [
       (EN.Certificate.SharedKeys.v11660, maskMove78)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0448
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0480


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 299), mark1, mark299, template27, [
      (EN.Certificate.SharedKeys.v11700, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 300), mark1, mark300, template27, [
       (EN.Certificate.SharedKeys.v11706, maskMove76)]⟩,
     ⟨(blockIndex 1), (blockIndex 301), mark1, mark301, template27, [
       (EN.Certificate.SharedKeys.v11711, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 3), mark3, mark3, template0, [
       (EN.Certificate.SharedKeys.v01620, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 4), mark3, mark4, template0, [
       (EN.Certificate.SharedKeys.v01636, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 6), mark3, mark6, template1, [
       (EN.Certificate.SharedKeys.v01494, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 7), mark3, mark7, template2, [
       (EN.Certificate.SharedKeys.v04138, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 8), mark3, mark8, template1, [
       (EN.Certificate.SharedKeys.v01572, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 9), mark3, mark9, template2, [
       (EN.Certificate.SharedKeys.v04161, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 12), mark3, mark12, template1, [
       (EN.Certificate.SharedKeys.v01631, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 13), mark3, mark13, template2, [
       (EN.Certificate.SharedKeys.v04180, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 14), mark3, mark14, template2, [
       (EN.Certificate.SharedKeys.v04186, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 15), mark3, mark15, template1, [
       (EN.Certificate.SharedKeys.v01651, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 16), mark3, mark16, template2, [
       (EN.Certificate.SharedKeys.v04191, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 19), mark3, mark19, template3, [
       (EN.Certificate.SharedKeys.v01490, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 20), mark3, mark20, template4, [
       (EN.Certificate.SharedKeys.v04266, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 21), mark3, mark21, template3, [
       (EN.Certificate.SharedKeys.v01567, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 22), mark3, mark22, template4, [
       (EN.Certificate.SharedKeys.v04285, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 25), mark3, mark25, template3, [
       (EN.Certificate.SharedKeys.v01627, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 26), mark3, mark26, template4, [
       (EN.Certificate.SharedKeys.v04308, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 27), mark3, mark27, template3, [
       (EN.Certificate.SharedKeys.v01646, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 28), mark3, mark28, template4, [
       (EN.Certificate.SharedKeys.v04301, maskMove8)]⟩,
     ⟨(blockIndex 3), (blockIndex 31), mark3, mark31, template4, [
       (EN.Certificate.SharedKeys.v04314, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 32), mark3, mark32, template5, [
       (EN.Certificate.SharedKeys.v04383, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 33), mark3, mark33, template5, [
       (EN.Certificate.SharedKeys.v04406, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 35), mark3, mark35, template5, [
       (EN.Certificate.SharedKeys.v04425, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 36), mark3, mark36, template5, [
       (EN.Certificate.SharedKeys.v04406, maskMove13)]⟩,
     ⟨(blockIndex 3), (blockIndex 37), mark3, mark37, template5, [
       (EN.Certificate.SharedKeys.v04430, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 39), mark3, mark39, template5, [
       (EN.Certificate.SharedKeys.v04430, maskMove13)]⟩,
     ⟨(blockIndex 3), (blockIndex 40), mark3, mark40, template6, [
       (EN.Certificate.SharedKeys.v01486, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 41), mark3, mark41, template7, [
       (EN.Certificate.SharedKeys.v05276, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 42), mark3, mark42, template6, [
       (EN.Certificate.SharedKeys.v01563, maskMove0)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0480
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0512


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 43), mark3, mark43, template7, [
      (EN.Certificate.SharedKeys.v05234, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 44), mark3, mark44, template6, [
       (EN.Certificate.SharedKeys.v01560, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 45), mark3, mark45, template7, [
       (EN.Certificate.SharedKeys.v05311, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 46), mark3, mark46, template6, [
       (EN.Certificate.SharedKeys.v01623, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 47), mark3, mark47, template7, [
       (EN.Certificate.SharedKeys.v05339, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 48), mark3, mark48, template6, [
       (EN.Certificate.SharedKeys.v01642, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 49), mark3, mark49, template7, [
       (EN.Certificate.SharedKeys.v05346, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 50), mark3, mark50, template6, [
       (EN.Certificate.SharedKeys.v01639, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 51), mark3, mark51, template7, [
       (EN.Certificate.SharedKeys.v05360, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 52), mark3, mark52, template7, [
       (EN.Certificate.SharedKeys.v05353, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 53), mark3, mark53, template8, [
       (EN.Certificate.SharedKeys.v05712, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 54), mark3, mark54, template8, [
       (EN.Certificate.SharedKeys.v05712, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 55), mark3, mark55, template8, [
       (EN.Certificate.SharedKeys.v05752, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 56), mark3, mark56, template8, [
       (EN.Certificate.SharedKeys.v05780, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 57), mark3, mark57, template8, [
       (EN.Certificate.SharedKeys.v05752, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 58), mark3, mark58, template8, [
       (EN.Certificate.SharedKeys.v05785, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 59), mark3, mark59, template8, [
       (EN.Certificate.SharedKeys.v05790, maskMove17)]⟩,
     ⟨(blockIndex 3), (blockIndex 60), mark3, mark60, template8, [
       (EN.Certificate.SharedKeys.v05790, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 61), mark3, mark61, template9, [
       (EN.Certificate.SharedKeys.v06424, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 62), mark3, mark62, template9, [
       (EN.Certificate.SharedKeys.v06473, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 63), mark3, mark63, template9, [
       (EN.Certificate.SharedKeys.v06515, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 64), mark3, mark64, template9, [
       (EN.Certificate.SharedKeys.v06550, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 65), mark3, mark65, template9, [
       (EN.Certificate.SharedKeys.v06557, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 66), mark3, mark66, template9, [
       (EN.Certificate.SharedKeys.v06571, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 67), mark3, mark67, template9, [
       (EN.Certificate.SharedKeys.v06564, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 68), mark3, mark68, template9, [
       (EN.Certificate.SharedKeys.v06578, maskMove19)]⟩,
     ⟨(blockIndex 3), (blockIndex 69), mark3, mark69, template10, [
       (EN.Certificate.SharedKeys.v06830, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 70), mark3, mark70, template10, [
       (EN.Certificate.SharedKeys.v06875, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 71), mark3, mark71, template10, [
       (EN.Certificate.SharedKeys.v06916, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 72), mark3, mark72, template10, [
       (EN.Certificate.SharedKeys.v06941, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 73), mark3, mark73, template10, [
       (EN.Certificate.SharedKeys.v06875, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 74), mark3, mark74, template10, [
       (EN.Certificate.SharedKeys.v06947, maskMove20)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0512
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0544


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 75), mark3, mark75, template10, [
      (EN.Certificate.SharedKeys.v06954, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 76), mark3, mark76, template10, [
       (EN.Certificate.SharedKeys.v06947, maskMove21)]⟩,
     ⟨(blockIndex 3), (blockIndex 77), mark3, mark77, template10, [
       (EN.Certificate.SharedKeys.v06960, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 116), mark3, mark116, template11, [
       (EN.Certificate.SharedKeys.v08398, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 117), mark3, mark117, template11, [
       (EN.Certificate.SharedKeys.v08357, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 119), mark3, mark119, template11, [
       (EN.Certificate.SharedKeys.v08418, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 120), mark3, mark120, template11, [
       (EN.Certificate.SharedKeys.v08424, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 122), mark3, mark122, template11, [
       (EN.Certificate.SharedKeys.v08431, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 124), mark3, mark124, template12, [
       (EN.Certificate.SharedKeys.v08494, maskMove30)]⟩,
     ⟨(blockIndex 3), (blockIndex 125), mark3, mark125, template12, [
       (EN.Certificate.SharedKeys.v08494, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 127), mark3, mark127, template12, [
       (EN.Certificate.SharedKeys.v08514, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 128), mark3, mark128, template12, [
       (EN.Certificate.SharedKeys.v08494, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 129), mark3, mark129, template12, [
       (EN.Certificate.SharedKeys.v08518, maskMove34)]⟩,
     ⟨(blockIndex 3), (blockIndex 131), mark3, mark131, template12, [
       (EN.Certificate.SharedKeys.v08518, maskMove36)]⟩,
     ⟨(blockIndex 3), (blockIndex 133), mark3, mark133, template13, [
       (EN.Certificate.SharedKeys.v09191, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 134), mark3, mark134, template13, [
       (EN.Certificate.SharedKeys.v09230, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 136), mark3, mark136, template13, [
       (EN.Certificate.SharedKeys.v09272, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 137), mark3, mark137, template13, [
       (EN.Certificate.SharedKeys.v09284, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 139), mark3, mark139, template13, [
       (EN.Certificate.SharedKeys.v09278, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 140), mark3, mark140, template13, [
       (EN.Certificate.SharedKeys.v09291, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 142), mark3, mark142, template14, [
       (EN.Certificate.SharedKeys.v09376, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 143), mark3, mark143, template14, [
       (EN.Certificate.SharedKeys.v09413, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 145), mark3, mark145, template14, [
       (EN.Certificate.SharedKeys.v09439, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 146), mark3, mark146, template14, [
       (EN.Certificate.SharedKeys.v09376, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 147), mark3, mark147, template14, [
       (EN.Certificate.SharedKeys.v09449, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 149), mark3, mark149, template14, [
       (EN.Certificate.SharedKeys.v09444, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 150), mark3, mark150, template14, [
       (EN.Certificate.SharedKeys.v09449, maskMove42)]⟩,
     ⟨(blockIndex 3), (blockIndex 152), mark3, mark152, template15, [
       (EN.Certificate.SharedKeys.v01484, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 153), mark3, mark153, template16, [
       (EN.Certificate.SharedKeys.v07103, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 154), mark3, mark154, template15, [
       (EN.Certificate.SharedKeys.v01558, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 155), mark3, mark155, template16, [
       (EN.Certificate.SharedKeys.v07135, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 158), mark3, mark158, template15, [
       (EN.Certificate.SharedKeys.v01621, maskMove0)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0544
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0576


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 159), mark3, mark159, template16, [
      (EN.Certificate.SharedKeys.v07129, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 160), mark3, mark160, template15, [
       (EN.Certificate.SharedKeys.v01637, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 161), mark3, mark161, template16, [
       (EN.Certificate.SharedKeys.v07142, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 164), mark3, mark164, template16, [
       (EN.Certificate.SharedKeys.v07149, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 165), mark3, mark165, template17, [
       (EN.Certificate.SharedKeys.v07302, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 166), mark3, mark166, template17, [
       (EN.Certificate.SharedKeys.v07336, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 168), mark3, mark168, template17, [
       (EN.Certificate.SharedKeys.v07325, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 169), mark3, mark169, template17, [
       (EN.Certificate.SharedKeys.v07331, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 170), mark3, mark170, template17, [
       (EN.Certificate.SharedKeys.v07343, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 172), mark3, mark172, template17, [
       (EN.Certificate.SharedKeys.v07350, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 173), mark3, mark173, template18, [
       (EN.Certificate.SharedKeys.v07631, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 174), mark3, mark174, template18, [
       (EN.Certificate.SharedKeys.v07654, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 176), mark3, mark176, template18, [
       (EN.Certificate.SharedKeys.v07648, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 177), mark3, mark177, template18, [
       (EN.Certificate.SharedKeys.v07665, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 179), mark3, mark179, template18, [
       (EN.Certificate.SharedKeys.v07661, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 180), mark3, mark180, template18, [
       (EN.Certificate.SharedKeys.v07672, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 181), mark3, mark181, template19, [
       (EN.Certificate.SharedKeys.v07879, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 182), mark3, mark182, template19, [
       (EN.Certificate.SharedKeys.v07955, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 184), mark3, mark184, template19, [
       (EN.Certificate.SharedKeys.v07949, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 185), mark3, mark185, template19, [
       (EN.Certificate.SharedKeys.v07917, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 186), mark3, mark186, template19, [
       (EN.Certificate.SharedKeys.v07968, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 188), mark3, mark188, template19, [
       (EN.Certificate.SharedKeys.v07962, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 189), mark3, mark189, template19, [
       (EN.Certificate.SharedKeys.v07975, maskMove54)]⟩,
     ⟨(blockIndex 3), (blockIndex 190), mark3, mark190, template20, [
       (EN.Certificate.SharedKeys.v09813, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 191), mark3, mark191, template20, [
       (EN.Certificate.SharedKeys.v09862, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 192), mark3, mark192, template20, [
       (EN.Certificate.SharedKeys.v09911, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 193), mark3, mark193, template20, [
       (EN.Certificate.SharedKeys.v09904, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 194), mark3, mark194, template20, [
       (EN.Certificate.SharedKeys.v09918, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 195), mark3, mark195, template20, [
       (EN.Certificate.SharedKeys.v09925, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 196), mark3, mark196, template20, [
       (EN.Certificate.SharedKeys.v09932, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 197), mark3, mark197, template20, [
       (EN.Certificate.SharedKeys.v09939, maskMove56)]⟩,
     ⟨(blockIndex 3), (blockIndex 198), mark3, mark198, template21, [
       (EN.Certificate.SharedKeys.v10070, maskMove57)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0576
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0608


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 199), mark3, mark199, template21, [
      (EN.Certificate.SharedKeys.v10117, maskMove57)]⟩,
     ⟨(blockIndex 3), (blockIndex 200), mark3, mark200, template21, [
       (EN.Certificate.SharedKeys.v10145, maskMove57)]⟩,
     ⟨(blockIndex 3), (blockIndex 201), mark3, mark201, template21, [
       (EN.Certificate.SharedKeys.v10138, maskMove57)]⟩,
     ⟨(blockIndex 3), (blockIndex 202), mark3, mark202, template21, [
       (EN.Certificate.SharedKeys.v10077, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 203), mark3, mark203, template21, [
       (EN.Certificate.SharedKeys.v10150, maskMove57)]⟩,
     ⟨(blockIndex 3), (blockIndex 204), mark3, mark204, template21, [
       (EN.Certificate.SharedKeys.v10157, maskMove57)]⟩,
     ⟨(blockIndex 3), (blockIndex 205), mark3, mark205, template21, [
       (EN.Certificate.SharedKeys.v10164, maskMove57)]⟩,
     ⟨(blockIndex 3), (blockIndex 206), mark3, mark206, template21, [
       (EN.Certificate.SharedKeys.v10171, maskMove57)]⟩,
     ⟨(blockIndex 3), (blockIndex 207), mark3, mark207, template22, [
       (EN.Certificate.SharedKeys.v10425, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 208), mark3, mark208, template22, [
       (EN.Certificate.SharedKeys.v10481, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 209), mark3, mark209, template22, [
       (EN.Certificate.SharedKeys.v10537, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 210), mark3, mark210, template22, [
       (EN.Certificate.SharedKeys.v10530, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 211), mark3, mark211, template22, [
       (EN.Certificate.SharedKeys.v10551, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 212), mark3, mark212, template22, [
       (EN.Certificate.SharedKeys.v10558, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 213), mark3, mark213, template22, [
       (EN.Certificate.SharedKeys.v10544, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 214), mark3, mark214, template22, [
       (EN.Certificate.SharedKeys.v10565, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 215), mark3, mark215, template22, [
       (EN.Certificate.SharedKeys.v10572, maskMove59)]⟩,
     ⟨(blockIndex 3), (blockIndex 216), mark3, mark216, template23, [
       (EN.Certificate.SharedKeys.v10745, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 217), mark3, mark217, template23, [
       (EN.Certificate.SharedKeys.v10799, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 218), mark3, mark218, template23, [
       (EN.Certificate.SharedKeys.v10832, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 219), mark3, mark219, template23, [
       (EN.Certificate.SharedKeys.v10825, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 220), mark3, mark220, template23, [
       (EN.Certificate.SharedKeys.v10752, maskMove61)]⟩,
     ⟨(blockIndex 3), (blockIndex 221), mark3, mark221, template23, [
       (EN.Certificate.SharedKeys.v10844, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 222), mark3, mark222, template23, [
       (EN.Certificate.SharedKeys.v10851, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 223), mark3, mark223, template23, [
       (EN.Certificate.SharedKeys.v10837, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 224), mark3, mark224, template23, [
       (EN.Certificate.SharedKeys.v10858, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 225), mark3, mark225, template23, [
       (EN.Certificate.SharedKeys.v10865, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 262), mark3, mark262, template24, [
       (EN.Certificate.SharedKeys.v11089, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 263), mark3, mark263, template24, [
       (EN.Certificate.SharedKeys.v11128, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 265), mark3, mark265, template24, [
       (EN.Certificate.SharedKeys.v11170, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 266), mark3, mark266, template24, [
       (EN.Certificate.SharedKeys.v11189, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 268), mark3, mark268, template24, [
       (EN.Certificate.SharedKeys.v11176, maskMove68)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0608
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0640


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 270), mark3, mark270, template24, [
      (EN.Certificate.SharedKeys.v11183, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 271), mark3, mark271, template25, [
       (EN.Certificate.SharedKeys.v11314, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 272), mark3, mark272, template25, [
       (EN.Certificate.SharedKeys.v11353, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 274), mark3, mark274, template25, [
       (EN.Certificate.SharedKeys.v11395, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 275), mark3, mark275, template25, [
       (EN.Certificate.SharedKeys.v11275, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 276), mark3, mark276, template25, [
       (EN.Certificate.SharedKeys.v11414, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 278), mark3, mark278, template25, [
       (EN.Certificate.SharedKeys.v11401, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 280), mark3, mark280, template25, [
       (EN.Certificate.SharedKeys.v11408, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 281), mark3, mark281, template26, [
       (EN.Certificate.SharedKeys.v11494, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 282), mark3, mark282, template26, [
       (EN.Certificate.SharedKeys.v11538, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 284), mark3, mark284, template26, [
       (EN.Certificate.SharedKeys.v11577, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 285), mark3, mark285, template26, [
       (EN.Certificate.SharedKeys.v11588, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 287), mark3, mark287, template26, [
       (EN.Certificate.SharedKeys.v11512, maskMove74)]⟩,
     ⟨(blockIndex 3), (blockIndex 288), mark3, mark288, template26, [
       (EN.Certificate.SharedKeys.v11556, maskMove74)]⟩,
     ⟨(blockIndex 3), (blockIndex 290), mark3, mark290, template26, [
       (EN.Certificate.SharedKeys.v11583, maskMove72)]⟩,
     ⟨(blockIndex 3), (blockIndex 291), mark3, mark291, template27, [
       (EN.Certificate.SharedKeys.v11649, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 292), mark3, mark292, template27, [
       (EN.Certificate.SharedKeys.v11693, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 294), mark3, mark294, template27, [
       (EN.Certificate.SharedKeys.v11732, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 295), mark3, mark295, template27, [
       (EN.Certificate.SharedKeys.v11624, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 296), mark3, mark296, template27, [
       (EN.Certificate.SharedKeys.v11743, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 298), mark3, mark298, template27, [
       (EN.Certificate.SharedKeys.v11667, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 299), mark3, mark299, template27, [
       (EN.Certificate.SharedKeys.v11711, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 301), mark3, mark301, template27, [
       (EN.Certificate.SharedKeys.v11738, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 4), mark4, mark4, template0, [
       (EN.Certificate.SharedKeys.v01657, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 5), mark4, mark5, template0, [
       (EN.Certificate.SharedKeys.v01678, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 6), mark4, mark6, template1, [
       (EN.Certificate.SharedKeys.v01514, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 7), mark4, mark7, template2, [
       (EN.Certificate.SharedKeys.v04144, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 8), mark4, mark8, template1, [
       (EN.Certificate.SharedKeys.v01593, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 9), mark4, mark9, template2, [
       (EN.Certificate.SharedKeys.v04168, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 10), mark4, mark10, template1, [
       (EN.Certificate.SharedKeys.v01614, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 11), mark4, mark11, template2, [
       (EN.Certificate.SharedKeys.v04174, maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 12), mark4, mark12, template1, [
       (EN.Certificate.SharedKeys.v01651, maskMove0)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0640
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0672


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 13), mark4, mark13, template2, [
      (EN.Certificate.SharedKeys.v04191, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 14), mark4, mark14, template2, [
       (EN.Certificate.SharedKeys.v04191, maskMove3)]⟩,
     ⟨(blockIndex 4), (blockIndex 15), mark4, mark15, template1, [
       (EN.Certificate.SharedKeys.v01672, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 16), mark4, mark16, template2, [
       (EN.Certificate.SharedKeys.v04198, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 17), mark4, mark17, template1, [
       (EN.Certificate.SharedKeys.v01689, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 18), mark4, mark18, template2, [
       (EN.Certificate.SharedKeys.v04204, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 19), mark4, mark19, template3, [
       (EN.Certificate.SharedKeys.v01509, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 20), mark4, mark20, template4, [
       (EN.Certificate.SharedKeys.v04259, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 21), mark4, mark21, template3, [
       (EN.Certificate.SharedKeys.v01588, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 22), mark4, mark22, template4, [
       (EN.Certificate.SharedKeys.v04292, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 23), mark4, mark23, template3, [
       (EN.Certificate.SharedKeys.v01609, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 24), mark4, mark24, template4, [
       (EN.Certificate.SharedKeys.v04297, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 25), mark4, mark25, template3, [
       (EN.Certificate.SharedKeys.v01646, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 26), mark4, mark26, template4, [
       (EN.Certificate.SharedKeys.v04301, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 27), mark4, mark27, template3, [
       (EN.Certificate.SharedKeys.v01667, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 28), mark4, mark28, template4, [
       (EN.Certificate.SharedKeys.v04272, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 29), mark4, mark29, template3, [
       (EN.Certificate.SharedKeys.v01685, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 30), mark4, mark30, template4, [
       (EN.Certificate.SharedKeys.v04279, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 31), mark4, mark31, template4, [
       (EN.Certificate.SharedKeys.v04285, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 32), mark4, mark32, template5, [
       (EN.Certificate.SharedKeys.v04388, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 33), mark4, mark33, template5, [
       (EN.Certificate.SharedKeys.v04412, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 34), mark4, mark34, template5, [
       (EN.Certificate.SharedKeys.v04418, maskMove12)]⟩,
     ⟨(blockIndex 4), (blockIndex 35), mark4, mark35, template5, [
       (EN.Certificate.SharedKeys.v04430, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 36), mark4, mark36, template5, [
       (EN.Certificate.SharedKeys.v04418, maskMove13)]⟩,
     ⟨(blockIndex 4), (blockIndex 37), mark4, mark37, template5, [
       (EN.Certificate.SharedKeys.v04436, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 38), mark4, mark38, template5, [
       (EN.Certificate.SharedKeys.v04442, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 39), mark4, mark39, template5, [
       (EN.Certificate.SharedKeys.v04442, maskMove11)]⟩,
     ⟨(blockIndex 4), (blockIndex 40), mark4, mark40, template6, [
       (EN.Certificate.SharedKeys.v01505, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 41), mark4, mark41, template7, [
       (EN.Certificate.SharedKeys.v05283, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 42), mark4, mark42, template6, [
       (EN.Certificate.SharedKeys.v01584, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 43), mark4, mark43, template7, [
       (EN.Certificate.SharedKeys.v05241, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 44), mark4, mark44, template6, [
       (EN.Certificate.SharedKeys.v01602, maskMove1)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0672
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0704


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 45), mark4, mark45, template7, [
      (EN.Certificate.SharedKeys.v05318, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 46), mark4, mark46, template6, [
       (EN.Certificate.SharedKeys.v01642, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 47), mark4, mark47, template7, [
       (EN.Certificate.SharedKeys.v05346, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 48), mark4, mark48, template6, [
       (EN.Certificate.SharedKeys.v01663, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 49), mark4, mark49, template7, [
       (EN.Certificate.SharedKeys.v05367, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 50), mark4, mark50, template6, [
       (EN.Certificate.SharedKeys.v01681, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 51), mark4, mark51, template7, [
       (EN.Certificate.SharedKeys.v05381, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 52), mark4, mark52, template7, [
       (EN.Certificate.SharedKeys.v05374, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 53), mark4, mark53, template8, [
       (EN.Certificate.SharedKeys.v05719, maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 54), mark4, mark54, template8, [
       (EN.Certificate.SharedKeys.v05719, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 55), mark4, mark55, template8, [
       (EN.Certificate.SharedKeys.v05759, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 56), mark4, mark56, template8, [
       (EN.Certificate.SharedKeys.v05785, maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 57), mark4, mark57, template8, [
       (EN.Certificate.SharedKeys.v05759, maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 58), mark4, mark58, template8, [
       (EN.Certificate.SharedKeys.v05797, maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 59), mark4, mark59, template8, [
       (EN.Certificate.SharedKeys.v05802, maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 60), mark4, mark60, template8, [
       (EN.Certificate.SharedKeys.v05802, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 61), mark4, mark61, template9, [
       (EN.Certificate.SharedKeys.v06431, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 62), mark4, mark62, template9, [
       (EN.Certificate.SharedKeys.v06480, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 63), mark4, mark63, template9, [
       (EN.Certificate.SharedKeys.v06522, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 64), mark4, mark64, template9, [
       (EN.Certificate.SharedKeys.v06557, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 65), mark4, mark65, template9, [
       (EN.Certificate.SharedKeys.v06585, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 66), mark4, mark66, template9, [
       (EN.Certificate.SharedKeys.v06599, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 67), mark4, mark67, template9, [
       (EN.Certificate.SharedKeys.v06592, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 68), mark4, mark68, template9, [
       (EN.Certificate.SharedKeys.v06606, maskMove19)]⟩,
     ⟨(blockIndex 4), (blockIndex 69), mark4, mark69, template10, [
       (EN.Certificate.SharedKeys.v06836, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 70), mark4, mark70, template10, [
       (EN.Certificate.SharedKeys.v06882, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 71), mark4, mark71, template10, [
       (EN.Certificate.SharedKeys.v06922, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 72), mark4, mark72, template10, [
       (EN.Certificate.SharedKeys.v06947, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 73), mark4, mark73, template10, [
       (EN.Certificate.SharedKeys.v06889, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 74), mark4, mark74, template10, [
       (EN.Certificate.SharedKeys.v06966, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 75), mark4, mark75, template10, [
       (EN.Certificate.SharedKeys.v06979, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 76), mark4, mark76, template10, [
       (EN.Certificate.SharedKeys.v06973, maskMove20)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0704
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0736


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 77), mark4, mark77, template10, [
      (EN.Certificate.SharedKeys.v06986, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 78), mark4, mark78, template28, [
       (EN.Certificate.SharedKeys.v01502, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 79), mark4, mark79, template29, [
       (EN.Certificate.SharedKeys.v05297, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 80), mark4, mark80, template28, [
       (EN.Certificate.SharedKeys.v01581, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 81), mark4, mark81, template29, [
       (EN.Certificate.SharedKeys.v05332, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 82), mark4, mark82, template28, [
       (EN.Certificate.SharedKeys.v01605, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 83), mark4, mark83, template29, [
       (EN.Certificate.SharedKeys.v05255, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 84), mark4, mark84, template28, [
       (EN.Certificate.SharedKeys.v01639, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 85), mark4, mark85, template29, [
       (EN.Certificate.SharedKeys.v05360, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 86), mark4, mark86, template28, [
       (EN.Certificate.SharedKeys.v01660, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 87), mark4, mark87, template29, [
       (EN.Certificate.SharedKeys.v05402, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 88), mark4, mark88, template28, [
       (EN.Certificate.SharedKeys.v01681, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 89), mark4, mark89, template29, [
       (EN.Certificate.SharedKeys.v05381, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 90), mark4, mark90, template29, [
       (EN.Certificate.SharedKeys.v05395, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 91), mark4, mark91, template30, [
       (EN.Certificate.SharedKeys.v05726, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 92), mark4, mark92, template30, [
       (EN.Certificate.SharedKeys.v05773, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 93), mark4, mark93, template30, [
       (EN.Certificate.SharedKeys.v05733, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 94), mark4, mark94, template30, [
       (EN.Certificate.SharedKeys.v05790, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 95), mark4, mark95, template30, [
       (EN.Certificate.SharedKeys.v05766, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 96), mark4, mark96, template30, [
       (EN.Certificate.SharedKeys.v05809, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 97), mark4, mark97, template30, [
       (EN.Certificate.SharedKeys.v05802, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 98), mark4, mark98, template30, [
       (EN.Certificate.SharedKeys.v05816, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 99), mark4, mark99, template31, [
       (EN.Certificate.SharedKeys.v06445, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 100), mark4, mark100, template31, [
       (EN.Certificate.SharedKeys.v06536, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 101), mark4, mark101, template31, [
       (EN.Certificate.SharedKeys.v06494, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 102), mark4, mark102, template31, [
       (EN.Certificate.SharedKeys.v06571, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 103), mark4, mark103, template31, [
       (EN.Certificate.SharedKeys.v06634, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 104), mark4, mark104, template31, [
       (EN.Certificate.SharedKeys.v06599, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 105), mark4, mark105, template31, [
       (EN.Certificate.SharedKeys.v06620, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 106), mark4, mark106, template31, [
       (EN.Certificate.SharedKeys.v06641, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 107), mark4, mark107, template32, [
       (EN.Certificate.SharedKeys.v06843, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 108), mark4, mark108, template32, [
       (EN.Certificate.SharedKeys.v06929, maskMove26)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0736
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0768


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 109), mark4, mark109, template32, [
      (EN.Certificate.SharedKeys.v06896, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 110), mark4, mark110, template32, [
       (EN.Certificate.SharedKeys.v06954, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 111), mark4, mark111, template32, [
       (EN.Certificate.SharedKeys.v06896, maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 112), mark4, mark112, template32, [
       (EN.Certificate.SharedKeys.v06993, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 113), mark4, mark113, template32, [
       (EN.Certificate.SharedKeys.v06979, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 114), mark4, mark114, template32, [
       (EN.Certificate.SharedKeys.v06979, maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 115), mark4, mark115, template32, [
       (EN.Certificate.SharedKeys.v06999, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 116), mark4, mark116, template11, [
       (EN.Certificate.SharedKeys.v08404, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 117), mark4, mark117, template11, [
       (EN.Certificate.SharedKeys.v08364, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 118), mark4, mark118, template11, [
       (EN.Certificate.SharedKeys.v08378, maskMove29)]⟩,
     ⟨(blockIndex 4), (blockIndex 119), mark4, mark119, template11, [
       (EN.Certificate.SharedKeys.v08424, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 120), mark4, mark120, template11, [
       (EN.Certificate.SharedKeys.v08438, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 121), mark4, mark121, template11, [
       (EN.Certificate.SharedKeys.v08452, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 122), mark4, mark122, template11, [
       (EN.Certificate.SharedKeys.v08445, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 123), mark4, mark123, template11, [
       (EN.Certificate.SharedKeys.v08458, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 124), mark4, mark124, template12, [
       (EN.Certificate.SharedKeys.v08500, maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 125), mark4, mark125, template12, [
       (EN.Certificate.SharedKeys.v08500, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 126), mark4, mark126, template12, [
       (EN.Certificate.SharedKeys.v08507, maskMove35)]⟩,
     ⟨(blockIndex 4), (blockIndex 127), mark4, mark127, template12, [
       (EN.Certificate.SharedKeys.v08518, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 128), mark4, mark128, template12, [
       (EN.Certificate.SharedKeys.v08507, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 129), mark4, mark129, template12, [
       (EN.Certificate.SharedKeys.v08523, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 130), mark4, mark130, template12, [
       (EN.Certificate.SharedKeys.v08528, maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 131), mark4, mark131, template12, [
       (EN.Certificate.SharedKeys.v08528, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 132), mark4, mark132, template12, [
       (EN.Certificate.SharedKeys.v08534, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 133), mark4, mark133, template13, [
       (EN.Certificate.SharedKeys.v09203, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 134), mark4, mark134, template13, [
       (EN.Certificate.SharedKeys.v09244, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 135), mark4, mark135, template13, [
       (EN.Certificate.SharedKeys.v09251, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 136), mark4, mark136, template13, [
       (EN.Certificate.SharedKeys.v09284, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 137), mark4, mark137, template13, [
       (EN.Certificate.SharedKeys.v09318, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 138), mark4, mark138, template13, [
       (EN.Certificate.SharedKeys.v09325, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 139), mark4, mark139, template13, [
       (EN.Certificate.SharedKeys.v09304, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 140), mark4, mark140, template13, [
       (EN.Certificate.SharedKeys.v09331, maskMove38)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0768
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0800


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 141), mark4, mark141, template13, [
      (EN.Certificate.SharedKeys.v09338, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 142), mark4, mark142, template14, [
       (EN.Certificate.SharedKeys.v09388, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 143), mark4, mark143, template14, [
       (EN.Certificate.SharedKeys.v09425, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 144), mark4, mark144, template14, [
       (EN.Certificate.SharedKeys.v09432, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 145), mark4, mark145, template14, [
       (EN.Certificate.SharedKeys.v09449, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 146), mark4, mark146, template14, [
       (EN.Certificate.SharedKeys.v09395, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 147), mark4, mark147, template14, [
       (EN.Certificate.SharedKeys.v09468, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 148), mark4, mark148, template14, [
       (EN.Certificate.SharedKeys.v09475, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 149), mark4, mark149, template14, [
       (EN.Certificate.SharedKeys.v09461, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 150), mark4, mark150, template14, [
       (EN.Certificate.SharedKeys.v09481, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 151), mark4, mark151, template14, [
       (EN.Certificate.SharedKeys.v09487, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 152), mark4, mark152, template15, [
       (EN.Certificate.SharedKeys.v01500, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 153), mark4, mark153, template16, [
       (EN.Certificate.SharedKeys.v07116, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 154), mark4, mark154, template15, [
       (EN.Certificate.SharedKeys.v01579, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 155), mark4, mark155, template16, [
       (EN.Certificate.SharedKeys.v07168, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 156), mark4, mark156, template15, [
       (EN.Certificate.SharedKeys.v01600, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 157), mark4, mark157, template16, [
       (EN.Certificate.SharedKeys.v07175, maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 158), mark4, mark158, template15, [
       (EN.Certificate.SharedKeys.v01637, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 159), mark4, mark159, template16, [
       (EN.Certificate.SharedKeys.v07142, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 160), mark4, mark160, template15, [
       (EN.Certificate.SharedKeys.v01658, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 161), mark4, mark161, template16, [
       (EN.Certificate.SharedKeys.v07189, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 162), mark4, mark162, template15, [
       (EN.Certificate.SharedKeys.v01679, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 163), mark4, mark163, template16, [
       (EN.Certificate.SharedKeys.v07196, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 164), mark4, mark164, template16, [
       (EN.Certificate.SharedKeys.v07202, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 165), mark4, mark165, template17, [
       (EN.Certificate.SharedKeys.v07314, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 166), mark4, mark166, template17, [
       (EN.Certificate.SharedKeys.v07367, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 167), mark4, mark167, template17, [
       (EN.Certificate.SharedKeys.v07373, maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 168), mark4, mark168, template17, [
       (EN.Certificate.SharedKeys.v07343, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 169), mark4, mark169, template17, [
       (EN.Certificate.SharedKeys.v07343, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 170), mark4, mark170, template17, [
       (EN.Certificate.SharedKeys.v07385, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 171), mark4, mark171, template17, [
       (EN.Certificate.SharedKeys.v07391, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 172), mark4, mark172, template17, [
       (EN.Certificate.SharedKeys.v07396, maskMove46)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0800
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0832


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 173), mark4, mark173, template18, [
      (EN.Certificate.SharedKeys.v07637, maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 174), mark4, mark174, template18, [
       (EN.Certificate.SharedKeys.v07691, maskMove50)]⟩,
     ⟨(blockIndex 4), (blockIndex 175), mark4, mark175, template18, [
       (EN.Certificate.SharedKeys.v07696, maskMove51)]⟩,
     ⟨(blockIndex 4), (blockIndex 176), mark4, mark176, template18, [
       (EN.Certificate.SharedKeys.v07665, maskMove50)]⟩,
     ⟨(blockIndex 4), (blockIndex 177), mark4, mark177, template18, [
       (EN.Certificate.SharedKeys.v07678, maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 178), mark4, mark178, template18, [
       (EN.Certificate.SharedKeys.v07685, maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 179), mark4, mark179, template18, [
       (EN.Certificate.SharedKeys.v07654, maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 180), mark4, mark180, template18, [
       (EN.Certificate.SharedKeys.v07700, maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 181), mark4, mark181, template19, [
       (EN.Certificate.SharedKeys.v07898, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 182), mark4, mark182, template19, [
       (EN.Certificate.SharedKeys.v08001, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 183), mark4, mark183, template19, [
       (EN.Certificate.SharedKeys.v08008, maskMove55)]⟩,
     ⟨(blockIndex 4), (blockIndex 184), mark4, mark184, template19, [
       (EN.Certificate.SharedKeys.v07968, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 185), mark4, mark185, template19, [
       (EN.Certificate.SharedKeys.v07936, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 186), mark4, mark186, template19, [
       (EN.Certificate.SharedKeys.v08041, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 187), mark4, mark187, template19, [
       (EN.Certificate.SharedKeys.v08048, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 188), mark4, mark188, template19, [
       (EN.Certificate.SharedKeys.v08028, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 189), mark4, mark189, template19, [
       (EN.Certificate.SharedKeys.v08054, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 190), mark4, mark190, template20, [
       (EN.Certificate.SharedKeys.v09827, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 191), mark4, mark191, template20, [
       (EN.Certificate.SharedKeys.v09876, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 192), mark4, mark192, template20, [
       (EN.Certificate.SharedKeys.v09953, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 193), mark4, mark193, template20, [
       (EN.Certificate.SharedKeys.v09918, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 194), mark4, mark194, template20, [
       (EN.Certificate.SharedKeys.v09981, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 195), mark4, mark195, template20, [
       (EN.Certificate.SharedKeys.v09988, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 196), mark4, mark196, template20, [
       (EN.Certificate.SharedKeys.v09995, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 197), mark4, mark197, template20, [
       (EN.Certificate.SharedKeys.v10002, maskMove56)]⟩,
     ⟨(blockIndex 4), (blockIndex 198), mark4, mark198, template21, [
       (EN.Certificate.SharedKeys.v10084, maskMove57)]⟩,
     ⟨(blockIndex 4), (blockIndex 199), mark4, mark199, template21, [
       (EN.Certificate.SharedKeys.v10124, maskMove57)]⟩,
     ⟨(blockIndex 4), (blockIndex 200), mark4, mark200, template21, [
       (EN.Certificate.SharedKeys.v10164, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 201), mark4, mark201, template21, [
       (EN.Certificate.SharedKeys.v10150, maskMove57)]⟩,
     ⟨(blockIndex 4), (blockIndex 202), mark4, mark202, template21, [
       (EN.Certificate.SharedKeys.v10098, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 203), mark4, mark203, template21, [
       (EN.Certificate.SharedKeys.v10178, maskMove57)]⟩,
     ⟨(blockIndex 4), (blockIndex 204), mark4, mark204, template21, [
       (EN.Certificate.SharedKeys.v10185, maskMove57)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0832
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0864


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 205), mark4, mark205, template21, [
      (EN.Certificate.SharedKeys.v10192, maskMove57)]⟩,
     ⟨(blockIndex 4), (blockIndex 206), mark4, mark206, template21, [
       (EN.Certificate.SharedKeys.v10197, maskMove57)]⟩,
     ⟨(blockIndex 4), (blockIndex 207), mark4, mark207, template22, [
       (EN.Certificate.SharedKeys.v10446, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 208), mark4, mark208, template22, [
       (EN.Certificate.SharedKeys.v10502, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 209), mark4, mark209, template22, [
       (EN.Certificate.SharedKeys.v10593, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 210), mark4, mark210, template22, [
       (EN.Certificate.SharedKeys.v10551, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 211), mark4, mark211, template22, [
       (EN.Certificate.SharedKeys.v10656, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 212), mark4, mark212, template22, [
       (EN.Certificate.SharedKeys.v10663, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 213), mark4, mark213, template22, [
       (EN.Certificate.SharedKeys.v10628, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 214), mark4, mark214, template22, [
       (EN.Certificate.SharedKeys.v10670, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 215), mark4, mark215, template22, [
       (EN.Certificate.SharedKeys.v10677, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 216), mark4, mark216, template23, [
       (EN.Certificate.SharedKeys.v10766, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 217), mark4, mark217, template23, [
       (EN.Certificate.SharedKeys.v10811, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 218), mark4, mark218, template23, [
       (EN.Certificate.SharedKeys.v10858, maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 219), mark4, mark219, template23, [
       (EN.Certificate.SharedKeys.v10844, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 220), mark4, mark220, template23, [
       (EN.Certificate.SharedKeys.v10780, maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 221), mark4, mark221, template23, [
       (EN.Certificate.SharedKeys.v10891, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 222), mark4, mark222, template23, [
       (EN.Certificate.SharedKeys.v10898, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 223), mark4, mark223, template23, [
       (EN.Certificate.SharedKeys.v10877, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 224), mark4, mark224, template23, [
       (EN.Certificate.SharedKeys.v10905, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 225), mark4, mark225, template23, [
       (EN.Certificate.SharedKeys.v10910, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 226), mark4, mark226, template33, [
       (EN.Certificate.SharedKeys.v09834, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 227), mark4, mark227, template33, [
       (EN.Certificate.SharedKeys.v09960, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 228), mark4, mark228, template33, [
       (EN.Certificate.SharedKeys.v09883, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 229), mark4, mark229, template33, [
       (EN.Certificate.SharedKeys.v09925, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 230), mark4, mark230, template33, [
       (EN.Certificate.SharedKeys.v10009, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 231), mark4, mark231, template33, [
       (EN.Certificate.SharedKeys.v09988, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 232), mark4, mark232, template33, [
       (EN.Certificate.SharedKeys.v10016, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 233), mark4, mark233, template33, [
       (EN.Certificate.SharedKeys.v10023, maskMove62)]⟩,
     ⟨(blockIndex 4), (blockIndex 234), mark4, mark234, template34, [
       (EN.Certificate.SharedKeys.v10091, maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 235), mark4, mark235, template34, [
       (EN.Certificate.SharedKeys.v10171, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 236), mark4, mark236, template34, [
       (EN.Certificate.SharedKeys.v10131, maskMove63)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0864
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0896


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 237), mark4, mark237, template34, [
      (EN.Certificate.SharedKeys.v10157, maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 238), mark4, mark238, template34, [
       (EN.Certificate.SharedKeys.v10105, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 239), mark4, mark239, template34, [
       (EN.Certificate.SharedKeys.v10204, maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 240), mark4, mark240, template34, [
       (EN.Certificate.SharedKeys.v10185, maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 241), mark4, mark241, template34, [
       (EN.Certificate.SharedKeys.v10197, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 242), mark4, mark242, template34, [
       (EN.Certificate.SharedKeys.v10211, maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 243), mark4, mark243, template35, [
       (EN.Certificate.SharedKeys.v10453, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 244), mark4, mark244, template35, [
       (EN.Certificate.SharedKeys.v10600, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 245), mark4, mark245, template35, [
       (EN.Certificate.SharedKeys.v10509, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 246), mark4, mark246, template35, [
       (EN.Certificate.SharedKeys.v10558, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 247), mark4, mark247, template35, [
       (EN.Certificate.SharedKeys.v10684, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 248), mark4, mark248, template35, [
       (EN.Certificate.SharedKeys.v10663, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 249), mark4, mark249, template35, [
       (EN.Certificate.SharedKeys.v10635, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 250), mark4, mark250, template35, [
       (EN.Certificate.SharedKeys.v10691, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 251), mark4, mark251, template35, [
       (EN.Certificate.SharedKeys.v10698, maskMove65)]⟩,
     ⟨(blockIndex 4), (blockIndex 252), mark4, mark252, template36, [
       (EN.Certificate.SharedKeys.v10773, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 253), mark4, mark253, template36, [
       (EN.Certificate.SharedKeys.v10865, maskMove67)]⟩,
     ⟨(blockIndex 4), (blockIndex 254), mark4, mark254, template36, [
       (EN.Certificate.SharedKeys.v10818, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 255), mark4, mark255, template36, [
       (EN.Certificate.SharedKeys.v10851, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 256), mark4, mark256, template36, [
       (EN.Certificate.SharedKeys.v10787, maskMove67)]⟩,
     ⟨(blockIndex 4), (blockIndex 257), mark4, mark257, template36, [
       (EN.Certificate.SharedKeys.v10917, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 258), mark4, mark258, template36, [
       (EN.Certificate.SharedKeys.v10898, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 259), mark4, mark259, template36, [
       (EN.Certificate.SharedKeys.v10884, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 260), mark4, mark260, template36, [
       (EN.Certificate.SharedKeys.v10910, maskMove67)]⟩,
     ⟨(blockIndex 4), (blockIndex 261), mark4, mark261, template36, [
       (EN.Certificate.SharedKeys.v10924, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 262), mark4, mark262, template24, [
       (EN.Certificate.SharedKeys.v11108, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 263), mark4, mark263, template24, [
       (EN.Certificate.SharedKeys.v11156, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 264), mark4, mark264, template24, [
       (EN.Certificate.SharedKeys.v11163, maskMove69)]⟩,
     ⟨(blockIndex 4), (blockIndex 265), mark4, mark265, template24, [
       (EN.Certificate.SharedKeys.v11189, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 266), mark4, mark266, template24, [
       (EN.Certificate.SharedKeys.v11243, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 267), mark4, mark267, template24, [
       (EN.Certificate.SharedKeys.v11250, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 268), mark4, mark268, template24, [
       (EN.Certificate.SharedKeys.v11216, maskMove68)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0896
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0928


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 269), mark4, mark269, template24, [
      (EN.Certificate.SharedKeys.v11223, maskMove69)]⟩,
     ⟨(blockIndex 4), (blockIndex 270), mark4, mark270, template24, [
       (EN.Certificate.SharedKeys.v11236, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 271), mark4, mark271, template25, [
       (EN.Certificate.SharedKeys.v11333, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 272), mark4, mark272, template25, [
       (EN.Certificate.SharedKeys.v11381, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 273), mark4, mark273, template25, [
       (EN.Certificate.SharedKeys.v11388, maskMove71)]⟩,
     ⟨(blockIndex 4), (blockIndex 274), mark4, mark274, template25, [
       (EN.Certificate.SharedKeys.v11414, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 275), mark4, mark275, template25, [
       (EN.Certificate.SharedKeys.v11294, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 276), mark4, mark276, template25, [
       (EN.Certificate.SharedKeys.v11468, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 277), mark4, mark277, template25, [
       (EN.Certificate.SharedKeys.v11475, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 278), mark4, mark278, template25, [
       (EN.Certificate.SharedKeys.v11441, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 279), mark4, mark279, template25, [
       (EN.Certificate.SharedKeys.v11448, maskMove71)]⟩,
     ⟨(blockIndex 4), (blockIndex 280), mark4, mark280, template25, [
       (EN.Certificate.SharedKeys.v11461, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 281), mark4, mark281, template26, [
       (EN.Certificate.SharedKeys.v11518, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 282), mark4, mark282, template26, [
       (EN.Certificate.SharedKeys.v11563, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 283), mark4, mark283, template26, [
       (EN.Certificate.SharedKeys.v11570, maskMove73)]⟩,
     ⟨(blockIndex 4), (blockIndex 284), mark4, mark284, template26, [
       (EN.Certificate.SharedKeys.v11588, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 285), mark4, mark285, template26, [
       (EN.Certificate.SharedKeys.v11595, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 286), mark4, mark286, template26, [
       (EN.Certificate.SharedKeys.v11601, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 287), mark4, mark287, template26, [
       (EN.Certificate.SharedKeys.v11518, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 288), mark4, mark288, template26, [
       (EN.Certificate.SharedKeys.v11563, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 289), mark4, mark289, template26, [
       (EN.Certificate.SharedKeys.v11570, maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 290), mark4, mark290, template26, [
       (EN.Certificate.SharedKeys.v11588, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 291), mark4, mark291, template27, [
       (EN.Certificate.SharedKeys.v11673, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 292), mark4, mark292, template27, [
       (EN.Certificate.SharedKeys.v11718, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 293), mark4, mark293, template27, [
       (EN.Certificate.SharedKeys.v11725, maskMove77)]⟩,
     ⟨(blockIndex 4), (blockIndex 294), mark4, mark294, template27, [
       (EN.Certificate.SharedKeys.v11743, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 295), mark4, mark295, template27, [
       (EN.Certificate.SharedKeys.v11630, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 296), mark4, mark296, template27, [
       (EN.Certificate.SharedKeys.v11750, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 297), mark4, mark297, template27, [
       (EN.Certificate.SharedKeys.v11756, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 298), mark4, mark298, template27, [
       (EN.Certificate.SharedKeys.v11673, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 299), mark4, mark299, template27, [
       (EN.Certificate.SharedKeys.v11718, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 300), mark4, mark300, template27, [
       (EN.Certificate.SharedKeys.v11725, maskMove79)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0928
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0960


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 301), mark4, mark301, template27, [
      (EN.Certificate.SharedKeys.v11743, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), mark6, mark6, template37, [
       (EN.Certificate.SharedKeys.v01461, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 7), mark6, mark7, template38, [
       (EN.Certificate.SharedKeys.v04131, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), mark6, mark8, template37, [
       (EN.Certificate.SharedKeys.v01482, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), mark6, mark9, template38, [
       (EN.Certificate.SharedKeys.v04137, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), mark6, mark12, template37, [
       (EN.Certificate.SharedKeys.v01498, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), mark6, mark13, template38, [
       (EN.Certificate.SharedKeys.v04143, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), mark6, mark14, template38, [
       (EN.Certificate.SharedKeys.v04143, maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), mark6, mark15, template37, [
       (EN.Certificate.SharedKeys.v01519, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), mark6, mark16, template38, [
       (EN.Certificate.SharedKeys.v04149, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), mark6, mark19, template39, [
       (EN.Certificate.SharedKeys.v01460, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), mark6, mark20, template40, [
       (EN.Certificate.SharedKeys.v04258, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), mark6, mark21, template39, [
       (EN.Certificate.SharedKeys.v01481, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), mark6, mark22, template40, [
       (EN.Certificate.SharedKeys.v04265, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), mark6, mark25, template39, [
       (EN.Certificate.SharedKeys.v01497, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), mark6, mark26, template40, [
       (EN.Certificate.SharedKeys.v04271, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), mark6, mark27, template39, [
       (EN.Certificate.SharedKeys.v01518, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), mark6, mark28, template40, [
       (EN.Certificate.SharedKeys.v04264, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), mark6, mark31, template40, [
       (EN.Certificate.SharedKeys.v04270, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), mark6, mark32, template41, [
       (EN.Certificate.SharedKeys.v04376, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), mark6, mark33, template41, [
       (EN.Certificate.SharedKeys.v04382, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), mark6, mark35, template41, [
       (EN.Certificate.SharedKeys.v04387, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), mark6, mark36, template41, [
       (EN.Certificate.SharedKeys.v04382, maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), mark6, mark37, template41, [
       (EN.Certificate.SharedKeys.v04393, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), mark6, mark39, template41, [
       (EN.Certificate.SharedKeys.v04393, maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 40), mark6, mark40, template42, [
       (EN.Certificate.SharedKeys.v01459, maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), mark6, mark41, template43, [
       (EN.Certificate.SharedKeys.v05268, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), mark6, mark42, template42, [
       (EN.Certificate.SharedKeys.v01480, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), mark6, mark43, template43, [
       (EN.Certificate.SharedKeys.v05226, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), mark6, mark44, template42, [
       (EN.Certificate.SharedKeys.v01479, maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), mark6, mark45, template43, [
       (EN.Certificate.SharedKeys.v05275, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), mark6, mark46, template42, [
       (EN.Certificate.SharedKeys.v01496, maskMove1)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0960
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives0992


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 47), mark6, mark47, template43, [
      (EN.Certificate.SharedKeys.v05282, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), mark6, mark48, template42, [
       (EN.Certificate.SharedKeys.v01517, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), mark6, mark49, template43, [
       (EN.Certificate.SharedKeys.v05289, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), mark6, mark50, template42, [
       (EN.Certificate.SharedKeys.v01516, maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), mark6, mark51, template43, [
       (EN.Certificate.SharedKeys.v05303, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), mark6, mark52, template43, [
       (EN.Certificate.SharedKeys.v05296, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), mark6, mark53, template44, [
       (EN.Certificate.SharedKeys.v05692, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), mark6, mark54, template44, [
       (EN.Certificate.SharedKeys.v05697, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), mark6, mark55, template44, [
       (EN.Certificate.SharedKeys.v05711, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), mark6, mark56, template44, [
       (EN.Certificate.SharedKeys.v05718, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), mark6, mark57, template44, [
       (EN.Certificate.SharedKeys.v05704, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), mark6, mark58, template44, [
       (EN.Certificate.SharedKeys.v05725, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), mark6, mark59, template44, [
       (EN.Certificate.SharedKeys.v05732, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), mark6, mark60, template44, [
       (EN.Certificate.SharedKeys.v05739, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), mark6, mark61, template45, [
       (EN.Certificate.SharedKeys.v06409, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), mark6, mark62, template45, [
       (EN.Certificate.SharedKeys.v06416, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), mark6, mark63, template45, [
       (EN.Certificate.SharedKeys.v06423, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), mark6, mark64, template45, [
       (EN.Certificate.SharedKeys.v06430, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), mark6, mark65, template45, [
       (EN.Certificate.SharedKeys.v06437, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), mark6, mark66, template45, [
       (EN.Certificate.SharedKeys.v06451, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), mark6, mark67, template45, [
       (EN.Certificate.SharedKeys.v06444, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), mark6, mark68, template45, [
       (EN.Certificate.SharedKeys.v06458, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), mark6, mark69, template46, [
       (EN.Certificate.SharedKeys.v06816, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), mark6, mark70, template46, [
       (EN.Certificate.SharedKeys.v06823, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), mark6, mark71, template46, [
       (EN.Certificate.SharedKeys.v06829, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), mark6, mark72, template46, [
       (EN.Certificate.SharedKeys.v06835, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), mark6, mark73, template46, [
       (EN.Certificate.SharedKeys.v06823, maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), mark6, mark74, template46, [
       (EN.Certificate.SharedKeys.v06842, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), mark6, mark75, template46, [
       (EN.Certificate.SharedKeys.v06848, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), mark6, mark76, template46, [
       (EN.Certificate.SharedKeys.v06842, maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), mark6, mark77, template46, [
       (EN.Certificate.SharedKeys.v06854, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), mark6, mark116, template47, [
       (EN.Certificate.SharedKeys.v08397, maskMove28)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives0992
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10016


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 55), (blockIndex 274), mark55, mark274, template295, [
      (EN.Certificate.SharedKeys.v28045, maskMove555), (EN.Certificate.SharedKeys.v30183,
      maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 275), mark55, mark275, template295, [
       (EN.Certificate.SharedKeys.v28034, maskMove554), (EN.Certificate.SharedKeys.v30148,
       maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 276), mark55, mark276, template295, [
       (EN.Certificate.SharedKeys.v28048, maskMove555), (EN.Certificate.SharedKeys.v30188,
       maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 277), mark55, mark277, template295, [
       (EN.Certificate.SharedKeys.v28052, maskMove555), (EN.Certificate.SharedKeys.v30190,
       maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 278), mark55, mark278, template295, [
       (EN.Certificate.SharedKeys.v28047, maskMove555), (EN.Certificate.SharedKeys.v30184,
       maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 279), mark55, mark279, template295, [
       (EN.Certificate.SharedKeys.v28050, maskMove555), (EN.Certificate.SharedKeys.v30185,
       maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 280), mark55, mark280, template295, [
       (EN.Certificate.SharedKeys.v28051, maskMove555), (EN.Certificate.SharedKeys.v30187,
       maskMove1323)]⟩,
     ⟨(blockIndex 55), (blockIndex 281), mark55, mark281, template296, [
       (EN.Certificate.SharedKeys.v29504, maskMove562), (EN.Certificate.SharedKeys.v30239,
       maskMove1331)]⟩,
     ⟨(blockIndex 55), (blockIndex 282), mark55, mark282, template296, [
       (EN.Certificate.SharedKeys.v29493, maskMove562), (EN.Certificate.SharedKeys.v30238,
       maskMove1332)]⟩,
     ⟨(blockIndex 55), (blockIndex 283), mark55, mark283, template296, [
       (EN.Certificate.SharedKeys.v29514, maskMove562), (EN.Certificate.SharedKeys.v30249,
       maskMove1332)]⟩,
     ⟨(blockIndex 55), (blockIndex 284), mark55, mark284, template296, [
       (EN.Certificate.SharedKeys.v29516, maskMove562), (EN.Certificate.SharedKeys.v30251,
       maskMove1332)]⟩,
     ⟨(blockIndex 55), (blockIndex 285), mark55, mark285, template296, [
       (EN.Certificate.SharedKeys.v29521, maskMove562), (EN.Certificate.SharedKeys.v30255,
       maskMove1332)]⟩,
     ⟨(blockIndex 55), (blockIndex 286), mark55, mark286, template296, [
       (EN.Certificate.SharedKeys.v29523, maskMove562), (EN.Certificate.SharedKeys.v30257,
       maskMove1332)]⟩,
     ⟨(blockIndex 55), (blockIndex 287), mark55, mark287, template296, [
       (EN.Certificate.SharedKeys.v29518, maskMove562), (EN.Certificate.SharedKeys.v30244,
       maskMove1333)]⟩,
     ⟨(blockIndex 55), (blockIndex 288), mark55, mark288, template296, [
       (EN.Certificate.SharedKeys.v29517, maskMove562), (EN.Certificate.SharedKeys.v30243,
       maskMove1334)]⟩,
     ⟨(blockIndex 55), (blockIndex 289), mark55, mark289, template296, [
       (EN.Certificate.SharedKeys.v29519, maskMove562), (EN.Certificate.SharedKeys.v30252,
       maskMove1332)]⟩,
     ⟨(blockIndex 55), (blockIndex 290), mark55, mark290, template296, [
       (EN.Certificate.SharedKeys.v29520, maskMove562), (EN.Certificate.SharedKeys.v30254,
       maskMove1332)]⟩,
     ⟨(blockIndex 55), (blockIndex 291), mark55, mark291, template297, [
       (EN.Certificate.SharedKeys.v29595, maskMove565), (EN.Certificate.SharedKeys.v30275,
       maskMove1336)]⟩,
     ⟨(blockIndex 55), (blockIndex 292), mark55, mark292, template297, [
       (EN.Certificate.SharedKeys.v29584, maskMove565), (EN.Certificate.SharedKeys.v30274,
       maskMove1337)]⟩,
     ⟨(blockIndex 55), (blockIndex 293), mark55, mark293, template297, [
       (EN.Certificate.SharedKeys.v29605, maskMove565), (EN.Certificate.SharedKeys.v30285,
       maskMove1337)]⟩,
     ⟨(blockIndex 55), (blockIndex 294), mark55, mark294, template297, [
       (EN.Certificate.SharedKeys.v29607, maskMove565), (EN.Certificate.SharedKeys.v30287,
       maskMove1337)]⟩,
     ⟨(blockIndex 55), (blockIndex 295), mark55, mark295, template297, [
       (EN.Certificate.SharedKeys.v29572, maskMove565), (EN.Certificate.SharedKeys.v30268,
       maskMove1337)]⟩,
     ⟨(blockIndex 55), (blockIndex 296), mark55, mark296, template297, [
       (EN.Certificate.SharedKeys.v29612, maskMove565), (EN.Certificate.SharedKeys.v30291,
       maskMove1337)]⟩,
     ⟨(blockIndex 55), (blockIndex 297), mark55, mark297, template297, [
       (EN.Certificate.SharedKeys.v29614, maskMove565), (EN.Certificate.SharedKeys.v30293,
       maskMove1337)]⟩,
     ⟨(blockIndex 55), (blockIndex 298), mark55, mark298, template297, [
       (EN.Certificate.SharedKeys.v29609, maskMove565), (EN.Certificate.SharedKeys.v30280,
       maskMove1338)]⟩,
     ⟨(blockIndex 55), (blockIndex 299), mark55, mark299, template297, [
       (EN.Certificate.SharedKeys.v29608, maskMove565), (EN.Certificate.SharedKeys.v30279,
       maskMove1339)]⟩,
     ⟨(blockIndex 55), (blockIndex 300), mark55, mark300, template297, [
       (EN.Certificate.SharedKeys.v29610, maskMove565), (EN.Certificate.SharedKeys.v30288,
       maskMove1337)]⟩,
     ⟨(blockIndex 55), (blockIndex 301), mark55, mark301, template297, [
       (EN.Certificate.SharedKeys.v29611, maskMove565), (EN.Certificate.SharedKeys.v30290,
       maskMove1337)]⟩,
     ⟨(blockIndex 56), (blockIndex 56), mark56, mark56, template271, [
       (EN.Certificate.SharedKeys.v17225, maskMove142), (EN.Certificate.SharedKeys.v22467,
       maskMove886)]⟩,
     ⟨(blockIndex 56), (blockIndex 57), mark56, mark57, template271, [
       (EN.Certificate.SharedKeys.v17220, maskMove143), (EN.Certificate.SharedKeys.v22455,
       maskMove887)]⟩,
     ⟨(blockIndex 56), (blockIndex 58), mark56, mark58, template271, [
       (EN.Certificate.SharedKeys.v17226, maskMove142), (EN.Certificate.SharedKeys.v22468,
       maskMove886)]⟩,
     ⟨(blockIndex 56), (blockIndex 59), mark56, mark59, template271, [
       (EN.Certificate.SharedKeys.v17228, maskMove142), (EN.Certificate.SharedKeys.v22469,
       maskMove886)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10016
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10048


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 60), mark56, mark60, template271, [
      (EN.Certificate.SharedKeys.v17227, maskMove143), (EN.Certificate.SharedKeys.v22470,
      maskMove887)]⟩,
     ⟨(blockIndex 56), (blockIndex 61), mark56, mark61, template272, [
       (EN.Certificate.SharedKeys.v18682, maskMove146), (EN.Certificate.SharedKeys.v23014,
       maskMove889)]⟩,
     ⟨(blockIndex 56), (blockIndex 62), mark56, mark62, template272, [
       (EN.Certificate.SharedKeys.v18682, maskMove147), (EN.Certificate.SharedKeys.v23024,
       maskMove889)]⟩,
     ⟨(blockIndex 56), (blockIndex 63), mark56, mark63, template272, [
       (EN.Certificate.SharedKeys.v18690, maskMove147), (EN.Certificate.SharedKeys.v23041,
       maskMove889)]⟩,
     ⟨(blockIndex 56), (blockIndex 64), mark56, mark64, template272, [
       (EN.Certificate.SharedKeys.v18696, maskMove146), (EN.Certificate.SharedKeys.v23048,
       maskMove889)]⟩,
     ⟨(blockIndex 56), (blockIndex 65), mark56, mark65, template272, [
       (EN.Certificate.SharedKeys.v18697, maskMove146), (EN.Certificate.SharedKeys.v23049,
       maskMove889)]⟩,
     ⟨(blockIndex 56), (blockIndex 66), mark56, mark66, template272, [
       (EN.Certificate.SharedKeys.v18699, maskMove146), (EN.Certificate.SharedKeys.v23051,
       maskMove889)]⟩,
     ⟨(blockIndex 56), (blockIndex 67), mark56, mark67, template272, [
       (EN.Certificate.SharedKeys.v18698, maskMove146), (EN.Certificate.SharedKeys.v23050,
       maskMove889)]⟩,
     ⟨(blockIndex 56), (blockIndex 68), mark56, mark68, template272, [
       (EN.Certificate.SharedKeys.v18698, maskMove147), (EN.Certificate.SharedKeys.v23052,
       maskMove889)]⟩,
     ⟨(blockIndex 56), (blockIndex 69), mark56, mark69, template273, [
       (EN.Certificate.SharedKeys.v18796, maskMove149), (EN.Certificate.SharedKeys.v23122,
       maskMove892)]⟩,
     ⟨(blockIndex 56), (blockIndex 70), mark56, mark70, template273, [
       (EN.Certificate.SharedKeys.v18796, maskMove150), (EN.Certificate.SharedKeys.v23131,
       maskMove892)]⟩,
     ⟨(blockIndex 56), (blockIndex 71), mark56, mark71, template273, [
       (EN.Certificate.SharedKeys.v18810, maskMove150), (EN.Certificate.SharedKeys.v23146,
       maskMove892)]⟩,
     ⟨(blockIndex 56), (blockIndex 72), mark56, mark72, template273, [
       (EN.Certificate.SharedKeys.v18816, maskMove149), (EN.Certificate.SharedKeys.v23151,
       maskMove892)]⟩,
     ⟨(blockIndex 56), (blockIndex 73), mark56, mark73, template273, [
       (EN.Certificate.SharedKeys.v18804, maskMove149), (EN.Certificate.SharedKeys.v23131,
       maskMove893)]⟩,
     ⟨(blockIndex 56), (blockIndex 74), mark56, mark74, template273, [
       (EN.Certificate.SharedKeys.v18817, maskMove149), (EN.Certificate.SharedKeys.v23152,
       maskMove892)]⟩,
     ⟨(blockIndex 56), (blockIndex 75), mark56, mark75, template273, [
       (EN.Certificate.SharedKeys.v18819, maskMove149), (EN.Certificate.SharedKeys.v23153,
       maskMove892)]⟩,
     ⟨(blockIndex 56), (blockIndex 76), mark56, mark76, template273, [
       (EN.Certificate.SharedKeys.v18818, maskMove149), (EN.Certificate.SharedKeys.v23152,
       maskMove893)]⟩,
     ⟨(blockIndex 56), (blockIndex 77), mark56, mark77, template273, [
       (EN.Certificate.SharedKeys.v18818, maskMove150), (EN.Certificate.SharedKeys.v23154,
       maskMove892)]⟩,
     ⟨(blockIndex 56), (blockIndex 94), mark56, mark94, template274, [
       (EN.Certificate.SharedKeys.v18365, maskMove178), (EN.Certificate.SharedKeys.v25733,
       maskMove926)]⟩,
     ⟨(blockIndex 56), (blockIndex 95), mark56, mark95, template274, [
       (EN.Certificate.SharedKeys.v18360, maskMove178), (EN.Certificate.SharedKeys.v25729,
       maskMove924)]⟩,
     ⟨(blockIndex 56), (blockIndex 96), mark56, mark96, template274, [
       (EN.Certificate.SharedKeys.v18366, maskMove178), (EN.Certificate.SharedKeys.v25734,
       maskMove922)]⟩,
     ⟨(blockIndex 56), (blockIndex 97), mark56, mark97, template274, [
       (EN.Certificate.SharedKeys.v18366, maskMove179), (EN.Certificate.SharedKeys.v25734,
       maskMove928)]⟩,
     ⟨(blockIndex 56), (blockIndex 98), mark56, mark98, template274, [
       (EN.Certificate.SharedKeys.v18367, maskMove179), (EN.Certificate.SharedKeys.v25734,
       maskMove930)]⟩,
     ⟨(blockIndex 56), (blockIndex 99), mark56, mark99, template275, [
       (EN.Certificate.SharedKeys.v22284, maskMove181), (EN.Certificate.SharedKeys.v26320,
       maskMove932)]⟩,
     ⟨(blockIndex 56), (blockIndex 100), mark56, mark100, template275, [
       (EN.Certificate.SharedKeys.v22275, maskMove181), (EN.Certificate.SharedKeys.v26339,
       maskMove932)]⟩,
     ⟨(blockIndex 56), (blockIndex 101), mark56, mark101, template275, [
       (EN.Certificate.SharedKeys.v22292, maskMove181), (EN.Certificate.SharedKeys.v26347,
       maskMove932)]⟩,
     ⟨(blockIndex 56), (blockIndex 102), mark56, mark102, template275, [
       (EN.Certificate.SharedKeys.v22305, maskMove181), (EN.Certificate.SharedKeys.v26354,
       maskMove932)]⟩,
     ⟨(blockIndex 56), (blockIndex 103), mark56, mark103, template275, [
       (EN.Certificate.SharedKeys.v22306, maskMove181), (EN.Certificate.SharedKeys.v26356,
       maskMove932)]⟩,
     ⟨(blockIndex 56), (blockIndex 104), mark56, mark104, template275, [
       (EN.Certificate.SharedKeys.v22308, maskMove181), (EN.Certificate.SharedKeys.v26357,
       maskMove932)]⟩,
     ⟨(blockIndex 56), (blockIndex 105), mark56, mark105, template275, [
       (EN.Certificate.SharedKeys.v22309, maskMove181), (EN.Certificate.SharedKeys.v26355,
       maskMove932)]⟩,
     ⟨(blockIndex 56), (blockIndex 106), mark56, mark106, template275, [
       (EN.Certificate.SharedKeys.v22310, maskMove181), (EN.Certificate.SharedKeys.v26359,
       maskMove932)]⟩,
     ⟨(blockIndex 56), (blockIndex 107), mark56, mark107, template276, [
       (EN.Certificate.SharedKeys.v22447, maskMove184), (EN.Certificate.SharedKeys.v26387,
       maskMove934)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10048
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10080


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 108), mark56, mark108, template276, [
      (EN.Certificate.SharedKeys.v22439, maskMove184), (EN.Certificate.SharedKeys.v26397,
      maskMove935)]⟩,
     ⟨(blockIndex 56), (blockIndex 109), mark56, mark109, template276, [
       (EN.Certificate.SharedKeys.v22455, maskMove184), (EN.Certificate.SharedKeys.v26405,
       maskMove934)]⟩,
     ⟨(blockIndex 56), (blockIndex 110), mark56, mark110, template276, [
       (EN.Certificate.SharedKeys.v22467, maskMove184), (EN.Certificate.SharedKeys.v26410,
       maskMove934)]⟩,
     ⟨(blockIndex 56), (blockIndex 111), mark56, mark111, template276, [
       (EN.Certificate.SharedKeys.v22455, maskMove185), (EN.Certificate.SharedKeys.v26387,
       maskMove935)]⟩,
     ⟨(blockIndex 56), (blockIndex 112), mark56, mark112, template276, [
       (EN.Certificate.SharedKeys.v22468, maskMove184), (EN.Certificate.SharedKeys.v26412,
       maskMove934)]⟩,
     ⟨(blockIndex 56), (blockIndex 113), mark56, mark113, template276, [
       (EN.Certificate.SharedKeys.v22470, maskMove184), (EN.Certificate.SharedKeys.v26413,
       maskMove934)]⟩,
     ⟨(blockIndex 56), (blockIndex 114), mark56, mark114, template276, [
       (EN.Certificate.SharedKeys.v22470, maskMove185), (EN.Certificate.SharedKeys.v26411,
       maskMove934)]⟩,
     ⟨(blockIndex 56), (blockIndex 115), mark56, mark115, template276, [
       (EN.Certificate.SharedKeys.v22471, maskMove184), (EN.Certificate.SharedKeys.v26413,
       maskMove935)]⟩,
     ⟨(blockIndex 56), (blockIndex 116), mark56, mark116, template277, [
       (EN.Certificate.SharedKeys.v19164, maskMove235), (EN.Certificate.SharedKeys.v26339,
       maskMove980)]⟩,
     ⟨(blockIndex 56), (blockIndex 117), mark56, mark117, template277, [
       (EN.Certificate.SharedKeys.v19147, maskMove235), (EN.Certificate.SharedKeys.v26320,
       maskMove980)]⟩,
     ⟨(blockIndex 56), (blockIndex 118), mark56, mark118, template277, [
       (EN.Certificate.SharedKeys.v19156, maskMove235), (EN.Certificate.SharedKeys.v26330,
       maskMove980)]⟩,
     ⟨(blockIndex 56), (blockIndex 119), mark56, mark119, template277, [
       (EN.Certificate.SharedKeys.v19177, maskMove235), (EN.Certificate.SharedKeys.v26354,
       maskMove980)]⟩,
     ⟨(blockIndex 56), (blockIndex 120), mark56, mark120, template277, [
       (EN.Certificate.SharedKeys.v19178, maskMove235), (EN.Certificate.SharedKeys.v26356,
       maskMove980)]⟩,
     ⟨(blockIndex 56), (blockIndex 121), mark56, mark121, template277, [
       (EN.Certificate.SharedKeys.v19181, maskMove235), (EN.Certificate.SharedKeys.v26360,
       maskMove980)]⟩,
     ⟨(blockIndex 56), (blockIndex 122), mark56, mark122, template277, [
       (EN.Certificate.SharedKeys.v19179, maskMove235), (EN.Certificate.SharedKeys.v26355,
       maskMove980)]⟩,
     ⟨(blockIndex 56), (blockIndex 123), mark56, mark123, template277, [
       (EN.Certificate.SharedKeys.v19182, maskMove235), (EN.Certificate.SharedKeys.v26358,
       maskMove980)]⟩,
     ⟨(blockIndex 56), (blockIndex 124), mark56, mark124, template278, [
       (EN.Certificate.SharedKeys.v19311, maskMove238), (EN.Certificate.SharedKeys.v26397,
       maskMove983)]⟩,
     ⟨(blockIndex 56), (blockIndex 125), mark56, mark125, template278, [
       (EN.Certificate.SharedKeys.v19297, maskMove238), (EN.Certificate.SharedKeys.v26387,
       maskMove984)]⟩,
     ⟨(blockIndex 56), (blockIndex 126), mark56, mark126, template278, [
       (EN.Certificate.SharedKeys.v19304, maskMove238), (EN.Certificate.SharedKeys.v26397,
       maskMove984)]⟩,
     ⟨(blockIndex 56), (blockIndex 127), mark56, mark127, template278, [
       (EN.Certificate.SharedKeys.v19322, maskMove238), (EN.Certificate.SharedKeys.v26410,
       maskMove984)]⟩,
     ⟨(blockIndex 56), (blockIndex 128), mark56, mark128, template278, [
       (EN.Certificate.SharedKeys.v19311, maskMove239), (EN.Certificate.SharedKeys.v26387,
       maskMove983)]⟩,
     ⟨(blockIndex 56), (blockIndex 129), mark56, mark129, template278, [
       (EN.Certificate.SharedKeys.v19323, maskMove238), (EN.Certificate.SharedKeys.v26412,
       maskMove984)]⟩,
     ⟨(blockIndex 56), (blockIndex 130), mark56, mark130, template278, [
       (EN.Certificate.SharedKeys.v19325, maskMove238), (EN.Certificate.SharedKeys.v26414,
       maskMove984)]⟩,
     ⟨(blockIndex 56), (blockIndex 131), mark56, mark131, template278, [
       (EN.Certificate.SharedKeys.v19323, maskMove239), (EN.Certificate.SharedKeys.v26411,
       maskMove984)]⟩,
     ⟨(blockIndex 56), (blockIndex 132), mark56, mark132, template278, [
       (EN.Certificate.SharedKeys.v19325, maskMove239), (EN.Certificate.SharedKeys.v26412,
       maskMove983)]⟩,
     ⟨(blockIndex 56), (blockIndex 133), mark56, mark133, template279, [
       (EN.Certificate.SharedKeys.v23024, maskMove248), (EN.Certificate.SharedKeys.v27200,
       maskMove995)]⟩,
     ⟨(blockIndex 56), (blockIndex 134), mark56, mark134, template279, [
       (EN.Certificate.SharedKeys.v23014, maskMove248), (EN.Certificate.SharedKeys.v27200,
       maskMove996)]⟩,
     ⟨(blockIndex 56), (blockIndex 135), mark56, mark135, template279, [
       (EN.Certificate.SharedKeys.v23033, maskMove248), (EN.Certificate.SharedKeys.v27210,
       maskMove996)]⟩,
     ⟨(blockIndex 56), (blockIndex 136), mark56, mark136, template279, [
       (EN.Certificate.SharedKeys.v23048, maskMove248), (EN.Certificate.SharedKeys.v27218,
       maskMove995)]⟩,
     ⟨(blockIndex 56), (blockIndex 137), mark56, mark137, template279, [
       (EN.Certificate.SharedKeys.v23049, maskMove248), (EN.Certificate.SharedKeys.v27221,
       maskMove995)]⟩,
     ⟨(blockIndex 56), (blockIndex 138), mark56, mark138, template279, [
       (EN.Certificate.SharedKeys.v23053, maskMove248), (EN.Certificate.SharedKeys.v27222,
       maskMove995)]⟩,
     ⟨(blockIndex 56), (blockIndex 139), mark56, mark139, template279, [
       (EN.Certificate.SharedKeys.v23052, maskMove248), (EN.Certificate.SharedKeys.v27219,
       maskMove995)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10080
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10112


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

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 140), mark56, mark140, template279, [
      (EN.Certificate.SharedKeys.v23050, maskMove248), (EN.Certificate.SharedKeys.v27219,
      maskMove996)]⟩,
     ⟨(blockIndex 56), (blockIndex 141), mark56, mark141, template279, [
       (EN.Certificate.SharedKeys.v23054, maskMove248), (EN.Certificate.SharedKeys.v27220,
       maskMove996)]⟩,
     ⟨(blockIndex 56), (blockIndex 142), mark56, mark142, template280, [
       (EN.Certificate.SharedKeys.v23131, maskMove251), (EN.Certificate.SharedKeys.v27251,
       maskMove998)]⟩,
     ⟨(blockIndex 56), (blockIndex 143), mark56, mark143, template280, [
       (EN.Certificate.SharedKeys.v23122, maskMove251), (EN.Certificate.SharedKeys.v27251,
       maskMove999)]⟩,
     ⟨(blockIndex 56), (blockIndex 144), mark56, mark144, template280, [
       (EN.Certificate.SharedKeys.v23140, maskMove251), (EN.Certificate.SharedKeys.v27261,
       maskMove999)]⟩,
     ⟨(blockIndex 56), (blockIndex 145), mark56, mark145, template280, [
       (EN.Certificate.SharedKeys.v23151, maskMove251), (EN.Certificate.SharedKeys.v27269,
       maskMove998)]⟩,
     ⟨(blockIndex 56), (blockIndex 146), mark56, mark146, template280, [
       (EN.Certificate.SharedKeys.v23131, maskMove252), (EN.Certificate.SharedKeys.v27242,
       maskMove998)]⟩,
     ⟨(blockIndex 56), (blockIndex 147), mark56, mark147, template280, [
       (EN.Certificate.SharedKeys.v23152, maskMove251), (EN.Certificate.SharedKeys.v27272,
       maskMove998)]⟩,
     ⟨(blockIndex 56), (blockIndex 148), mark56, mark148, template280, [
       (EN.Certificate.SharedKeys.v23155, maskMove251), (EN.Certificate.SharedKeys.v27273,
       maskMove998)]⟩,
     ⟨(blockIndex 56), (blockIndex 149), mark56, mark149, template280, [
       (EN.Certificate.SharedKeys.v23154, maskMove251), (EN.Certificate.SharedKeys.v27270,
       maskMove998)]⟩,
     ⟨(blockIndex 56), (blockIndex 150), mark56, mark150, template280, [
       (EN.Certificate.SharedKeys.v23152, maskMove252), (EN.Certificate.SharedKeys.v27270,
       maskMove999)]⟩,
     ⟨(blockIndex 56), (blockIndex 151), mark56, mark151, template280, [
       (EN.Certificate.SharedKeys.v23155, maskMove252), (EN.Certificate.SharedKeys.v27271,
       maskMove999)]⟩,
     ⟨(blockIndex 56), (blockIndex 152), mark56, mark152, template281, [
       (EN.Certificate.SharedKeys.v05713, maskMove17)]⟩,
     ⟨(blockIndex 56), (blockIndex 153), mark56, mark153, template282, [
       (EN.Certificate.SharedKeys.v24518, maskMove331), (EN.Certificate.SharedKeys.v27638,
       maskMove1081)]⟩,
     ⟨(blockIndex 56), (blockIndex 154), mark56, mark154, template281, [
       (EN.Certificate.SharedKeys.v05713, maskMove18)]⟩,
     ⟨(blockIndex 56), (blockIndex 155), mark56, mark155, template282, [
       (EN.Certificate.SharedKeys.v24518, maskMove332), (EN.Certificate.SharedKeys.v27655,
       maskMove1081)]⟩,
     ⟨(blockIndex 56), (blockIndex 156), mark56, mark156, template281, [
       (EN.Certificate.SharedKeys.v05753, maskMove18)]⟩,
     ⟨(blockIndex 56), (blockIndex 157), mark56, mark157, template282, [
       (EN.Certificate.SharedKeys.v24526, maskMove332), (EN.Certificate.SharedKeys.v27663,
       maskMove1081)]⟩,
     ⟨(blockIndex 56), (blockIndex 158), mark56, mark158, template281, [
       (EN.Certificate.SharedKeys.v05781, maskMove17)]⟩,
     ⟨(blockIndex 56), (blockIndex 159), mark56, mark159, template282, [
       (EN.Certificate.SharedKeys.v24525, maskMove331), (EN.Certificate.SharedKeys.v27662,
       maskMove1081)]⟩,
     ⟨(blockIndex 56), (blockIndex 160), mark56, mark160, template281, [
       (EN.Certificate.SharedKeys.v05786, maskMove17)]⟩,
     ⟨(blockIndex 56), (blockIndex 161), mark56, mark161, template282, [
       (EN.Certificate.SharedKeys.v24527, maskMove331), (EN.Certificate.SharedKeys.v27664,
       maskMove1081)]⟩,
     ⟨(blockIndex 56), (blockIndex 162), mark56, mark162, template281, [
       (EN.Certificate.SharedKeys.v05791, maskMove17)]⟩,
     ⟨(blockIndex 56), (blockIndex 163), mark56, mark163, template282, [
       (EN.Certificate.SharedKeys.v24528, maskMove331), (EN.Certificate.SharedKeys.v27665,
       maskMove1081)]⟩,
     ⟨(blockIndex 56), (blockIndex 164), mark56, mark164, template282, [
       (EN.Certificate.SharedKeys.v24529, maskMove331), (EN.Certificate.SharedKeys.v27667,
       maskMove1081)]⟩,
     ⟨(blockIndex 56), (blockIndex 165), mark56, mark165, template283, [
       (EN.Certificate.SharedKeys.v24601, maskMove335), (EN.Certificate.SharedKeys.v27694,
       maskMove1083)]⟩,
     ⟨(blockIndex 56), (blockIndex 166), mark56, mark166, template283, [
       (EN.Certificate.SharedKeys.v24601, maskMove337), (EN.Certificate.SharedKeys.v27704,
       maskMove1084)]⟩,
     ⟨(blockIndex 56), (blockIndex 167), mark56, mark167, template283, [
       (EN.Certificate.SharedKeys.v24610, maskMove337), (EN.Certificate.SharedKeys.v27711,
       maskMove1083)]⟩,
     ⟨(blockIndex 56), (blockIndex 168), mark56, mark168, template283, [
       (EN.Certificate.SharedKeys.v24608, maskMove335), (EN.Certificate.SharedKeys.v27710,
       maskMove1083)]⟩,
     ⟨(blockIndex 56), (blockIndex 169), mark56, mark169, template283, [
       (EN.Certificate.SharedKeys.v24609, maskMove335), (EN.Certificate.SharedKeys.v27695,
       maskMove1084)]⟩,
     ⟨(blockIndex 56), (blockIndex 170), mark56, mark170, template283, [
       (EN.Certificate.SharedKeys.v24611, maskMove335), (EN.Certificate.SharedKeys.v27712,
       maskMove1083)]⟩,
     ⟨(blockIndex 56), (blockIndex 171), mark56, mark171, template283, [
       (EN.Certificate.SharedKeys.v24612, maskMove335), (EN.Certificate.SharedKeys.v27713,
       maskMove1083)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10112
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10144


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 56), (blockIndex 172), mark56, mark172, template283, [
      (EN.Certificate.SharedKeys.v24613, maskMove335), (EN.Certificate.SharedKeys.v27715,
      maskMove1083)]⟩,
     ⟨(blockIndex 56), (blockIndex 173), mark56, mark173, template284, [
       (EN.Certificate.SharedKeys.v24933, maskMove350), (EN.Certificate.SharedKeys.v27968,
       maskMove1090)]⟩,
     ⟨(blockIndex 56), (blockIndex 174), mark56, mark174, template284, [
       (EN.Certificate.SharedKeys.v24942, maskMove350), (EN.Certificate.SharedKeys.v27987,
       maskMove1090)]⟩,
     ⟨(blockIndex 56), (blockIndex 175), mark56, mark175, template284, [
       (EN.Certificate.SharedKeys.v24952, maskMove350), (EN.Certificate.SharedKeys.v27996,
       maskMove1090)]⟩,
     ⟨(blockIndex 56), (blockIndex 176), mark56, mark176, template284, [
       (EN.Certificate.SharedKeys.v24950, maskMove350), (EN.Certificate.SharedKeys.v27995,
       maskMove1090)]⟩,
     ⟨(blockIndex 56), (blockIndex 177), mark56, mark177, template284, [
       (EN.Certificate.SharedKeys.v24953, maskMove350), (EN.Certificate.SharedKeys.v27998,
       maskMove1090)]⟩,
     ⟨(blockIndex 56), (blockIndex 178), mark56, mark178, template284, [
       (EN.Certificate.SharedKeys.v24955, maskMove350), (EN.Certificate.SharedKeys.v27999,
       maskMove1090)]⟩,
     ⟨(blockIndex 56), (blockIndex 179), mark56, mark179, template284, [
       (EN.Certificate.SharedKeys.v24954, maskMove350), (EN.Certificate.SharedKeys.v27997,
       maskMove1090)]⟩,
     ⟨(blockIndex 56), (blockIndex 180), mark56, mark180, template284, [
       (EN.Certificate.SharedKeys.v24957, maskMove350), (EN.Certificate.SharedKeys.v28001,
       maskMove1090)]⟩,
     ⟨(blockIndex 56), (blockIndex 181), mark56, mark181, template285, [
       (EN.Certificate.SharedKeys.v25019, maskMove352), (EN.Certificate.SharedKeys.v28035,
       maskMove1092)]⟩,
     ⟨(blockIndex 56), (blockIndex 182), mark56, mark182, template285, [
       (EN.Certificate.SharedKeys.v25026, maskMove352), (EN.Certificate.SharedKeys.v28046,
       maskMove1093)]⟩,
     ⟨(blockIndex 56), (blockIndex 183), mark56, mark183, template285, [
       (EN.Certificate.SharedKeys.v25036, maskMove352), (EN.Certificate.SharedKeys.v28054,
       maskMove1092)]⟩,
     ⟨(blockIndex 56), (blockIndex 184), mark56, mark184, template285, [
       (EN.Certificate.SharedKeys.v25034, maskMove352), (EN.Certificate.SharedKeys.v28053,
       maskMove1092)]⟩,
     ⟨(blockIndex 56), (blockIndex 185), mark56, mark185, template285, [
       (EN.Certificate.SharedKeys.v25027, maskMove353), (EN.Certificate.SharedKeys.v28036,
       maskMove1093)]⟩,
     ⟨(blockIndex 56), (blockIndex 186), mark56, mark186, template285, [
       (EN.Certificate.SharedKeys.v25037, maskMove352), (EN.Certificate.SharedKeys.v28056,
       maskMove1092)]⟩,
     ⟨(blockIndex 56), (blockIndex 187), mark56, mark187, template285, [
       (EN.Certificate.SharedKeys.v25039, maskMove352), (EN.Certificate.SharedKeys.v28057,
       maskMove1092)]⟩,
     ⟨(blockIndex 56), (blockIndex 188), mark56, mark188, template285, [
       (EN.Certificate.SharedKeys.v25038, maskMove352), (EN.Certificate.SharedKeys.v28055,
       maskMove1092)]⟩,
     ⟨(blockIndex 56), (blockIndex 189), mark56, mark189, template285, [
       (EN.Certificate.SharedKeys.v25041, maskMove352), (EN.Certificate.SharedKeys.v28059,
       maskMove1092)]⟩,
     ⟨(blockIndex 56), (blockIndex 190), mark56, mark190, template286, [
       (EN.Certificate.SharedKeys.v24942, maskMove382), (EN.Certificate.SharedKeys.v28779,
       maskMove1131)]⟩,
     ⟨(blockIndex 56), (blockIndex 191), mark56, mark191, template286, [
       (EN.Certificate.SharedKeys.v24933, maskMove382), (EN.Certificate.SharedKeys.v28789,
       maskMove1131)]⟩,
     ⟨(blockIndex 56), (blockIndex 192), mark56, mark192, template286, [
       (EN.Certificate.SharedKeys.v24951, maskMove382), (EN.Certificate.SharedKeys.v28806,
       maskMove1131)]⟩,
     ⟨(blockIndex 56), (blockIndex 193), mark56, mark193, template286, [
       (EN.Certificate.SharedKeys.v24950, maskMove382), (EN.Certificate.SharedKeys.v28813,
       maskMove1131)]⟩,
     ⟨(blockIndex 56), (blockIndex 194), mark56, mark194, template286, [
       (EN.Certificate.SharedKeys.v24953, maskMove382), (EN.Certificate.SharedKeys.v28817,
       maskMove1131)]⟩,
     ⟨(blockIndex 56), (blockIndex 195), mark56, mark195, template286, [
       (EN.Certificate.SharedKeys.v24956, maskMove382), (EN.Certificate.SharedKeys.v28818,
       maskMove1131)]⟩,
     ⟨(blockIndex 56), (blockIndex 196), mark56, mark196, template286, [
       (EN.Certificate.SharedKeys.v24954, maskMove382), (EN.Certificate.SharedKeys.v28814,
       maskMove1131)]⟩,
     ⟨(blockIndex 56), (blockIndex 197), mark56, mark197, template286, [
       (EN.Certificate.SharedKeys.v24957, maskMove382), (EN.Certificate.SharedKeys.v28816,
       maskMove1131)]⟩,
     ⟨(blockIndex 56), (blockIndex 198), mark56, mark198, template287, [
       (EN.Certificate.SharedKeys.v25026, maskMove385), (EN.Certificate.SharedKeys.v28857,
       maskMove1133)]⟩,
     ⟨(blockIndex 56), (blockIndex 199), mark56, mark199, template287, [
       (EN.Certificate.SharedKeys.v25019, maskMove385), (EN.Certificate.SharedKeys.v28867,
       maskMove1133)]⟩,
     ⟨(blockIndex 56), (blockIndex 200), mark56, mark200, template287, [
       (EN.Certificate.SharedKeys.v25035, maskMove385), (EN.Certificate.SharedKeys.v28884,
       maskMove1133)]⟩,
     ⟨(blockIndex 56), (blockIndex 201), mark56, mark201, template287, [
       (EN.Certificate.SharedKeys.v25034, maskMove385), (EN.Certificate.SharedKeys.v28891,
       maskMove1133)]⟩,
     ⟨(blockIndex 56), (blockIndex 202), mark56, mark202, template287, [
       (EN.Certificate.SharedKeys.v25027, maskMove386), (EN.Certificate.SharedKeys.v28846,
       maskMove1133)]⟩,
     ⟨(blockIndex 56), (blockIndex 203), mark56, mark203, template287, [
       (EN.Certificate.SharedKeys.v25037, maskMove385), (EN.Certificate.SharedKeys.v28895,
       maskMove1133)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10144
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10176


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 204), mark56, mark204, template287, [
      (EN.Certificate.SharedKeys.v25040, maskMove385), (EN.Certificate.SharedKeys.v28896,
      maskMove1133)]⟩,
     ⟨(blockIndex 56), (blockIndex 205), mark56, mark205, template287, [
       (EN.Certificate.SharedKeys.v25038, maskMove385), (EN.Certificate.SharedKeys.v28892,
       maskMove1133)]⟩,
     ⟨(blockIndex 56), (blockIndex 206), mark56, mark206, template287, [
       (EN.Certificate.SharedKeys.v25041, maskMove385), (EN.Certificate.SharedKeys.v28894,
       maskMove1133)]⟩,
     ⟨(blockIndex 56), (blockIndex 207), mark56, mark207, template288, [
       (EN.Certificate.SharedKeys.v27338, maskMove393), (EN.Certificate.SharedKeys.v29495,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 208), mark56, mark208, template288, [
       (EN.Certificate.SharedKeys.v27338, maskMove394), (EN.Certificate.SharedKeys.v29506,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 209), mark56, mark209, template288, [
       (EN.Certificate.SharedKeys.v27348, maskMove394), (EN.Certificate.SharedKeys.v29525,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 210), mark56, mark210, template288, [
       (EN.Certificate.SharedKeys.v27347, maskMove393), (EN.Certificate.SharedKeys.v29533,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 211), mark56, mark211, template288, [
       (EN.Certificate.SharedKeys.v27349, maskMove393), (EN.Certificate.SharedKeys.v29538,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 212), mark56, mark212, template288, [
       (EN.Certificate.SharedKeys.v27351, maskMove393), (EN.Certificate.SharedKeys.v29539,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 213), mark56, mark213, template288, [
       (EN.Certificate.SharedKeys.v27350, maskMove393), (EN.Certificate.SharedKeys.v29534,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 214), mark56, mark214, template288, [
       (EN.Certificate.SharedKeys.v27350, maskMove394), (EN.Certificate.SharedKeys.v29535,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 215), mark56, mark215, template288, [
       (EN.Certificate.SharedKeys.v27352, maskMove393), (EN.Certificate.SharedKeys.v29537,
       maskMove1145)]⟩,
     ⟨(blockIndex 56), (blockIndex 216), mark56, mark216, template289, [
       (EN.Certificate.SharedKeys.v27376, maskMove397), (EN.Certificate.SharedKeys.v29586,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 217), mark56, mark217, template289, [
       (EN.Certificate.SharedKeys.v27376, maskMove399), (EN.Certificate.SharedKeys.v29597,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 218), mark56, mark218, template289, [
       (EN.Certificate.SharedKeys.v27383, maskMove399), (EN.Certificate.SharedKeys.v29616,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 219), mark56, mark219, template289, [
       (EN.Certificate.SharedKeys.v27382, maskMove397), (EN.Certificate.SharedKeys.v29624,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 220), mark56, mark220, template289, [
       (EN.Certificate.SharedKeys.v27377, maskMove400), (EN.Certificate.SharedKeys.v29574,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 221), mark56, mark221, template289, [
       (EN.Certificate.SharedKeys.v27384, maskMove397), (EN.Certificate.SharedKeys.v29629,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 222), mark56, mark222, template289, [
       (EN.Certificate.SharedKeys.v27386, maskMove397), (EN.Certificate.SharedKeys.v29630,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 223), mark56, mark223, template289, [
       (EN.Certificate.SharedKeys.v27385, maskMove397), (EN.Certificate.SharedKeys.v29625,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 224), mark56, mark224, template289, [
       (EN.Certificate.SharedKeys.v27385, maskMove399), (EN.Certificate.SharedKeys.v29626,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 225), mark56, mark225, template289, [
       (EN.Certificate.SharedKeys.v27387, maskMove397), (EN.Certificate.SharedKeys.v29628,
       maskMove1148)]⟩,
     ⟨(blockIndex 56), (blockIndex 226), mark56, mark226, template290, [
       (EN.Certificate.SharedKeys.v27655, maskMove503), (EN.Certificate.SharedKeys.v29824,
       maskMove1247)]⟩,
     ⟨(blockIndex 56), (blockIndex 227), mark56, mark227, template290, [
       (EN.Certificate.SharedKeys.v27638, maskMove503), (EN.Certificate.SharedKeys.v29824,
       maskMove1248)]⟩,
     ⟨(blockIndex 56), (blockIndex 228), mark56, mark228, template290, [
       (EN.Certificate.SharedKeys.v27647, maskMove503), (EN.Certificate.SharedKeys.v29833,
       maskMove1248)]⟩,
     ⟨(blockIndex 56), (blockIndex 229), mark56, mark229, template290, [
       (EN.Certificate.SharedKeys.v27662, maskMove503), (EN.Certificate.SharedKeys.v29840,
       maskMove1247)]⟩,
     ⟨(blockIndex 56), (blockIndex 230), mark56, mark230, template290, [
       (EN.Certificate.SharedKeys.v27664, maskMove503), (EN.Certificate.SharedKeys.v29843,
       maskMove1247)]⟩,
     ⟨(blockIndex 56), (blockIndex 231), mark56, mark231, template290, [
       (EN.Certificate.SharedKeys.v27668, maskMove503), (EN.Certificate.SharedKeys.v29844,
       maskMove1247)]⟩,
     ⟨(blockIndex 56), (blockIndex 232), mark56, mark232, template290, [
       (EN.Certificate.SharedKeys.v27666, maskMove503), (EN.Certificate.SharedKeys.v29841,
       maskMove1248)]⟩,
     ⟨(blockIndex 56), (blockIndex 233), mark56, mark233, template290, [
       (EN.Certificate.SharedKeys.v27667, maskMove503), (EN.Certificate.SharedKeys.v29842,
       maskMove1247)]⟩,
     ⟨(blockIndex 56), (blockIndex 234), mark56, mark234, template291, [
       (EN.Certificate.SharedKeys.v27704, maskMove505), (EN.Certificate.SharedKeys.v29870,
       maskMove1250)]⟩,
     ⟨(blockIndex 56), (blockIndex 235), mark56, mark235, template291, [
       (EN.Certificate.SharedKeys.v27694, maskMove506), (EN.Certificate.SharedKeys.v29870,
       maskMove1251)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10176
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10208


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
    [⟨(blockIndex 56), (blockIndex 236), mark56, mark236, template291, [
      (EN.Certificate.SharedKeys.v27703, maskMove506), (EN.Certificate.SharedKeys.v29879,
      maskMove1251)]⟩,
     ⟨(blockIndex 56), (blockIndex 237), mark56, mark237, template291, [
       (EN.Certificate.SharedKeys.v27710, maskMove506), (EN.Certificate.SharedKeys.v29886,
       maskMove1250)]⟩,
     ⟨(blockIndex 56), (blockIndex 238), mark56, mark238, template291, [
       (EN.Certificate.SharedKeys.v27695, maskMove505), (EN.Certificate.SharedKeys.v29861,
       maskMove1250)]⟩,
     ⟨(blockIndex 56), (blockIndex 239), mark56, mark239, template291, [
       (EN.Certificate.SharedKeys.v27712, maskMove506), (EN.Certificate.SharedKeys.v29889,
       maskMove1250)]⟩,
     ⟨(blockIndex 56), (blockIndex 240), mark56, mark240, template291, [
       (EN.Certificate.SharedKeys.v27716, maskMove506), (EN.Certificate.SharedKeys.v29890,
       maskMove1250)]⟩,
     ⟨(blockIndex 56), (blockIndex 241), mark56, mark241, template291, [
       (EN.Certificate.SharedKeys.v27714, maskMove506), (EN.Certificate.SharedKeys.v29887,
       maskMove1251)]⟩,
     ⟨(blockIndex 56), (blockIndex 242), mark56, mark242, template291, [
       (EN.Certificate.SharedKeys.v27715, maskMove506), (EN.Certificate.SharedKeys.v29888,
       maskMove1250)]⟩,
     ⟨(blockIndex 56), (blockIndex 243), mark56, mark243, template292, [
       (EN.Certificate.SharedKeys.v28789, maskMove514), (EN.Certificate.SharedKeys.v30071,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 244), mark56, mark244, template292, [
       (EN.Certificate.SharedKeys.v28779, maskMove514), (EN.Certificate.SharedKeys.v30082,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 245), mark56, mark245, template292, [
       (EN.Certificate.SharedKeys.v28798, maskMove514), (EN.Certificate.SharedKeys.v30101,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 246), mark56, mark246, template292, [
       (EN.Certificate.SharedKeys.v28813, maskMove514), (EN.Certificate.SharedKeys.v30109,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 247), mark56, mark247, template292, [
       (EN.Certificate.SharedKeys.v28817, maskMove514), (EN.Certificate.SharedKeys.v30114,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 248), mark56, mark248, template292, [
       (EN.Certificate.SharedKeys.v28819, maskMove514), (EN.Certificate.SharedKeys.v30115,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 249), mark56, mark249, template292, [
       (EN.Certificate.SharedKeys.v28814, maskMove514), (EN.Certificate.SharedKeys.v30110,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 250), mark56, mark250, template292, [
       (EN.Certificate.SharedKeys.v28815, maskMove514), (EN.Certificate.SharedKeys.v30112,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 251), mark56, mark251, template292, [
       (EN.Certificate.SharedKeys.v28816, maskMove514), (EN.Certificate.SharedKeys.v30113,
       maskMove1257)]⟩,
     ⟨(blockIndex 56), (blockIndex 252), mark56, mark252, template293, [
       (EN.Certificate.SharedKeys.v28867, maskMove516), (EN.Certificate.SharedKeys.v30162,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 253), mark56, mark253, template293, [
       (EN.Certificate.SharedKeys.v28857, maskMove516), (EN.Certificate.SharedKeys.v30173,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 254), mark56, mark254, template293, [
       (EN.Certificate.SharedKeys.v28876, maskMove516), (EN.Certificate.SharedKeys.v30192,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 255), mark56, mark255, template293, [
       (EN.Certificate.SharedKeys.v28891, maskMove516), (EN.Certificate.SharedKeys.v30200,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 256), mark56, mark256, template293, [
       (EN.Certificate.SharedKeys.v28846, maskMove516), (EN.Certificate.SharedKeys.v30150,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 257), mark56, mark257, template293, [
       (EN.Certificate.SharedKeys.v28895, maskMove516), (EN.Certificate.SharedKeys.v30205,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 258), mark56, mark258, template293, [
       (EN.Certificate.SharedKeys.v28897, maskMove516), (EN.Certificate.SharedKeys.v30206,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 259), mark56, mark259, template293, [
       (EN.Certificate.SharedKeys.v28892, maskMove516), (EN.Certificate.SharedKeys.v30201,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 260), mark56, mark260, template293, [
       (EN.Certificate.SharedKeys.v28893, maskMove516), (EN.Certificate.SharedKeys.v30203,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 261), mark56, mark261, template293, [
       (EN.Certificate.SharedKeys.v28894, maskMove516), (EN.Certificate.SharedKeys.v30204,
       maskMove1259)]⟩,
     ⟨(blockIndex 56), (blockIndex 262), mark56, mark262, template294, [
       (EN.Certificate.SharedKeys.v27987, maskMove552), (EN.Certificate.SharedKeys.v30082,
       maskMove1321)]⟩,
     ⟨(blockIndex 56), (blockIndex 263), mark56, mark263, template294, [
       (EN.Certificate.SharedKeys.v27968, maskMove552), (EN.Certificate.SharedKeys.v30071,
       maskMove1321)]⟩,
     ⟨(blockIndex 56), (blockIndex 264), mark56, mark264, template294, [
       (EN.Certificate.SharedKeys.v27978, maskMove552), (EN.Certificate.SharedKeys.v30092,
       maskMove1321)]⟩,
     ⟨(blockIndex 56), (blockIndex 265), mark56, mark265, template294, [
       (EN.Certificate.SharedKeys.v27995, maskMove552), (EN.Certificate.SharedKeys.v30109,
       maskMove1321)]⟩,
     ⟨(blockIndex 56), (blockIndex 266), mark56, mark266, template294, [
       (EN.Certificate.SharedKeys.v27998, maskMove552), (EN.Certificate.SharedKeys.v30114,
       maskMove1321)]⟩,
     ⟨(blockIndex 56), (blockIndex 267), mark56, mark267, template294, [
       (EN.Certificate.SharedKeys.v28002, maskMove552), (EN.Certificate.SharedKeys.v30116,
       maskMove1321)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10208
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1024


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 117), mark6, mark117, template47, [
      (EN.Certificate.SharedKeys.v08356, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), mark6, mark119, template47, [
       (EN.Certificate.SharedKeys.v08403, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), mark6, mark120, template47, [
       (EN.Certificate.SharedKeys.v08410, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), mark6, mark122, template47, [
       (EN.Certificate.SharedKeys.v08417, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), mark6, mark124, template48, [
       (EN.Certificate.SharedKeys.v08483, maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), mark6, mark125, template48, [
       (EN.Certificate.SharedKeys.v08493, maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), mark6, mark127, template48, [
       (EN.Certificate.SharedKeys.v08499, maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), mark6, mark128, template48, [
       (EN.Certificate.SharedKeys.v08488, maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 129), mark6, mark129, template48, [
       (EN.Certificate.SharedKeys.v08506, maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), mark6, mark131, template48, [
       (EN.Certificate.SharedKeys.v08513, maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 133), mark6, mark133, template49, [
       (EN.Certificate.SharedKeys.v09183, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 134), mark6, mark134, template49, [
       (EN.Certificate.SharedKeys.v09190, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 136), mark6, mark136, template49, [
       (EN.Certificate.SharedKeys.v09196, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 137), mark6, mark137, template49, [
       (EN.Certificate.SharedKeys.v09209, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 139), mark6, mark139, template49, [
       (EN.Certificate.SharedKeys.v09202, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 140), mark6, mark140, template49, [
       (EN.Certificate.SharedKeys.v09216, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 142), mark6, mark142, template50, [
       (EN.Certificate.SharedKeys.v09363, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 143), mark6, mark143, template50, [
       (EN.Certificate.SharedKeys.v09375, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 145), mark6, mark145, template50, [
       (EN.Certificate.SharedKeys.v09381, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 146), mark6, mark146, template50, [
       (EN.Certificate.SharedKeys.v09368, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 147), mark6, mark147, template50, [
       (EN.Certificate.SharedKeys.v09394, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 149), mark6, mark149, template50, [
       (EN.Certificate.SharedKeys.v09387, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 150), mark6, mark150, template50, [
       (EN.Certificate.SharedKeys.v09401, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 152), mark6, mark152, template51, [
       (EN.Certificate.SharedKeys.v01458, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 153), mark6, mark153, template52, [
       (EN.Certificate.SharedKeys.v07102, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 154), mark6, mark154, template51, [
       (EN.Certificate.SharedKeys.v01478, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 155), mark6, mark155, template52, [
       (EN.Certificate.SharedKeys.v07115, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 158), mark6, mark158, template51, [
       (EN.Certificate.SharedKeys.v01495, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 159), mark6, mark159, template52, [
       (EN.Certificate.SharedKeys.v07108, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 160), mark6, mark160, template51, [
       (EN.Certificate.SharedKeys.v01515, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 161), mark6, mark161, template52, [
       (EN.Certificate.SharedKeys.v07122, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 164), mark6, mark164, template52, [
       (EN.Certificate.SharedKeys.v07128, maskMove44)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1024
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10240


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 268), mark56, mark268, template294, [
      (EN.Certificate.SharedKeys.v27997, maskMove552), (EN.Certificate.SharedKeys.v30110,
      maskMove1321)]⟩,
     ⟨(blockIndex 56), (blockIndex 269), mark56, mark269, template294, [
       (EN.Certificate.SharedKeys.v28000, maskMove552), (EN.Certificate.SharedKeys.v30111,
       maskMove1321)]⟩,
     ⟨(blockIndex 56), (blockIndex 270), mark56, mark270, template294, [
       (EN.Certificate.SharedKeys.v28001, maskMove552), (EN.Certificate.SharedKeys.v30113,
       maskMove1321)]⟩,
     ⟨(blockIndex 56), (blockIndex 271), mark56, mark271, template295, [
       (EN.Certificate.SharedKeys.v28046, maskMove554), (EN.Certificate.SharedKeys.v30173,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 272), mark56, mark272, template295, [
       (EN.Certificate.SharedKeys.v28035, maskMove555), (EN.Certificate.SharedKeys.v30162,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 273), mark56, mark273, template295, [
       (EN.Certificate.SharedKeys.v28045, maskMove555), (EN.Certificate.SharedKeys.v30183,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 274), mark56, mark274, template295, [
       (EN.Certificate.SharedKeys.v28053, maskMove555), (EN.Certificate.SharedKeys.v30200,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 275), mark56, mark275, template295, [
       (EN.Certificate.SharedKeys.v28036, maskMove554), (EN.Certificate.SharedKeys.v30150,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 276), mark56, mark276, template295, [
       (EN.Certificate.SharedKeys.v28056, maskMove555), (EN.Certificate.SharedKeys.v30205,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 277), mark56, mark277, template295, [
       (EN.Certificate.SharedKeys.v28060, maskMove555), (EN.Certificate.SharedKeys.v30207,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 278), mark56, mark278, template295, [
       (EN.Certificate.SharedKeys.v28055, maskMove555), (EN.Certificate.SharedKeys.v30201,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 279), mark56, mark279, template295, [
       (EN.Certificate.SharedKeys.v28058, maskMove555), (EN.Certificate.SharedKeys.v30202,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 280), mark56, mark280, template295, [
       (EN.Certificate.SharedKeys.v28059, maskMove555), (EN.Certificate.SharedKeys.v30204,
       maskMove1323)]⟩,
     ⟨(blockIndex 56), (blockIndex 281), mark56, mark281, template296, [
       (EN.Certificate.SharedKeys.v29506, maskMove562), (EN.Certificate.SharedKeys.v30240,
       maskMove1331)]⟩,
     ⟨(blockIndex 56), (blockIndex 282), mark56, mark282, template296, [
       (EN.Certificate.SharedKeys.v29495, maskMove562), (EN.Certificate.SharedKeys.v30240,
       maskMove1332)]⟩,
     ⟨(blockIndex 56), (blockIndex 283), mark56, mark283, template296, [
       (EN.Certificate.SharedKeys.v29516, maskMove562), (EN.Certificate.SharedKeys.v30251,
       maskMove1332)]⟩,
     ⟨(blockIndex 56), (blockIndex 284), mark56, mark284, template296, [
       (EN.Certificate.SharedKeys.v29533, maskMove562), (EN.Certificate.SharedKeys.v30258,
       maskMove1331)]⟩,
     ⟨(blockIndex 56), (blockIndex 285), mark56, mark285, template296, [
       (EN.Certificate.SharedKeys.v29538, maskMove562), (EN.Certificate.SharedKeys.v30260,
       maskMove1331)]⟩,
     ⟨(blockIndex 56), (blockIndex 286), mark56, mark286, template296, [
       (EN.Certificate.SharedKeys.v29540, maskMove562), (EN.Certificate.SharedKeys.v30261,
       maskMove1331)]⟩,
     ⟨(blockIndex 56), (blockIndex 287), mark56, mark287, template296, [
       (EN.Certificate.SharedKeys.v29535, maskMove562), (EN.Certificate.SharedKeys.v30245,
       maskMove1333)]⟩,
     ⟨(blockIndex 56), (blockIndex 288), mark56, mark288, template296, [
       (EN.Certificate.SharedKeys.v29534, maskMove562), (EN.Certificate.SharedKeys.v30245,
       maskMove1334)]⟩,
     ⟨(blockIndex 56), (blockIndex 289), mark56, mark289, template296, [
       (EN.Certificate.SharedKeys.v29536, maskMove562), (EN.Certificate.SharedKeys.v30254,
       maskMove1334)]⟩,
     ⟨(blockIndex 56), (blockIndex 290), mark56, mark290, template296, [
       (EN.Certificate.SharedKeys.v29537, maskMove562), (EN.Certificate.SharedKeys.v30259,
       maskMove1331)]⟩,
     ⟨(blockIndex 56), (blockIndex 291), mark56, mark291, template297, [
       (EN.Certificate.SharedKeys.v29597, maskMove565), (EN.Certificate.SharedKeys.v30276,
       maskMove1336)]⟩,
     ⟨(blockIndex 56), (blockIndex 292), mark56, mark292, template297, [
       (EN.Certificate.SharedKeys.v29586, maskMove565), (EN.Certificate.SharedKeys.v30276,
       maskMove1337)]⟩,
     ⟨(blockIndex 56), (blockIndex 293), mark56, mark293, template297, [
       (EN.Certificate.SharedKeys.v29607, maskMove565), (EN.Certificate.SharedKeys.v30287,
       maskMove1337)]⟩,
     ⟨(blockIndex 56), (blockIndex 294), mark56, mark294, template297, [
       (EN.Certificate.SharedKeys.v29624, maskMove565), (EN.Certificate.SharedKeys.v30294,
       maskMove1336)]⟩,
     ⟨(blockIndex 56), (blockIndex 295), mark56, mark295, template297, [
       (EN.Certificate.SharedKeys.v29574, maskMove565), (EN.Certificate.SharedKeys.v30269,
       maskMove1336)]⟩,
     ⟨(blockIndex 56), (blockIndex 296), mark56, mark296, template297, [
       (EN.Certificate.SharedKeys.v29629, maskMove565), (EN.Certificate.SharedKeys.v30296,
       maskMove1336)]⟩,
     ⟨(blockIndex 56), (blockIndex 297), mark56, mark297, template297, [
       (EN.Certificate.SharedKeys.v29631, maskMove565), (EN.Certificate.SharedKeys.v30297,
       maskMove1336)]⟩,
     ⟨(blockIndex 56), (blockIndex 298), mark56, mark298, template297, [
       (EN.Certificate.SharedKeys.v29626, maskMove565), (EN.Certificate.SharedKeys.v30281,
       maskMove1338)]⟩,
     ⟨(blockIndex 56), (blockIndex 299), mark56, mark299, template297, [
       (EN.Certificate.SharedKeys.v29625, maskMove565), (EN.Certificate.SharedKeys.v30281,
       maskMove1339)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10240
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10272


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

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 300), mark56, mark300, template297, [
      (EN.Certificate.SharedKeys.v29627, maskMove565), (EN.Certificate.SharedKeys.v30290,
      maskMove1339)]⟩,
     ⟨(blockIndex 56), (blockIndex 301), mark56, mark301, template297, [
       (EN.Certificate.SharedKeys.v29628, maskMove565), (EN.Certificate.SharedKeys.v30295,
       maskMove1336)]⟩,
     ⟨(blockIndex 57), (blockIndex 57), mark57, mark57, template271, [
       (EN.Certificate.SharedKeys.v17219, maskMove142), (EN.Certificate.SharedKeys.v22453,
       maskMove886)]⟩,
     ⟨(blockIndex 57), (blockIndex 58), mark57, mark58, template271, [
       (EN.Certificate.SharedKeys.v17221, maskMove142), (EN.Certificate.SharedKeys.v22456,
       maskMove886)]⟩,
     ⟨(blockIndex 57), (blockIndex 59), mark57, mark59, template271, [
       (EN.Certificate.SharedKeys.v17224, maskMove142), (EN.Certificate.SharedKeys.v22457,
       maskMove886)]⟩,
     ⟨(blockIndex 57), (blockIndex 60), mark57, mark60, template271, [
       (EN.Certificate.SharedKeys.v17223, maskMove142), (EN.Certificate.SharedKeys.v22459,
       maskMove886)]⟩,
     ⟨(blockIndex 57), (blockIndex 61), mark57, mark61, template272, [
       (EN.Certificate.SharedKeys.v18680, maskMove146), (EN.Certificate.SharedKeys.v23012,
       maskMove889)]⟩,
     ⟨(blockIndex 57), (blockIndex 62), mark57, mark62, template272, [
       (EN.Certificate.SharedKeys.v18681, maskMove147), (EN.Certificate.SharedKeys.v23022,
       maskMove889)]⟩,
     ⟨(blockIndex 57), (blockIndex 63), mark57, mark63, template272, [
       (EN.Certificate.SharedKeys.v18689, maskMove146), (EN.Certificate.SharedKeys.v23032,
       maskMove889)]⟩,
     ⟨(blockIndex 57), (blockIndex 64), mark57, mark64, template272, [
       (EN.Certificate.SharedKeys.v18690, maskMove146), (EN.Certificate.SharedKeys.v23033,
       maskMove889)]⟩,
     ⟨(blockIndex 57), (blockIndex 65), mark57, mark65, template272, [
       (EN.Certificate.SharedKeys.v18691, maskMove146), (EN.Certificate.SharedKeys.v23034,
       maskMove889)]⟩,
     ⟨(blockIndex 57), (blockIndex 66), mark57, mark66, template272, [
       (EN.Certificate.SharedKeys.v18693, maskMove146), (EN.Certificate.SharedKeys.v23036,
       maskMove889)]⟩,
     ⟨(blockIndex 57), (blockIndex 67), mark57, mark67, template272, [
       (EN.Certificate.SharedKeys.v18692, maskMove146), (EN.Certificate.SharedKeys.v23035,
       maskMove889)]⟩,
     ⟨(blockIndex 57), (blockIndex 68), mark57, mark68, template272, [
       (EN.Certificate.SharedKeys.v18694, maskMove146), (EN.Certificate.SharedKeys.v23037,
       maskMove889)]⟩,
     ⟨(blockIndex 57), (blockIndex 69), mark57, mark69, template273, [
       (EN.Certificate.SharedKeys.v18794, maskMove149), (EN.Certificate.SharedKeys.v23120,
       maskMove892)]⟩,
     ⟨(blockIndex 57), (blockIndex 70), mark57, mark70, template273, [
       (EN.Certificate.SharedKeys.v18795, maskMove150), (EN.Certificate.SharedKeys.v23129,
       maskMove892)]⟩,
     ⟨(blockIndex 57), (blockIndex 71), mark57, mark71, template273, [
       (EN.Certificate.SharedKeys.v18809, maskMove149), (EN.Certificate.SharedKeys.v23139,
       maskMove892)]⟩,
     ⟨(blockIndex 57), (blockIndex 72), mark57, mark72, template273, [
       (EN.Certificate.SharedKeys.v18810, maskMove149), (EN.Certificate.SharedKeys.v23140,
       maskMove892)]⟩,
     ⟨(blockIndex 57), (blockIndex 73), mark57, mark73, template273, [
       (EN.Certificate.SharedKeys.v18803, maskMove149), (EN.Certificate.SharedKeys.v23129,
       maskMove893)]⟩,
     ⟨(blockIndex 57), (blockIndex 74), mark57, mark74, template273, [
       (EN.Certificate.SharedKeys.v18811, maskMove149), (EN.Certificate.SharedKeys.v23141,
       maskMove892)]⟩,
     ⟨(blockIndex 57), (blockIndex 75), mark57, mark75, template273, [
       (EN.Certificate.SharedKeys.v18813, maskMove149), (EN.Certificate.SharedKeys.v23142,
       maskMove892)]⟩,
     ⟨(blockIndex 57), (blockIndex 76), mark57, mark76, template273, [
       (EN.Certificate.SharedKeys.v18812, maskMove149), (EN.Certificate.SharedKeys.v23141,
       maskMove893)]⟩,
     ⟨(blockIndex 57), (blockIndex 77), mark57, mark77, template273, [
       (EN.Certificate.SharedKeys.v18814, maskMove149), (EN.Certificate.SharedKeys.v23143,
       maskMove892)]⟩,
     ⟨(blockIndex 57), (blockIndex 95), mark57, mark95, template274, [
       (EN.Certificate.SharedKeys.v18359, maskMove178), (EN.Certificate.SharedKeys.v25728,
       maskMove925)]⟩,
     ⟨(blockIndex 57), (blockIndex 96), mark57, mark96, template274, [
       (EN.Certificate.SharedKeys.v18363, maskMove179), (EN.Certificate.SharedKeys.v25732,
       maskMove925)]⟩,
     ⟨(blockIndex 57), (blockIndex 97), mark57, mark97, template274, [
       (EN.Certificate.SharedKeys.v18361, maskMove179), (EN.Certificate.SharedKeys.v25731,
       maskMove926)]⟩,
     ⟨(blockIndex 57), (blockIndex 98), mark57, mark98, template274, [
       (EN.Certificate.SharedKeys.v18362, maskMove179), (EN.Certificate.SharedKeys.v25732,
       maskMove926)]⟩,
     ⟨(blockIndex 57), (blockIndex 99), mark57, mark99, template275, [
       (EN.Certificate.SharedKeys.v22283, maskMove181), (EN.Certificate.SharedKeys.v26317,
       maskMove932)]⟩,
     ⟨(blockIndex 57), (blockIndex 100), mark57, mark100, template275, [
       (EN.Certificate.SharedKeys.v22274, maskMove181), (EN.Certificate.SharedKeys.v26328,
       maskMove932)]⟩,
     ⟨(blockIndex 57), (blockIndex 101), mark57, mark101, template275, [
       (EN.Certificate.SharedKeys.v22291, maskMove181), (EN.Certificate.SharedKeys.v26329,
       maskMove932)]⟩,
     ⟨(blockIndex 57), (blockIndex 102), mark57, mark102, template275, [
       (EN.Certificate.SharedKeys.v22299, maskMove181), (EN.Certificate.SharedKeys.v26330,
       maskMove932)]⟩,
     ⟨(blockIndex 57), (blockIndex 103), mark57, mark103, template275, [
       (EN.Certificate.SharedKeys.v22300, maskMove181), (EN.Certificate.SharedKeys.v26332,
       maskMove932)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10272
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10304


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 104), mark57, mark104, template275, [
      (EN.Certificate.SharedKeys.v22302, maskMove181), (EN.Certificate.SharedKeys.v26333,
      maskMove932)]⟩,
     ⟨(blockIndex 57), (blockIndex 105), mark57, mark105, template275, [
       (EN.Certificate.SharedKeys.v22303, maskMove181), (EN.Certificate.SharedKeys.v26331,
       maskMove932)]⟩,
     ⟨(blockIndex 57), (blockIndex 106), mark57, mark106, template275, [
       (EN.Certificate.SharedKeys.v22304, maskMove181), (EN.Certificate.SharedKeys.v26335,
       maskMove932)]⟩,
     ⟨(blockIndex 57), (blockIndex 107), mark57, mark107, template276, [
       (EN.Certificate.SharedKeys.v22446, maskMove184), (EN.Certificate.SharedKeys.v26384,
       maskMove934)]⟩,
     ⟨(blockIndex 57), (blockIndex 108), mark57, mark108, template276, [
       (EN.Certificate.SharedKeys.v22438, maskMove184), (EN.Certificate.SharedKeys.v26395,
       maskMove934)]⟩,
     ⟨(blockIndex 57), (blockIndex 109), mark57, mark109, template276, [
       (EN.Certificate.SharedKeys.v22454, maskMove184), (EN.Certificate.SharedKeys.v26396,
       maskMove934)]⟩,
     ⟨(blockIndex 57), (blockIndex 110), mark57, mark110, template276, [
       (EN.Certificate.SharedKeys.v22462, maskMove184), (EN.Certificate.SharedKeys.v26397,
       maskMove934)]⟩,
     ⟨(blockIndex 57), (blockIndex 111), mark57, mark111, template276, [
       (EN.Certificate.SharedKeys.v22454, maskMove185), (EN.Certificate.SharedKeys.v26385,
       maskMove935)]⟩,
     ⟨(blockIndex 57), (blockIndex 112), mark57, mark112, template276, [
       (EN.Certificate.SharedKeys.v22463, maskMove184), (EN.Certificate.SharedKeys.v26399,
       maskMove934)]⟩,
     ⟨(blockIndex 57), (blockIndex 113), mark57, mark113, template276, [
       (EN.Certificate.SharedKeys.v22465, maskMove184), (EN.Certificate.SharedKeys.v26400,
       maskMove934)]⟩,
     ⟨(blockIndex 57), (blockIndex 114), mark57, mark114, template276, [
       (EN.Certificate.SharedKeys.v22465, maskMove185), (EN.Certificate.SharedKeys.v26398,
       maskMove934)]⟩,
     ⟨(blockIndex 57), (blockIndex 115), mark57, mark115, template276, [
       (EN.Certificate.SharedKeys.v22466, maskMove184), (EN.Certificate.SharedKeys.v26402,
       maskMove934)]⟩,
     ⟨(blockIndex 57), (blockIndex 116), mark57, mark116, template277, [
       (EN.Certificate.SharedKeys.v19163, maskMove235), (EN.Certificate.SharedKeys.v26338,
       maskMove980)]⟩,
     ⟨(blockIndex 57), (blockIndex 117), mark57, mark117, template277, [
       (EN.Certificate.SharedKeys.v19146, maskMove235), (EN.Certificate.SharedKeys.v26319,
       maskMove980)]⟩,
     ⟨(blockIndex 57), (blockIndex 118), mark57, mark118, template277, [
       (EN.Certificate.SharedKeys.v19155, maskMove235), (EN.Certificate.SharedKeys.v26329,
       maskMove980)]⟩,
     ⟨(blockIndex 57), (blockIndex 119), mark57, mark119, template277, [
       (EN.Certificate.SharedKeys.v19171, maskMove235), (EN.Certificate.SharedKeys.v26347,
       maskMove980)]⟩,
     ⟨(blockIndex 57), (blockIndex 120), mark57, mark120, template277, [
       (EN.Certificate.SharedKeys.v19172, maskMove235), (EN.Certificate.SharedKeys.v26349,
       maskMove980)]⟩,
     ⟨(blockIndex 57), (blockIndex 121), mark57, mark121, template277, [
       (EN.Certificate.SharedKeys.v19175, maskMove235), (EN.Certificate.SharedKeys.v26353,
       maskMove980)]⟩,
     ⟨(blockIndex 57), (blockIndex 122), mark57, mark122, template277, [
       (EN.Certificate.SharedKeys.v19173, maskMove235), (EN.Certificate.SharedKeys.v26348,
       maskMove980)]⟩,
     ⟨(blockIndex 57), (blockIndex 123), mark57, mark123, template277, [
       (EN.Certificate.SharedKeys.v19176, maskMove235), (EN.Certificate.SharedKeys.v26351,
       maskMove980)]⟩,
     ⟨(blockIndex 57), (blockIndex 124), mark57, mark124, template278, [
       (EN.Certificate.SharedKeys.v19310, maskMove238), (EN.Certificate.SharedKeys.v26396,
       maskMove983)]⟩,
     ⟨(blockIndex 57), (blockIndex 125), mark57, mark125, template278, [
       (EN.Certificate.SharedKeys.v19296, maskMove238), (EN.Certificate.SharedKeys.v26386,
       maskMove984)]⟩,
     ⟨(blockIndex 57), (blockIndex 126), mark57, mark126, template278, [
       (EN.Certificate.SharedKeys.v19303, maskMove238), (EN.Certificate.SharedKeys.v26396,
       maskMove984)]⟩,
     ⟨(blockIndex 57), (blockIndex 127), mark57, mark127, template278, [
       (EN.Certificate.SharedKeys.v19318, maskMove238), (EN.Certificate.SharedKeys.v26405,
       maskMove984)]⟩,
     ⟨(blockIndex 57), (blockIndex 128), mark57, mark128, template278, [
       (EN.Certificate.SharedKeys.v19310, maskMove239), (EN.Certificate.SharedKeys.v26386,
       maskMove983)]⟩,
     ⟨(blockIndex 57), (blockIndex 129), mark57, mark129, template278, [
       (EN.Certificate.SharedKeys.v19319, maskMove238), (EN.Certificate.SharedKeys.v26407,
       maskMove984)]⟩,
     ⟨(blockIndex 57), (blockIndex 130), mark57, mark130, template278, [
       (EN.Certificate.SharedKeys.v19321, maskMove238), (EN.Certificate.SharedKeys.v26409,
       maskMove984)]⟩,
     ⟨(blockIndex 57), (blockIndex 131), mark57, mark131, template278, [
       (EN.Certificate.SharedKeys.v19319, maskMove239), (EN.Certificate.SharedKeys.v26406,
       maskMove984)]⟩,
     ⟨(blockIndex 57), (blockIndex 132), mark57, mark132, template278, [
       (EN.Certificate.SharedKeys.v19321, maskMove239), (EN.Certificate.SharedKeys.v26407,
       maskMove983)]⟩,
     ⟨(blockIndex 57), (blockIndex 133), mark57, mark133, template279, [
       (EN.Certificate.SharedKeys.v23023, maskMove248), (EN.Certificate.SharedKeys.v27198,
       maskMove995)]⟩,
     ⟨(blockIndex 57), (blockIndex 134), mark57, mark134, template279, [
       (EN.Certificate.SharedKeys.v23013, maskMove248), (EN.Certificate.SharedKeys.v27199,
       maskMove996)]⟩,
     ⟨(blockIndex 57), (blockIndex 135), mark57, mark135, template279, [
       (EN.Certificate.SharedKeys.v23032, maskMove248), (EN.Certificate.SharedKeys.v27209,
       maskMove995)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10304
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10336


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 136), mark57, mark136, template279, [
      (EN.Certificate.SharedKeys.v23041, maskMove248), (EN.Certificate.SharedKeys.v27210,
      maskMove995)]⟩,
     ⟨(blockIndex 57), (blockIndex 137), mark57, mark137, template279, [
       (EN.Certificate.SharedKeys.v23042, maskMove248), (EN.Certificate.SharedKeys.v27215,
       maskMove995)]⟩,
     ⟨(blockIndex 57), (blockIndex 138), mark57, mark138, template279, [
       (EN.Certificate.SharedKeys.v23046, maskMove248), (EN.Certificate.SharedKeys.v27216,
       maskMove995)]⟩,
     ⟨(blockIndex 57), (blockIndex 139), mark57, mark139, template279, [
       (EN.Certificate.SharedKeys.v23045, maskMove248), (EN.Certificate.SharedKeys.v27211,
       maskMove995)]⟩,
     ⟨(blockIndex 57), (blockIndex 140), mark57, mark140, template279, [
       (EN.Certificate.SharedKeys.v23043, maskMove248), (EN.Certificate.SharedKeys.v27212,
       maskMove995)]⟩,
     ⟨(blockIndex 57), (blockIndex 141), mark57, mark141, template279, [
       (EN.Certificate.SharedKeys.v23047, maskMove248), (EN.Certificate.SharedKeys.v27214,
       maskMove995)]⟩,
     ⟨(blockIndex 57), (blockIndex 142), mark57, mark142, template280, [
       (EN.Certificate.SharedKeys.v23130, maskMove251), (EN.Certificate.SharedKeys.v27249,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 143), mark57, mark143, template280, [
       (EN.Certificate.SharedKeys.v23121, maskMove251), (EN.Certificate.SharedKeys.v27250,
       maskMove999)]⟩,
     ⟨(blockIndex 57), (blockIndex 144), mark57, mark144, template280, [
       (EN.Certificate.SharedKeys.v23139, maskMove251), (EN.Certificate.SharedKeys.v27260,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 145), mark57, mark145, template280, [
       (EN.Certificate.SharedKeys.v23146, maskMove251), (EN.Certificate.SharedKeys.v27261,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 146), mark57, mark146, template280, [
       (EN.Certificate.SharedKeys.v23130, maskMove252), (EN.Certificate.SharedKeys.v27241,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 147), mark57, mark147, template280, [
       (EN.Certificate.SharedKeys.v23147, maskMove251), (EN.Certificate.SharedKeys.v27266,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 148), mark57, mark148, template280, [
       (EN.Certificate.SharedKeys.v23150, maskMove251), (EN.Certificate.SharedKeys.v27267,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 149), mark57, mark149, template280, [
       (EN.Certificate.SharedKeys.v23149, maskMove251), (EN.Certificate.SharedKeys.v27262,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 150), mark57, mark150, template280, [
       (EN.Certificate.SharedKeys.v23147, maskMove252), (EN.Certificate.SharedKeys.v27263,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 151), mark57, mark151, template280, [
       (EN.Certificate.SharedKeys.v23150, maskMove252), (EN.Certificate.SharedKeys.v27265,
       maskMove998)]⟩,
     ⟨(blockIndex 57), (blockIndex 152), mark57, mark152, template281, [
       (EN.Certificate.SharedKeys.v05699, maskMove17)]⟩,
     ⟨(blockIndex 57), (blockIndex 153), mark57, mark153, template282, [
       (EN.Certificate.SharedKeys.v24519, maskMove331), (EN.Certificate.SharedKeys.v27636,
       maskMove1081)]⟩,
     ⟨(blockIndex 57), (blockIndex 154), mark57, mark154, template281, [
       (EN.Certificate.SharedKeys.v05706, maskMove18)]⟩,
     ⟨(blockIndex 57), (blockIndex 155), mark57, mark155, template282, [
       (EN.Certificate.SharedKeys.v24520, maskMove332), (EN.Certificate.SharedKeys.v27646,
       maskMove1081)]⟩,
     ⟨(blockIndex 57), (blockIndex 156), mark57, mark156, template281, [
       (EN.Certificate.SharedKeys.v05748, maskMove17)]⟩,
     ⟨(blockIndex 57), (blockIndex 157), mark57, mark157, template282, [
       (EN.Certificate.SharedKeys.v24531, maskMove331), (EN.Certificate.SharedKeys.v27648,
       maskMove1081)]⟩,
     ⟨(blockIndex 57), (blockIndex 158), mark57, mark158, template281, [
       (EN.Certificate.SharedKeys.v05753, maskMove17)]⟩,
     ⟨(blockIndex 57), (blockIndex 159), mark57, mark159, template282, [
       (EN.Certificate.SharedKeys.v24526, maskMove331), (EN.Certificate.SharedKeys.v27647,
       maskMove1081)]⟩,
     ⟨(blockIndex 57), (blockIndex 160), mark57, mark160, template281, [
       (EN.Certificate.SharedKeys.v05760, maskMove17)]⟩,
     ⟨(blockIndex 57), (blockIndex 161), mark57, mark161, template282, [
       (EN.Certificate.SharedKeys.v24532, maskMove331), (EN.Certificate.SharedKeys.v27649,
       maskMove1081)]⟩,
     ⟨(blockIndex 57), (blockIndex 162), mark57, mark162, template281, [
       (EN.Certificate.SharedKeys.v05767, maskMove17)]⟩,
     ⟨(blockIndex 57), (blockIndex 163), mark57, mark163, template282, [
       (EN.Certificate.SharedKeys.v24533, maskMove331), (EN.Certificate.SharedKeys.v27650,
       maskMove1081)]⟩,
     ⟨(blockIndex 57), (blockIndex 164), mark57, mark164, template282, [
       (EN.Certificate.SharedKeys.v24535, maskMove331), (EN.Certificate.SharedKeys.v27652,
       maskMove1081)]⟩,
     ⟨(blockIndex 57), (blockIndex 165), mark57, mark165, template283, [
       (EN.Certificate.SharedKeys.v24602, maskMove335), (EN.Certificate.SharedKeys.v27692,
       maskMove1083)]⟩,
     ⟨(blockIndex 57), (blockIndex 166), mark57, mark166, template283, [
       (EN.Certificate.SharedKeys.v24603, maskMove337), (EN.Certificate.SharedKeys.v27702,
       maskMove1083)]⟩,
     ⟨(blockIndex 57), (blockIndex 167), mark57, mark167, template283, [
       (EN.Certificate.SharedKeys.v24615, maskMove335), (EN.Certificate.SharedKeys.v27704,
       maskMove1083)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10336
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10368


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 57), (blockIndex 168), mark57, mark168, template283, [
      (EN.Certificate.SharedKeys.v24610, maskMove335), (EN.Certificate.SharedKeys.v27703,
      maskMove1083)]⟩,
     ⟨(blockIndex 57), (blockIndex 169), mark57, mark169, template283, [
       (EN.Certificate.SharedKeys.v24610, maskMove336), (EN.Certificate.SharedKeys.v27693,
       maskMove1084)]⟩,
     ⟨(blockIndex 57), (blockIndex 170), mark57, mark170, template283, [
       (EN.Certificate.SharedKeys.v24616, maskMove335), (EN.Certificate.SharedKeys.v27705,
       maskMove1083)]⟩,
     ⟨(blockIndex 57), (blockIndex 171), mark57, mark171, template283, [
       (EN.Certificate.SharedKeys.v24617, maskMove335), (EN.Certificate.SharedKeys.v27706,
       maskMove1083)]⟩,
     ⟨(blockIndex 57), (blockIndex 172), mark57, mark172, template283, [
       (EN.Certificate.SharedKeys.v24619, maskMove335), (EN.Certificate.SharedKeys.v27708,
       maskMove1083)]⟩,
     ⟨(blockIndex 57), (blockIndex 173), mark57, mark173, template284, [
       (EN.Certificate.SharedKeys.v24934, maskMove350), (EN.Certificate.SharedKeys.v27966,
       maskMove1090)]⟩,
     ⟨(blockIndex 57), (blockIndex 174), mark57, mark174, template284, [
       (EN.Certificate.SharedKeys.v24943, maskMove350), (EN.Certificate.SharedKeys.v27977,
       maskMove1090)]⟩,
     ⟨(blockIndex 57), (blockIndex 175), mark57, mark175, template284, [
       (EN.Certificate.SharedKeys.v24959, maskMove350), (EN.Certificate.SharedKeys.v27979,
       maskMove1090)]⟩,
     ⟨(blockIndex 57), (blockIndex 176), mark57, mark176, template284, [
       (EN.Certificate.SharedKeys.v24951, maskMove350), (EN.Certificate.SharedKeys.v27978,
       maskMove1090)]⟩,
     ⟨(blockIndex 57), (blockIndex 177), mark57, mark177, template284, [
       (EN.Certificate.SharedKeys.v24960, maskMove350), (EN.Certificate.SharedKeys.v27981,
       maskMove1090)]⟩,
     ⟨(blockIndex 57), (blockIndex 178), mark57, mark178, template284, [
       (EN.Certificate.SharedKeys.v24962, maskMove350), (EN.Certificate.SharedKeys.v27982,
       maskMove1090)]⟩,
     ⟨(blockIndex 57), (blockIndex 179), mark57, mark179, template284, [
       (EN.Certificate.SharedKeys.v24961, maskMove350), (EN.Certificate.SharedKeys.v27980,
       maskMove1090)]⟩,
     ⟨(blockIndex 57), (blockIndex 180), mark57, mark180, template284, [
       (EN.Certificate.SharedKeys.v24964, maskMove350), (EN.Certificate.SharedKeys.v27984,
       maskMove1090)]⟩,
     ⟨(blockIndex 57), (blockIndex 181), mark57, mark181, template285, [
       (EN.Certificate.SharedKeys.v25019, maskMove353), (EN.Certificate.SharedKeys.v28033,
       maskMove1092)]⟩,
     ⟨(blockIndex 57), (blockIndex 182), mark57, mark182, template285, [
       (EN.Certificate.SharedKeys.v25027, maskMove352), (EN.Certificate.SharedKeys.v28044,
       maskMove1092)]⟩,
     ⟨(blockIndex 57), (blockIndex 183), mark57, mark183, template285, [
       (EN.Certificate.SharedKeys.v25036, maskMove353), (EN.Certificate.SharedKeys.v28046,
       maskMove1092)]⟩,
     ⟨(blockIndex 57), (blockIndex 184), mark57, mark184, template285, [
       (EN.Certificate.SharedKeys.v25035, maskMove352), (EN.Certificate.SharedKeys.v28045,
       maskMove1092)]⟩,
     ⟨(blockIndex 57), (blockIndex 185), mark57, mark185, template285, [
       (EN.Certificate.SharedKeys.v25026, maskMove353), (EN.Certificate.SharedKeys.v28034,
       maskMove1093)]⟩,
     ⟨(blockIndex 57), (blockIndex 186), mark57, mark186, template285, [
       (EN.Certificate.SharedKeys.v25038, maskMove353), (EN.Certificate.SharedKeys.v28048,
       maskMove1092)]⟩,
     ⟨(blockIndex 57), (blockIndex 187), mark57, mark187, template285, [
       (EN.Certificate.SharedKeys.v25039, maskMove353), (EN.Certificate.SharedKeys.v28049,
       maskMove1092)]⟩,
     ⟨(blockIndex 57), (blockIndex 188), mark57, mark188, template285, [
       (EN.Certificate.SharedKeys.v25037, maskMove353), (EN.Certificate.SharedKeys.v28047,
       maskMove1092)]⟩,
     ⟨(blockIndex 57), (blockIndex 189), mark57, mark189, template285, [
       (EN.Certificate.SharedKeys.v25040, maskMove353), (EN.Certificate.SharedKeys.v28051,
       maskMove1092)]⟩,
     ⟨(blockIndex 57), (blockIndex 190), mark57, mark190, template286, [
       (EN.Certificate.SharedKeys.v24944, maskMove382), (EN.Certificate.SharedKeys.v28777,
       maskMove1131)]⟩,
     ⟨(blockIndex 57), (blockIndex 191), mark57, mark191, template286, [
       (EN.Certificate.SharedKeys.v24935, maskMove382), (EN.Certificate.SharedKeys.v28787,
       maskMove1131)]⟩,
     ⟨(blockIndex 57), (blockIndex 192), mark57, mark192, template286, [
       (EN.Certificate.SharedKeys.v24959, maskMove382), (EN.Certificate.SharedKeys.v28797,
       maskMove1131)]⟩,
     ⟨(blockIndex 57), (blockIndex 193), mark57, mark193, template286, [
       (EN.Certificate.SharedKeys.v24952, maskMove382), (EN.Certificate.SharedKeys.v28798,
       maskMove1131)]⟩,
     ⟨(blockIndex 57), (blockIndex 194), mark57, mark194, template286, [
       (EN.Certificate.SharedKeys.v24966, maskMove382), (EN.Certificate.SharedKeys.v28802,
       maskMove1131)]⟩,
     ⟨(blockIndex 57), (blockIndex 195), mark57, mark195, template286, [
       (EN.Certificate.SharedKeys.v24969, maskMove382), (EN.Certificate.SharedKeys.v28803,
       maskMove1131)]⟩,
     ⟨(blockIndex 57), (blockIndex 196), mark57, mark196, template286, [
       (EN.Certificate.SharedKeys.v24967, maskMove382), (EN.Certificate.SharedKeys.v28799,
       maskMove1131)]⟩,
     ⟨(blockIndex 57), (blockIndex 197), mark57, mark197, template286, [
       (EN.Certificate.SharedKeys.v24970, maskMove382), (EN.Certificate.SharedKeys.v28801,
       maskMove1131)]⟩,
     ⟨(blockIndex 57), (blockIndex 198), mark57, mark198, template287, [
       (EN.Certificate.SharedKeys.v25028, maskMove385), (EN.Certificate.SharedKeys.v28855,
       maskMove1133)]⟩,
     ⟨(blockIndex 57), (blockIndex 199), mark57, mark199, template287, [
       (EN.Certificate.SharedKeys.v25020, maskMove385), (EN.Certificate.SharedKeys.v28865,
       maskMove1133)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10368
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10400


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 200), mark57, mark200, template287, [
      (EN.Certificate.SharedKeys.v25036, maskMove386), (EN.Certificate.SharedKeys.v28875,
      maskMove1133)]⟩,
     ⟨(blockIndex 57), (blockIndex 201), mark57, mark201, template287, [
       (EN.Certificate.SharedKeys.v25036, maskMove385), (EN.Certificate.SharedKeys.v28876,
       maskMove1133)]⟩,
     ⟨(blockIndex 57), (blockIndex 202), mark57, mark202, template287, [
       (EN.Certificate.SharedKeys.v25028, maskMove386), (EN.Certificate.SharedKeys.v28844,
       maskMove1133)]⟩,
     ⟨(blockIndex 57), (blockIndex 203), mark57, mark203, template287, [
       (EN.Certificate.SharedKeys.v25043, maskMove385), (EN.Certificate.SharedKeys.v28880,
       maskMove1133)]⟩,
     ⟨(blockIndex 57), (blockIndex 204), mark57, mark204, template287, [
       (EN.Certificate.SharedKeys.v25045, maskMove385), (EN.Certificate.SharedKeys.v28881,
       maskMove1133)]⟩,
     ⟨(blockIndex 57), (blockIndex 205), mark57, mark205, template287, [
       (EN.Certificate.SharedKeys.v25043, maskMove386), (EN.Certificate.SharedKeys.v28877,
       maskMove1133)]⟩,
     ⟨(blockIndex 57), (blockIndex 206), mark57, mark206, template287, [
       (EN.Certificate.SharedKeys.v25045, maskMove386), (EN.Certificate.SharedKeys.v28879,
       maskMove1133)]⟩,
     ⟨(blockIndex 57), (blockIndex 207), mark57, mark207, template288, [
       (EN.Certificate.SharedKeys.v27339, maskMove393), (EN.Certificate.SharedKeys.v29493,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 208), mark57, mark208, template288, [
       (EN.Certificate.SharedKeys.v27340, maskMove394), (EN.Certificate.SharedKeys.v29504,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 209), mark57, mark209, template288, [
       (EN.Certificate.SharedKeys.v27354, maskMove393), (EN.Certificate.SharedKeys.v29515,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 210), mark57, mark210, template288, [
       (EN.Certificate.SharedKeys.v27348, maskMove393), (EN.Certificate.SharedKeys.v29516,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 211), mark57, mark211, template288, [
       (EN.Certificate.SharedKeys.v27355, maskMove393), (EN.Certificate.SharedKeys.v29521,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 212), mark57, mark212, template288, [
       (EN.Certificate.SharedKeys.v27357, maskMove393), (EN.Certificate.SharedKeys.v29522,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 213), mark57, mark213, template288, [
       (EN.Certificate.SharedKeys.v27356, maskMove393), (EN.Certificate.SharedKeys.v29517,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 214), mark57, mark214, template288, [
       (EN.Certificate.SharedKeys.v27358, maskMove393), (EN.Certificate.SharedKeys.v29518,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 215), mark57, mark215, template288, [
       (EN.Certificate.SharedKeys.v27360, maskMove393), (EN.Certificate.SharedKeys.v29520,
       maskMove1145)]⟩,
     ⟨(blockIndex 57), (blockIndex 216), mark57, mark216, template289, [
       (EN.Certificate.SharedKeys.v27376, maskMove398), (EN.Certificate.SharedKeys.v29584,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 217), mark57, mark217, template289, [
       (EN.Certificate.SharedKeys.v27377, maskMove399), (EN.Certificate.SharedKeys.v29595,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 218), mark57, mark218, template289, [
       (EN.Certificate.SharedKeys.v27383, maskMove400), (EN.Certificate.SharedKeys.v29606,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 219), mark57, mark219, template289, [
       (EN.Certificate.SharedKeys.v27383, maskMove397), (EN.Certificate.SharedKeys.v29607,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 220), mark57, mark220, template289, [
       (EN.Certificate.SharedKeys.v27376, maskMove400), (EN.Certificate.SharedKeys.v29572,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 221), mark57, mark221, template289, [
       (EN.Certificate.SharedKeys.v27385, maskMove398), (EN.Certificate.SharedKeys.v29612,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 222), mark57, mark222, template289, [
       (EN.Certificate.SharedKeys.v27386, maskMove398), (EN.Certificate.SharedKeys.v29613,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 223), mark57, mark223, template289, [
       (EN.Certificate.SharedKeys.v27384, maskMove398), (EN.Certificate.SharedKeys.v29608,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 224), mark57, mark224, template289, [
       (EN.Certificate.SharedKeys.v27385, maskMove400), (EN.Certificate.SharedKeys.v29609,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 225), mark57, mark225, template289, [
       (EN.Certificate.SharedKeys.v27386, maskMove400), (EN.Certificate.SharedKeys.v29611,
       maskMove1148)]⟩,
     ⟨(blockIndex 57), (blockIndex 226), mark57, mark226, template290, [
       (EN.Certificate.SharedKeys.v27656, maskMove503), (EN.Certificate.SharedKeys.v29822,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 227), mark57, mark227, template290, [
       (EN.Certificate.SharedKeys.v27639, maskMove503), (EN.Certificate.SharedKeys.v29823,
       maskMove1248)]⟩,
     ⟨(blockIndex 57), (blockIndex 228), mark57, mark228, template290, [
       (EN.Certificate.SharedKeys.v27648, maskMove503), (EN.Certificate.SharedKeys.v29832,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 229), mark57, mark229, template290, [
       (EN.Certificate.SharedKeys.v27663, maskMove503), (EN.Certificate.SharedKeys.v29833,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 230), mark57, mark230, template290, [
       (EN.Certificate.SharedKeys.v27670, maskMove503), (EN.Certificate.SharedKeys.v29837,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 231), mark57, mark231, template290, [
       (EN.Certificate.SharedKeys.v27674, maskMove503), (EN.Certificate.SharedKeys.v29838,
       maskMove1247)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10400
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10432


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 232), mark57, mark232, template290, [
      (EN.Certificate.SharedKeys.v27672, maskMove503), (EN.Certificate.SharedKeys.v29835,
      maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 233), mark57, mark233, template290, [
       (EN.Certificate.SharedKeys.v27673, maskMove503), (EN.Certificate.SharedKeys.v29836,
       maskMove1247)]⟩,
     ⟨(blockIndex 57), (blockIndex 234), mark57, mark234, template291, [
       (EN.Certificate.SharedKeys.v27703, maskMove505), (EN.Certificate.SharedKeys.v29868,
       maskMove1250)]⟩,
     ⟨(blockIndex 57), (blockIndex 235), mark57, mark235, template291, [
       (EN.Certificate.SharedKeys.v27695, maskMove506), (EN.Certificate.SharedKeys.v29869,
       maskMove1251)]⟩,
     ⟨(blockIndex 57), (blockIndex 236), mark57, mark236, template291, [
       (EN.Certificate.SharedKeys.v27704, maskMove506), (EN.Certificate.SharedKeys.v29878,
       maskMove1250)]⟩,
     ⟨(blockIndex 57), (blockIndex 237), mark57, mark237, template291, [
       (EN.Certificate.SharedKeys.v27711, maskMove506), (EN.Certificate.SharedKeys.v29879,
       maskMove1250)]⟩,
     ⟨(blockIndex 57), (blockIndex 238), mark57, mark238, template291, [
       (EN.Certificate.SharedKeys.v27694, maskMove505), (EN.Certificate.SharedKeys.v29860,
       maskMove1250)]⟩,
     ⟨(blockIndex 57), (blockIndex 239), mark57, mark239, template291, [
       (EN.Certificate.SharedKeys.v27714, maskMove505), (EN.Certificate.SharedKeys.v29883,
       maskMove1250)]⟩,
     ⟨(blockIndex 57), (blockIndex 240), mark57, mark240, template291, [
       (EN.Certificate.SharedKeys.v27716, maskMove505), (EN.Certificate.SharedKeys.v29884,
       maskMove1250)]⟩,
     ⟨(blockIndex 57), (blockIndex 241), mark57, mark241, template291, [
       (EN.Certificate.SharedKeys.v27712, maskMove505), (EN.Certificate.SharedKeys.v29881,
       maskMove1250)]⟩,
     ⟨(blockIndex 57), (blockIndex 242), mark57, mark242, template291, [
       (EN.Certificate.SharedKeys.v27713, maskMove505), (EN.Certificate.SharedKeys.v29882,
       maskMove1250)]⟩,
     ⟨(blockIndex 57), (blockIndex 243), mark57, mark243, template292, [
       (EN.Certificate.SharedKeys.v28788, maskMove514), (EN.Certificate.SharedKeys.v30069,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 244), mark57, mark244, template292, [
       (EN.Certificate.SharedKeys.v28778, maskMove514), (EN.Certificate.SharedKeys.v30080,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 245), mark57, mark245, template292, [
       (EN.Certificate.SharedKeys.v28797, maskMove514), (EN.Certificate.SharedKeys.v30091,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 246), mark57, mark246, template292, [
       (EN.Certificate.SharedKeys.v28806, maskMove514), (EN.Certificate.SharedKeys.v30092,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 247), mark57, mark247, template292, [
       (EN.Certificate.SharedKeys.v28810, maskMove514), (EN.Certificate.SharedKeys.v30097,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 248), mark57, mark248, template292, [
       (EN.Certificate.SharedKeys.v28812, maskMove514), (EN.Certificate.SharedKeys.v30098,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 249), mark57, mark249, template292, [
       (EN.Certificate.SharedKeys.v28807, maskMove514), (EN.Certificate.SharedKeys.v30093,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 250), mark57, mark250, template292, [
       (EN.Certificate.SharedKeys.v28808, maskMove514), (EN.Certificate.SharedKeys.v30095,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 251), mark57, mark251, template292, [
       (EN.Certificate.SharedKeys.v28809, maskMove514), (EN.Certificate.SharedKeys.v30096,
       maskMove1257)]⟩,
     ⟨(blockIndex 57), (blockIndex 252), mark57, mark252, template293, [
       (EN.Certificate.SharedKeys.v28866, maskMove516), (EN.Certificate.SharedKeys.v30160,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 253), mark57, mark253, template293, [
       (EN.Certificate.SharedKeys.v28856, maskMove516), (EN.Certificate.SharedKeys.v30171,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 254), mark57, mark254, template293, [
       (EN.Certificate.SharedKeys.v28875, maskMove516), (EN.Certificate.SharedKeys.v30182,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 255), mark57, mark255, template293, [
       (EN.Certificate.SharedKeys.v28884, maskMove516), (EN.Certificate.SharedKeys.v30183,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 256), mark57, mark256, template293, [
       (EN.Certificate.SharedKeys.v28845, maskMove516), (EN.Certificate.SharedKeys.v30148,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 257), mark57, mark257, template293, [
       (EN.Certificate.SharedKeys.v28888, maskMove516), (EN.Certificate.SharedKeys.v30188,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 258), mark57, mark258, template293, [
       (EN.Certificate.SharedKeys.v28890, maskMove516), (EN.Certificate.SharedKeys.v30189,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 259), mark57, mark259, template293, [
       (EN.Certificate.SharedKeys.v28885, maskMove516), (EN.Certificate.SharedKeys.v30184,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 260), mark57, mark260, template293, [
       (EN.Certificate.SharedKeys.v28886, maskMove516), (EN.Certificate.SharedKeys.v30186,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 261), mark57, mark261, template293, [
       (EN.Certificate.SharedKeys.v28887, maskMove516), (EN.Certificate.SharedKeys.v30187,
       maskMove1259)]⟩,
     ⟨(blockIndex 57), (blockIndex 262), mark57, mark262, template294, [
       (EN.Certificate.SharedKeys.v27988, maskMove552), (EN.Certificate.SharedKeys.v30081,
       maskMove1321)]⟩,
     ⟨(blockIndex 57), (blockIndex 263), mark57, mark263, template294, [
       (EN.Certificate.SharedKeys.v27969, maskMove552), (EN.Certificate.SharedKeys.v30070,
       maskMove1321)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10432
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10464


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 264), mark57, mark264, template294, [
      (EN.Certificate.SharedKeys.v27979, maskMove552), (EN.Certificate.SharedKeys.v30091,
      maskMove1321)]⟩,
     ⟨(blockIndex 57), (blockIndex 265), mark57, mark265, template294, [
       (EN.Certificate.SharedKeys.v27996, maskMove552), (EN.Certificate.SharedKeys.v30101,
       maskMove1321)]⟩,
     ⟨(blockIndex 57), (blockIndex 266), mark57, mark266, template294, [
       (EN.Certificate.SharedKeys.v28005, maskMove552), (EN.Certificate.SharedKeys.v30106,
       maskMove1321)]⟩,
     ⟨(blockIndex 57), (blockIndex 267), mark57, mark267, template294, [
       (EN.Certificate.SharedKeys.v28009, maskMove552), (EN.Certificate.SharedKeys.v30108,
       maskMove1321)]⟩,
     ⟨(blockIndex 57), (blockIndex 268), mark57, mark268, template294, [
       (EN.Certificate.SharedKeys.v28004, maskMove552), (EN.Certificate.SharedKeys.v30102,
       maskMove1321)]⟩,
     ⟨(blockIndex 57), (blockIndex 269), mark57, mark269, template294, [
       (EN.Certificate.SharedKeys.v28007, maskMove552), (EN.Certificate.SharedKeys.v30103,
       maskMove1321)]⟩,
     ⟨(blockIndex 57), (blockIndex 270), mark57, mark270, template294, [
       (EN.Certificate.SharedKeys.v28008, maskMove552), (EN.Certificate.SharedKeys.v30105,
       maskMove1321)]⟩,
     ⟨(blockIndex 57), (blockIndex 271), mark57, mark271, template295, [
       (EN.Certificate.SharedKeys.v28045, maskMove554), (EN.Certificate.SharedKeys.v30172,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 272), mark57, mark272, template295, [
       (EN.Certificate.SharedKeys.v28036, maskMove555), (EN.Certificate.SharedKeys.v30161,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 273), mark57, mark273, template295, [
       (EN.Certificate.SharedKeys.v28046, maskMove555), (EN.Certificate.SharedKeys.v30182,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 274), mark57, mark274, template295, [
       (EN.Certificate.SharedKeys.v28054, maskMove555), (EN.Certificate.SharedKeys.v30192,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 275), mark57, mark275, template295, [
       (EN.Certificate.SharedKeys.v28035, maskMove554), (EN.Certificate.SharedKeys.v30149,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 276), mark57, mark276, template295, [
       (EN.Certificate.SharedKeys.v28058, maskMove554), (EN.Certificate.SharedKeys.v30197,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 277), mark57, mark277, template295, [
       (EN.Certificate.SharedKeys.v28060, maskMove554), (EN.Certificate.SharedKeys.v30199,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 278), mark57, mark278, template295, [
       (EN.Certificate.SharedKeys.v28055, maskMove554), (EN.Certificate.SharedKeys.v30193,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 279), mark57, mark279, template295, [
       (EN.Certificate.SharedKeys.v28056, maskMove554), (EN.Certificate.SharedKeys.v30194,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 280), mark57, mark280, template295, [
       (EN.Certificate.SharedKeys.v28057, maskMove554), (EN.Certificate.SharedKeys.v30196,
       maskMove1323)]⟩,
     ⟨(blockIndex 57), (blockIndex 281), mark57, mark281, template296, [
       (EN.Certificate.SharedKeys.v29505, maskMove562), (EN.Certificate.SharedKeys.v30238,
       maskMove1331)]⟩,
     ⟨(blockIndex 57), (blockIndex 282), mark57, mark282, template296, [
       (EN.Certificate.SharedKeys.v29494, maskMove562), (EN.Certificate.SharedKeys.v30239,
       maskMove1332)]⟩,
     ⟨(blockIndex 57), (blockIndex 283), mark57, mark283, template296, [
       (EN.Certificate.SharedKeys.v29515, maskMove562), (EN.Certificate.SharedKeys.v30250,
       maskMove1331)]⟩,
     ⟨(blockIndex 57), (blockIndex 284), mark57, mark284, template296, [
       (EN.Certificate.SharedKeys.v29525, maskMove562), (EN.Certificate.SharedKeys.v30251,
       maskMove1331)]⟩,
     ⟨(blockIndex 57), (blockIndex 285), mark57, mark285, template296, [
       (EN.Certificate.SharedKeys.v29530, maskMove562), (EN.Certificate.SharedKeys.v30255,
       maskMove1331)]⟩,
     ⟨(blockIndex 57), (blockIndex 286), mark57, mark286, template296, [
       (EN.Certificate.SharedKeys.v29532, maskMove562), (EN.Certificate.SharedKeys.v30256,
       maskMove1331)]⟩,
     ⟨(blockIndex 57), (blockIndex 287), mark57, mark287, template296, [
       (EN.Certificate.SharedKeys.v29527, maskMove562), (EN.Certificate.SharedKeys.v30243,
       maskMove1333)]⟩,
     ⟨(blockIndex 57), (blockIndex 288), mark57, mark288, template296, [
       (EN.Certificate.SharedKeys.v29526, maskMove562), (EN.Certificate.SharedKeys.v30244,
       maskMove1334)]⟩,
     ⟨(blockIndex 57), (blockIndex 289), mark57, mark289, template296, [
       (EN.Certificate.SharedKeys.v29528, maskMove562), (EN.Certificate.SharedKeys.v30253,
       maskMove1331)]⟩,
     ⟨(blockIndex 57), (blockIndex 290), mark57, mark290, template296, [
       (EN.Certificate.SharedKeys.v29529, maskMove562), (EN.Certificate.SharedKeys.v30254,
       maskMove1331)]⟩,
     ⟨(blockIndex 57), (blockIndex 291), mark57, mark291, template297, [
       (EN.Certificate.SharedKeys.v29596, maskMove565), (EN.Certificate.SharedKeys.v30274,
       maskMove1336)]⟩,
     ⟨(blockIndex 57), (blockIndex 292), mark57, mark292, template297, [
       (EN.Certificate.SharedKeys.v29585, maskMove565), (EN.Certificate.SharedKeys.v30275,
       maskMove1337)]⟩,
     ⟨(blockIndex 57), (blockIndex 293), mark57, mark293, template297, [
       (EN.Certificate.SharedKeys.v29606, maskMove565), (EN.Certificate.SharedKeys.v30286,
       maskMove1336)]⟩,
     ⟨(blockIndex 57), (blockIndex 294), mark57, mark294, template297, [
       (EN.Certificate.SharedKeys.v29616, maskMove565), (EN.Certificate.SharedKeys.v30287,
       maskMove1336)]⟩,
     ⟨(blockIndex 57), (blockIndex 295), mark57, mark295, template297, [
       (EN.Certificate.SharedKeys.v29573, maskMove565), (EN.Certificate.SharedKeys.v30268,
       maskMove1336)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10464
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0006 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10496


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

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 296), mark57, mark296, template297, [
      (EN.Certificate.SharedKeys.v29621, maskMove565), (EN.Certificate.SharedKeys.v30291,
      maskMove1336)]⟩,
     ⟨(blockIndex 57), (blockIndex 297), mark57, mark297, template297, [
       (EN.Certificate.SharedKeys.v29623, maskMove565), (EN.Certificate.SharedKeys.v30292,
       maskMove1336)]⟩,
     ⟨(blockIndex 57), (blockIndex 298), mark57, mark298, template297, [
       (EN.Certificate.SharedKeys.v29618, maskMove565), (EN.Certificate.SharedKeys.v30279,
       maskMove1338)]⟩,
     ⟨(blockIndex 57), (blockIndex 299), mark57, mark299, template297, [
       (EN.Certificate.SharedKeys.v29617, maskMove565), (EN.Certificate.SharedKeys.v30280,
       maskMove1339)]⟩,
     ⟨(blockIndex 57), (blockIndex 300), mark57, mark300, template297, [
       (EN.Certificate.SharedKeys.v29619, maskMove565), (EN.Certificate.SharedKeys.v30289,
       maskMove1336)]⟩,
     ⟨(blockIndex 57), (blockIndex 301), mark57, mark301, template297, [
       (EN.Certificate.SharedKeys.v29620, maskMove565), (EN.Certificate.SharedKeys.v30290,
       maskMove1336)]⟩,
     ⟨(blockIndex 58), (blockIndex 58), mark58, mark58, template271, [
       (EN.Certificate.SharedKeys.v17229, maskMove142), (EN.Certificate.SharedKeys.v22472,
       maskMove886)]⟩,
     ⟨(blockIndex 58), (blockIndex 59), mark58, mark59, template271, [
       (EN.Certificate.SharedKeys.v17231, maskMove142), (EN.Certificate.SharedKeys.v22473,
       maskMove886)]⟩,
     ⟨(blockIndex 58), (blockIndex 60), mark58, mark60, template271, [
       (EN.Certificate.SharedKeys.v17230, maskMove143), (EN.Certificate.SharedKeys.v22474,
       maskMove887)]⟩,
     ⟨(blockIndex 58), (blockIndex 61), mark58, mark61, template272, [
       (EN.Certificate.SharedKeys.v18683, maskMove146), (EN.Certificate.SharedKeys.v23015,
       maskMove889)]⟩,
     ⟨(blockIndex 58), (blockIndex 62), mark58, mark62, template272, [
       (EN.Certificate.SharedKeys.v18683, maskMove147), (EN.Certificate.SharedKeys.v23025,
       maskMove889)]⟩,
     ⟨(blockIndex 58), (blockIndex 63), mark58, mark63, template272, [
       (EN.Certificate.SharedKeys.v18691, maskMove147), (EN.Certificate.SharedKeys.v23042,
       maskMove889)]⟩,
     ⟨(blockIndex 58), (blockIndex 64), mark58, mark64, template272, [
       (EN.Certificate.SharedKeys.v18697, maskMove146), (EN.Certificate.SharedKeys.v23049,
       maskMove889)]⟩,
     ⟨(blockIndex 58), (blockIndex 65), mark58, mark65, template272, [
       (EN.Certificate.SharedKeys.v18700, maskMove146), (EN.Certificate.SharedKeys.v23055,
       maskMove889)]⟩,
     ⟨(blockIndex 58), (blockIndex 66), mark58, mark66, template272, [
       (EN.Certificate.SharedKeys.v18702, maskMove146), (EN.Certificate.SharedKeys.v23057,
       maskMove889)]⟩,
     ⟨(blockIndex 58), (blockIndex 67), mark58, mark67, template272, [
       (EN.Certificate.SharedKeys.v18701, maskMove146), (EN.Certificate.SharedKeys.v23056,
       maskMove889)]⟩,
     ⟨(blockIndex 58), (blockIndex 68), mark58, mark68, template272, [
       (EN.Certificate.SharedKeys.v18701, maskMove147), (EN.Certificate.SharedKeys.v23058,
       maskMove889)]⟩,
     ⟨(blockIndex 58), (blockIndex 69), mark58, mark69, template273, [
       (EN.Certificate.SharedKeys.v18797, maskMove149), (EN.Certificate.SharedKeys.v23123,
       maskMove892)]⟩,
     ⟨(blockIndex 58), (blockIndex 70), mark58, mark70, template273, [
       (EN.Certificate.SharedKeys.v18797, maskMove150), (EN.Certificate.SharedKeys.v23132,
       maskMove892)]⟩,
     ⟨(blockIndex 58), (blockIndex 71), mark58, mark71, template273, [
       (EN.Certificate.SharedKeys.v18811, maskMove150), (EN.Certificate.SharedKeys.v23147,
       maskMove892)]⟩,
     ⟨(blockIndex 58), (blockIndex 72), mark58, mark72, template273, [
       (EN.Certificate.SharedKeys.v18817, maskMove149), (EN.Certificate.SharedKeys.v23152,
       maskMove892)]⟩,
     ⟨(blockIndex 58), (blockIndex 73), mark58, mark73, template273, [
       (EN.Certificate.SharedKeys.v18805, maskMove149), (EN.Certificate.SharedKeys.v23133,
       maskMove893)]⟩,
     ⟨(blockIndex 58), (blockIndex 74), mark58, mark74, template273, [
       (EN.Certificate.SharedKeys.v18820, maskMove149), (EN.Certificate.SharedKeys.v23156,
       maskMove892)]⟩,
     ⟨(blockIndex 58), (blockIndex 75), mark58, mark75, template273, [
       (EN.Certificate.SharedKeys.v18822, maskMove149), (EN.Certificate.SharedKeys.v23158,
       maskMove892)]⟩,
     ⟨(blockIndex 58), (blockIndex 76), mark58, mark76, template273, [
       (EN.Certificate.SharedKeys.v18821, maskMove149), (EN.Certificate.SharedKeys.v23157,
       maskMove892)]⟩,
     ⟨(blockIndex 58), (blockIndex 77), mark58, mark77, template273, [
       (EN.Certificate.SharedKeys.v18821, maskMove150), (EN.Certificate.SharedKeys.v23159,
       maskMove892)]⟩,
     ⟨(blockIndex 58), (blockIndex 96), mark58, mark96, template274, [
       (EN.Certificate.SharedKeys.v18368, maskMove178), (EN.Certificate.SharedKeys.v25735,
       maskMove922)]⟩,
     ⟨(blockIndex 58), (blockIndex 97), mark58, mark97, template274, [
       (EN.Certificate.SharedKeys.v18370, maskMove178), (EN.Certificate.SharedKeys.v25736,
       maskMove923)]⟩,
     ⟨(blockIndex 58), (blockIndex 98), mark58, mark98, template274, [
       (EN.Certificate.SharedKeys.v18371, maskMove178), (EN.Certificate.SharedKeys.v25737,
       maskMove927)]⟩,
     ⟨(blockIndex 58), (blockIndex 99), mark58, mark99, template275, [
       (EN.Certificate.SharedKeys.v22285, maskMove181), (EN.Certificate.SharedKeys.v26322,
       maskMove932)]⟩,
     ⟨(blockIndex 58), (blockIndex 100), mark58, mark100, template275, [
       (EN.Certificate.SharedKeys.v22276, maskMove181), (EN.Certificate.SharedKeys.v26341,
       maskMove932)]⟩,
     ⟨(blockIndex 58), (blockIndex 101), mark58, mark101, template275, [
       (EN.Certificate.SharedKeys.v22293, maskMove181), (EN.Certificate.SharedKeys.v26349,
       maskMove932)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10496
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10528


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 102), mark58, mark102, template275, [
      (EN.Certificate.SharedKeys.v22306, maskMove181), (EN.Certificate.SharedKeys.v26356,
      maskMove932)]⟩,
     ⟨(blockIndex 58), (blockIndex 103), mark58, mark103, template275, [
       (EN.Certificate.SharedKeys.v22311, maskMove181), (EN.Certificate.SharedKeys.v26367,
       maskMove932)]⟩,
     ⟨(blockIndex 58), (blockIndex 104), mark58, mark104, template275, [
       (EN.Certificate.SharedKeys.v22313, maskMove181), (EN.Certificate.SharedKeys.v26368,
       maskMove932)]⟩,
     ⟨(blockIndex 58), (blockIndex 105), mark58, mark105, template275, [
       (EN.Certificate.SharedKeys.v22314, maskMove181), (EN.Certificate.SharedKeys.v26362,
       maskMove932)]⟩,
     ⟨(blockIndex 58), (blockIndex 106), mark58, mark106, template275, [
       (EN.Certificate.SharedKeys.v22315, maskMove181), (EN.Certificate.SharedKeys.v26370,
       maskMove932)]⟩,
     ⟨(blockIndex 58), (blockIndex 107), mark58, mark107, template276, [
       (EN.Certificate.SharedKeys.v22448, maskMove184), (EN.Certificate.SharedKeys.v26389,
       maskMove934)]⟩,
     ⟨(blockIndex 58), (blockIndex 108), mark58, mark108, template276, [
       (EN.Certificate.SharedKeys.v22440, maskMove184), (EN.Certificate.SharedKeys.v26401,
       maskMove935)]⟩,
     ⟨(blockIndex 58), (blockIndex 109), mark58, mark109, template276, [
       (EN.Certificate.SharedKeys.v22456, maskMove184), (EN.Certificate.SharedKeys.v26407,
       maskMove934)]⟩,
     ⟨(blockIndex 58), (blockIndex 110), mark58, mark110, template276, [
       (EN.Certificate.SharedKeys.v22468, maskMove184), (EN.Certificate.SharedKeys.v26412,
       maskMove934)]⟩,
     ⟨(blockIndex 58), (blockIndex 111), mark58, mark111, template276, [
       (EN.Certificate.SharedKeys.v22456, maskMove185), (EN.Certificate.SharedKeys.v26391,
       maskMove935)]⟩,
     ⟨(blockIndex 58), (blockIndex 112), mark58, mark112, template276, [
       (EN.Certificate.SharedKeys.v22472, maskMove184), (EN.Certificate.SharedKeys.v26419,
       maskMove934)]⟩,
     ⟨(blockIndex 58), (blockIndex 113), mark58, mark113, template276, [
       (EN.Certificate.SharedKeys.v22474, maskMove184), (EN.Certificate.SharedKeys.v26420,
       maskMove934)]⟩,
     ⟨(blockIndex 58), (blockIndex 114), mark58, mark114, template276, [
       (EN.Certificate.SharedKeys.v22474, maskMove185), (EN.Certificate.SharedKeys.v26416,
       maskMove934)]⟩,
     ⟨(blockIndex 58), (blockIndex 115), mark58, mark115, template276, [
       (EN.Certificate.SharedKeys.v22475, maskMove184), (EN.Certificate.SharedKeys.v26422,
       maskMove934)]⟩,
     ⟨(blockIndex 58), (blockIndex 116), mark58, mark116, template277, [
       (EN.Certificate.SharedKeys.v19165, maskMove235), (EN.Certificate.SharedKeys.v26341,
       maskMove980)]⟩,
     ⟨(blockIndex 58), (blockIndex 117), mark58, mark117, template277, [
       (EN.Certificate.SharedKeys.v19148, maskMove235), (EN.Certificate.SharedKeys.v26322,
       maskMove980)]⟩,
     ⟨(blockIndex 58), (blockIndex 118), mark58, mark118, template277, [
       (EN.Certificate.SharedKeys.v19157, maskMove235), (EN.Certificate.SharedKeys.v26332,
       maskMove980)]⟩,
     ⟨(blockIndex 58), (blockIndex 119), mark58, mark119, template277, [
       (EN.Certificate.SharedKeys.v19178, maskMove235), (EN.Certificate.SharedKeys.v26356,
       maskMove980)]⟩,
     ⟨(blockIndex 58), (blockIndex 120), mark58, mark120, template277, [
       (EN.Certificate.SharedKeys.v19183, maskMove235), (EN.Certificate.SharedKeys.v26367,
       maskMove980)]⟩,
     ⟨(blockIndex 58), (blockIndex 121), mark58, mark121, template277, [
       (EN.Certificate.SharedKeys.v19186, maskMove235), (EN.Certificate.SharedKeys.v26371,
       maskMove980)]⟩,
     ⟨(blockIndex 58), (blockIndex 122), mark58, mark122, template277, [
       (EN.Certificate.SharedKeys.v19184, maskMove235), (EN.Certificate.SharedKeys.v26362,
       maskMove980)]⟩,
     ⟨(blockIndex 58), (blockIndex 123), mark58, mark123, template277, [
       (EN.Certificate.SharedKeys.v19187, maskMove235), (EN.Certificate.SharedKeys.v26369,
       maskMove980)]⟩,
     ⟨(blockIndex 58), (blockIndex 124), mark58, mark124, template278, [
       (EN.Certificate.SharedKeys.v19312, maskMove238), (EN.Certificate.SharedKeys.v26401,
       maskMove983)]⟩,
     ⟨(blockIndex 58), (blockIndex 125), mark58, mark125, template278, [
       (EN.Certificate.SharedKeys.v19298, maskMove238), (EN.Certificate.SharedKeys.v26389,
       maskMove984)]⟩,
     ⟨(blockIndex 58), (blockIndex 126), mark58, mark126, template278, [
       (EN.Certificate.SharedKeys.v19305, maskMove238), (EN.Certificate.SharedKeys.v26399,
       maskMove984)]⟩,
     ⟨(blockIndex 58), (blockIndex 127), mark58, mark127, template278, [
       (EN.Certificate.SharedKeys.v19323, maskMove238), (EN.Certificate.SharedKeys.v26412,
       maskMove984)]⟩,
     ⟨(blockIndex 58), (blockIndex 128), mark58, mark128, template278, [
       (EN.Certificate.SharedKeys.v19313, maskMove239), (EN.Certificate.SharedKeys.v26391,
       maskMove983)]⟩,
     ⟨(blockIndex 58), (blockIndex 129), mark58, mark129, template278, [
       (EN.Certificate.SharedKeys.v19326, maskMove238), (EN.Certificate.SharedKeys.v26419,
       maskMove984)]⟩,
     ⟨(blockIndex 58), (blockIndex 130), mark58, mark130, template278, [
       (EN.Certificate.SharedKeys.v19329, maskMove238), (EN.Certificate.SharedKeys.v26423,
       maskMove984)]⟩,
     ⟨(blockIndex 58), (blockIndex 131), mark58, mark131, template278, [
       (EN.Certificate.SharedKeys.v19327, maskMove238), (EN.Certificate.SharedKeys.v26416,
       maskMove984)]⟩,
     ⟨(blockIndex 58), (blockIndex 132), mark58, mark132, template278, [
       (EN.Certificate.SharedKeys.v19330, maskMove238), (EN.Certificate.SharedKeys.v26421,
       maskMove984)]⟩,
     ⟨(blockIndex 58), (blockIndex 133), mark58, mark133, template279, [
       (EN.Certificate.SharedKeys.v23025, maskMove248), (EN.Certificate.SharedKeys.v27205,
       maskMove995)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10528
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1056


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
    [⟨(blockIndex 6), (blockIndex 165), mark6, mark165, template53, [
      (EN.Certificate.SharedKeys.v07301, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 166), mark6, mark166, template53, [
       (EN.Certificate.SharedKeys.v07313, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 168), mark6, mark168, template53, [
       (EN.Certificate.SharedKeys.v07307, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 169), mark6, mark169, template53, [
       (EN.Certificate.SharedKeys.v07307, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 170), mark6, mark170, template53, [
       (EN.Certificate.SharedKeys.v07319, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 172), mark6, mark172, template53, [
       (EN.Certificate.SharedKeys.v07324, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 173), mark6, mark173, template54, [
       (EN.Certificate.SharedKeys.v07630, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 174), mark6, mark174, template54, [
       (EN.Certificate.SharedKeys.v07643, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 176), mark6, mark176, template54, [
       (EN.Certificate.SharedKeys.v07636, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 177), mark6, mark177, template54, [
       (EN.Certificate.SharedKeys.v07642, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 179), mark6, mark179, template54, [
       (EN.Certificate.SharedKeys.v07635, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 180), mark6, mark180, template54, [
       (EN.Certificate.SharedKeys.v07647, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 181), mark6, mark181, template55, [
       (EN.Certificate.SharedKeys.v07872, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 182), mark6, mark182, template55, [
       (EN.Certificate.SharedKeys.v07891, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 184), mark6, mark184, template55, [
       (EN.Certificate.SharedKeys.v07884, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 185), mark6, mark185, template55, [
       (EN.Certificate.SharedKeys.v07878, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 186), mark6, mark186, template55, [
       (EN.Certificate.SharedKeys.v07904, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 188), mark6, mark188, template55, [
       (EN.Certificate.SharedKeys.v07897, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 189), mark6, mark189, template55, [
       (EN.Certificate.SharedKeys.v07910, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 190), mark6, mark190, template56, [
       (EN.Certificate.SharedKeys.v09805, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 191), mark6, mark191, template56, [
       (EN.Certificate.SharedKeys.v09812, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 192), mark6, mark192, template56, [
       (EN.Certificate.SharedKeys.v09826, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 193), mark6, mark193, template56, [
       (EN.Certificate.SharedKeys.v09819, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 194), mark6, mark194, template56, [
       (EN.Certificate.SharedKeys.v09833, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 195), mark6, mark195, template56, [
       (EN.Certificate.SharedKeys.v09840, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 196), mark6, mark196, template56, [
       (EN.Certificate.SharedKeys.v09847, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 197), mark6, mark197, template56, [
       (EN.Certificate.SharedKeys.v09854, maskMove56)]⟩,
     ⟨(blockIndex 6), (blockIndex 198), mark6, mark198, template57, [
       (EN.Certificate.SharedKeys.v10057, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 199), mark6, mark199, template57, [
       (EN.Certificate.SharedKeys.v10069, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 200), mark6, mark200, template57, [
       (EN.Certificate.SharedKeys.v10083, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 201), mark6, mark201, template57, [
       (EN.Certificate.SharedKeys.v10076, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 202), mark6, mark202, template57, [
       (EN.Certificate.SharedKeys.v10062, maskMove57)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1056
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10560


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 134), mark58, mark134, template279, [
      (EN.Certificate.SharedKeys.v23015, maskMove248), (EN.Certificate.SharedKeys.v27205,
      maskMove996)]⟩,
     ⟨(blockIndex 58), (blockIndex 135), mark58, mark135, template279, [
       (EN.Certificate.SharedKeys.v23034, maskMove248), (EN.Certificate.SharedKeys.v27215,
       maskMove996)]⟩,
     ⟨(blockIndex 58), (blockIndex 136), mark58, mark136, template279, [
       (EN.Certificate.SharedKeys.v23049, maskMove248), (EN.Certificate.SharedKeys.v27221,
       maskMove995)]⟩,
     ⟨(blockIndex 58), (blockIndex 137), mark58, mark137, template279, [
       (EN.Certificate.SharedKeys.v23055, maskMove248), (EN.Certificate.SharedKeys.v27235,
       maskMove995)]⟩,
     ⟨(blockIndex 58), (blockIndex 138), mark58, mark138, template279, [
       (EN.Certificate.SharedKeys.v23059, maskMove248), (EN.Certificate.SharedKeys.v27236,
       maskMove995)]⟩,
     ⟨(blockIndex 58), (blockIndex 139), mark58, mark139, template279, [
       (EN.Certificate.SharedKeys.v23058, maskMove248), (EN.Certificate.SharedKeys.v27227,
       maskMove995)]⟩,
     ⟨(blockIndex 58), (blockIndex 140), mark58, mark140, template279, [
       (EN.Certificate.SharedKeys.v23056, maskMove248), (EN.Certificate.SharedKeys.v27227,
       maskMove996)]⟩,
     ⟨(blockIndex 58), (blockIndex 141), mark58, mark141, template279, [
       (EN.Certificate.SharedKeys.v23060, maskMove248), (EN.Certificate.SharedKeys.v27232,
       maskMove996)]⟩,
     ⟨(blockIndex 58), (blockIndex 142), mark58, mark142, template280, [
       (EN.Certificate.SharedKeys.v23132, maskMove251), (EN.Certificate.SharedKeys.v27256,
       maskMove998)]⟩,
     ⟨(blockIndex 58), (blockIndex 143), mark58, mark143, template280, [
       (EN.Certificate.SharedKeys.v23123, maskMove251), (EN.Certificate.SharedKeys.v27256,
       maskMove999)]⟩,
     ⟨(blockIndex 58), (blockIndex 144), mark58, mark144, template280, [
       (EN.Certificate.SharedKeys.v23141, maskMove251), (EN.Certificate.SharedKeys.v27266,
       maskMove999)]⟩,
     ⟨(blockIndex 58), (blockIndex 145), mark58, mark145, template280, [
       (EN.Certificate.SharedKeys.v23152, maskMove251), (EN.Certificate.SharedKeys.v27272,
       maskMove998)]⟩,
     ⟨(blockIndex 58), (blockIndex 146), mark58, mark146, template280, [
       (EN.Certificate.SharedKeys.v23133, maskMove252), (EN.Certificate.SharedKeys.v27245,
       maskMove998)]⟩,
     ⟨(blockIndex 58), (blockIndex 147), mark58, mark147, template280, [
       (EN.Certificate.SharedKeys.v23156, maskMove251), (EN.Certificate.SharedKeys.v27286,
       maskMove998)]⟩,
     ⟨(blockIndex 58), (blockIndex 148), mark58, mark148, template280, [
       (EN.Certificate.SharedKeys.v23160, maskMove251), (EN.Certificate.SharedKeys.v27287,
       maskMove998)]⟩,
     ⟨(blockIndex 58), (blockIndex 149), mark58, mark149, template280, [
       (EN.Certificate.SharedKeys.v23159, maskMove251), (EN.Certificate.SharedKeys.v27278,
       maskMove998)]⟩,
     ⟨(blockIndex 58), (blockIndex 150), mark58, mark150, template280, [
       (EN.Certificate.SharedKeys.v23157, maskMove251), (EN.Certificate.SharedKeys.v27278,
       maskMove999)]⟩,
     ⟨(blockIndex 58), (blockIndex 151), mark58, mark151, template280, [
       (EN.Certificate.SharedKeys.v23161, maskMove251), (EN.Certificate.SharedKeys.v27283,
       maskMove999)]⟩,
     ⟨(blockIndex 58), (blockIndex 152), mark58, mark152, template281, [
       (EN.Certificate.SharedKeys.v05720, maskMove17)]⟩,
     ⟨(blockIndex 58), (blockIndex 153), mark58, mark153, template282, [
       (EN.Certificate.SharedKeys.v24521, maskMove331), (EN.Certificate.SharedKeys.v27640,
       maskMove1081)]⟩,
     ⟨(blockIndex 58), (blockIndex 154), mark58, mark154, template281, [
       (EN.Certificate.SharedKeys.v05720, maskMove18)]⟩,
     ⟨(blockIndex 58), (blockIndex 155), mark58, mark155, template282, [
       (EN.Certificate.SharedKeys.v24521, maskMove332), (EN.Certificate.SharedKeys.v27657,
       maskMove1081)]⟩,
     ⟨(blockIndex 58), (blockIndex 156), mark58, mark156, template281, [
       (EN.Certificate.SharedKeys.v05760, maskMove18)]⟩,
     ⟨(blockIndex 58), (blockIndex 157), mark58, mark157, template282, [
       (EN.Certificate.SharedKeys.v24532, maskMove332), (EN.Certificate.SharedKeys.v27670,
       maskMove1081)]⟩,
     ⟨(blockIndex 58), (blockIndex 158), mark58, mark158, template281, [
       (EN.Certificate.SharedKeys.v05786, maskMove17)]⟩,
     ⟨(blockIndex 58), (blockIndex 159), mark58, mark159, template282, [
       (EN.Certificate.SharedKeys.v24527, maskMove331), (EN.Certificate.SharedKeys.v27664,
       maskMove1081)]⟩,
     ⟨(blockIndex 58), (blockIndex 160), mark58, mark160, template281, [
       (EN.Certificate.SharedKeys.v05798, maskMove17)]⟩,
     ⟨(blockIndex 58), (blockIndex 161), mark58, mark161, template282, [
       (EN.Certificate.SharedKeys.v24536, maskMove331), (EN.Certificate.SharedKeys.v27675,
       maskMove1081)]⟩,
     ⟨(blockIndex 58), (blockIndex 162), mark58, mark162, template281, [
       (EN.Certificate.SharedKeys.v05803, maskMove17)]⟩,
     ⟨(blockIndex 58), (blockIndex 163), mark58, mark163, template282, [
       (EN.Certificate.SharedKeys.v24537, maskMove331), (EN.Certificate.SharedKeys.v27676,
       maskMove1081)]⟩,
     ⟨(blockIndex 58), (blockIndex 164), mark58, mark164, template282, [
       (EN.Certificate.SharedKeys.v24538, maskMove331), (EN.Certificate.SharedKeys.v27678,
       maskMove1081)]⟩,
     ⟨(blockIndex 58), (blockIndex 165), mark58, mark165, template283, [
       (EN.Certificate.SharedKeys.v24604, maskMove335), (EN.Certificate.SharedKeys.v27696,
       maskMove1083)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10560
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10592


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 166), mark58, mark166, template283, [
      (EN.Certificate.SharedKeys.v24604, maskMove337), (EN.Certificate.SharedKeys.v27707,
      maskMove1084)]⟩,
     ⟨(blockIndex 58), (blockIndex 167), mark58, mark167, template283, [
       (EN.Certificate.SharedKeys.v24616, maskMove337), (EN.Certificate.SharedKeys.v27714,
       maskMove1084)]⟩,
     ⟨(blockIndex 58), (blockIndex 168), mark58, mark168, template283, [
       (EN.Certificate.SharedKeys.v24611, maskMove335), (EN.Certificate.SharedKeys.v27712,
       maskMove1083)]⟩,
     ⟨(blockIndex 58), (blockIndex 169), mark58, mark169, template283, [
       (EN.Certificate.SharedKeys.v24611, maskMove336), (EN.Certificate.SharedKeys.v27698,
       maskMove1084)]⟩,
     ⟨(blockIndex 58), (blockIndex 170), mark58, mark170, template283, [
       (EN.Certificate.SharedKeys.v24620, maskMove335), (EN.Certificate.SharedKeys.v27717,
       maskMove1083)]⟩,
     ⟨(blockIndex 58), (blockIndex 171), mark58, mark171, template283, [
       (EN.Certificate.SharedKeys.v24621, maskMove335), (EN.Certificate.SharedKeys.v27718,
       maskMove1083)]⟩,
     ⟨(blockIndex 58), (blockIndex 172), mark58, mark172, template283, [
       (EN.Certificate.SharedKeys.v24622, maskMove335), (EN.Certificate.SharedKeys.v27720,
       maskMove1083)]⟩,
     ⟨(blockIndex 58), (blockIndex 173), mark58, mark173, template284, [
       (EN.Certificate.SharedKeys.v24936, maskMove350), (EN.Certificate.SharedKeys.v27971,
       maskMove1090)]⟩,
     ⟨(blockIndex 58), (blockIndex 174), mark58, mark174, template284, [
       (EN.Certificate.SharedKeys.v24945, maskMove350), (EN.Certificate.SharedKeys.v27990,
       maskMove1090)]⟩,
     ⟨(blockIndex 58), (blockIndex 175), mark58, mark175, template284, [
       (EN.Certificate.SharedKeys.v24966, maskMove350), (EN.Certificate.SharedKeys.v28005,
       maskMove1090)]⟩,
     ⟨(blockIndex 58), (blockIndex 176), mark58, mark176, template284, [
       (EN.Certificate.SharedKeys.v24953, maskMove350), (EN.Certificate.SharedKeys.v27998,
       maskMove1090)]⟩,
     ⟨(blockIndex 58), (blockIndex 177), mark58, mark177, template284, [
       (EN.Certificate.SharedKeys.v24971, maskMove350), (EN.Certificate.SharedKeys.v28016,
       maskMove1090)]⟩,
     ⟨(blockIndex 58), (blockIndex 178), mark58, mark178, template284, [
       (EN.Certificate.SharedKeys.v24973, maskMove350), (EN.Certificate.SharedKeys.v28017,
       maskMove1090)]⟩,
     ⟨(blockIndex 58), (blockIndex 179), mark58, mark179, template284, [
       (EN.Certificate.SharedKeys.v24972, maskMove350), (EN.Certificate.SharedKeys.v28011,
       maskMove1090)]⟩,
     ⟨(blockIndex 58), (blockIndex 180), mark58, mark180, template284, [
       (EN.Certificate.SharedKeys.v24975, maskMove350), (EN.Certificate.SharedKeys.v28019,
       maskMove1090)]⟩,
     ⟨(blockIndex 58), (blockIndex 181), mark58, mark181, template285, [
       (EN.Certificate.SharedKeys.v25021, maskMove352), (EN.Certificate.SharedKeys.v28038,
       maskMove1092)]⟩,
     ⟨(blockIndex 58), (blockIndex 182), mark58, mark182, template285, [
       (EN.Certificate.SharedKeys.v25029, maskMove352), (EN.Certificate.SharedKeys.v28050,
       maskMove1093)]⟩,
     ⟨(blockIndex 58), (blockIndex 183), mark58, mark183, template285, [
       (EN.Certificate.SharedKeys.v25043, maskMove352), (EN.Certificate.SharedKeys.v28058,
       maskMove1093)]⟩,
     ⟨(blockIndex 58), (blockIndex 184), mark58, mark184, template285, [
       (EN.Certificate.SharedKeys.v25037, maskMove352), (EN.Certificate.SharedKeys.v28056,
       maskMove1092)]⟩,
     ⟨(blockIndex 58), (blockIndex 185), mark58, mark185, template285, [
       (EN.Certificate.SharedKeys.v25030, maskMove353), (EN.Certificate.SharedKeys.v28040,
       maskMove1093)]⟩,
     ⟨(blockIndex 58), (blockIndex 186), mark58, mark186, template285, [
       (EN.Certificate.SharedKeys.v25046, maskMove352), (EN.Certificate.SharedKeys.v28065,
       maskMove1092)]⟩,
     ⟨(blockIndex 58), (blockIndex 187), mark58, mark187, template285, [
       (EN.Certificate.SharedKeys.v25048, maskMove352), (EN.Certificate.SharedKeys.v28066,
       maskMove1092)]⟩,
     ⟨(blockIndex 58), (blockIndex 188), mark58, mark188, template285, [
       (EN.Certificate.SharedKeys.v25047, maskMove352), (EN.Certificate.SharedKeys.v28062,
       maskMove1092)]⟩,
     ⟨(blockIndex 58), (blockIndex 189), mark58, mark189, template285, [
       (EN.Certificate.SharedKeys.v25050, maskMove352), (EN.Certificate.SharedKeys.v28068,
       maskMove1092)]⟩,
     ⟨(blockIndex 58), (blockIndex 190), mark58, mark190, template286, [
       (EN.Certificate.SharedKeys.v24945, maskMove382), (EN.Certificate.SharedKeys.v28783,
       maskMove1131)]⟩,
     ⟨(blockIndex 58), (blockIndex 191), mark58, mark191, template286, [
       (EN.Certificate.SharedKeys.v24936, maskMove382), (EN.Certificate.SharedKeys.v28793,
       maskMove1131)]⟩,
     ⟨(blockIndex 58), (blockIndex 192), mark58, mark192, template286, [
       (EN.Certificate.SharedKeys.v24960, maskMove382), (EN.Certificate.SharedKeys.v28810,
       maskMove1131)]⟩,
     ⟨(blockIndex 58), (blockIndex 193), mark58, mark193, template286, [
       (EN.Certificate.SharedKeys.v24953, maskMove382), (EN.Certificate.SharedKeys.v28817,
       maskMove1131)]⟩,
     ⟨(blockIndex 58), (blockIndex 194), mark58, mark194, template286, [
       (EN.Certificate.SharedKeys.v24971, maskMove382), (EN.Certificate.SharedKeys.v28835,
       maskMove1131)]⟩,
     ⟨(blockIndex 58), (blockIndex 195), mark58, mark195, template286, [
       (EN.Certificate.SharedKeys.v24974, maskMove382), (EN.Certificate.SharedKeys.v28836,
       maskMove1131)]⟩,
     ⟨(blockIndex 58), (blockIndex 196), mark58, mark196, template286, [
       (EN.Certificate.SharedKeys.v24972, maskMove382), (EN.Certificate.SharedKeys.v28823,
       maskMove1131)]⟩,
     ⟨(blockIndex 58), (blockIndex 197), mark58, mark197, template286, [
       (EN.Certificate.SharedKeys.v24975, maskMove382), (EN.Certificate.SharedKeys.v28832,
       maskMove1131)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10592
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10624


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 198), mark58, mark198, template287, [
      (EN.Certificate.SharedKeys.v25029, maskMove385), (EN.Certificate.SharedKeys.v28861,
      maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 199), mark58, mark199, template287, [
       (EN.Certificate.SharedKeys.v25021, maskMove385), (EN.Certificate.SharedKeys.v28871,
       maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 200), mark58, mark200, template287, [
       (EN.Certificate.SharedKeys.v25038, maskMove386), (EN.Certificate.SharedKeys.v28888,
       maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 201), mark58, mark201, template287, [
       (EN.Certificate.SharedKeys.v25037, maskMove385), (EN.Certificate.SharedKeys.v28895,
       maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 202), mark58, mark202, template287, [
       (EN.Certificate.SharedKeys.v25030, maskMove386), (EN.Certificate.SharedKeys.v28850,
       maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 203), mark58, mark203, template287, [
       (EN.Certificate.SharedKeys.v25046, maskMove385), (EN.Certificate.SharedKeys.v28913,
       maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 204), mark58, mark204, template287, [
       (EN.Certificate.SharedKeys.v25049, maskMove385), (EN.Certificate.SharedKeys.v28914,
       maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 205), mark58, mark205, template287, [
       (EN.Certificate.SharedKeys.v25047, maskMove385), (EN.Certificate.SharedKeys.v28901,
       maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 206), mark58, mark206, template287, [
       (EN.Certificate.SharedKeys.v25050, maskMove385), (EN.Certificate.SharedKeys.v28910,
       maskMove1133)]⟩,
     ⟨(blockIndex 58), (blockIndex 207), mark58, mark207, template288, [
       (EN.Certificate.SharedKeys.v27341, maskMove393), (EN.Certificate.SharedKeys.v29500,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 208), mark58, mark208, template288, [
       (EN.Certificate.SharedKeys.v27341, maskMove394), (EN.Certificate.SharedKeys.v29511,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 209), mark58, mark209, template288, [
       (EN.Certificate.SharedKeys.v27355, maskMove394), (EN.Certificate.SharedKeys.v29530,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 210), mark58, mark210, template288, [
       (EN.Certificate.SharedKeys.v27349, maskMove393), (EN.Certificate.SharedKeys.v29538,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 211), mark58, mark211, template288, [
       (EN.Certificate.SharedKeys.v27361, maskMove393), (EN.Certificate.SharedKeys.v29563,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 212), mark58, mark212, template288, [
       (EN.Certificate.SharedKeys.v27363, maskMove393), (EN.Certificate.SharedKeys.v29564,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 213), mark58, mark213, template288, [
       (EN.Certificate.SharedKeys.v27362, maskMove393), (EN.Certificate.SharedKeys.v29545,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 214), mark58, mark214, template288, [
       (EN.Certificate.SharedKeys.v27362, maskMove394), (EN.Certificate.SharedKeys.v29551,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 215), mark58, mark215, template288, [
       (EN.Certificate.SharedKeys.v27364, maskMove393), (EN.Certificate.SharedKeys.v29560,
       maskMove1145)]⟩,
     ⟨(blockIndex 58), (blockIndex 216), mark58, mark216, template289, [
       (EN.Certificate.SharedKeys.v27378, maskMove397), (EN.Certificate.SharedKeys.v29591,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 217), mark58, mark217, template289, [
       (EN.Certificate.SharedKeys.v27378, maskMove399), (EN.Certificate.SharedKeys.v29602,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 218), mark58, mark218, template289, [
       (EN.Certificate.SharedKeys.v27385, maskMove401), (EN.Certificate.SharedKeys.v29621,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 219), mark58, mark219, template289, [
       (EN.Certificate.SharedKeys.v27384, maskMove397), (EN.Certificate.SharedKeys.v29629,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 220), mark58, mark220, template289, [
       (EN.Certificate.SharedKeys.v27380, maskMove400), (EN.Certificate.SharedKeys.v29579,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 221), mark58, mark221, template289, [
       (EN.Certificate.SharedKeys.v27388, maskMove397), (EN.Certificate.SharedKeys.v29654,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 222), mark58, mark222, template289, [
       (EN.Certificate.SharedKeys.v27390, maskMove397), (EN.Certificate.SharedKeys.v29655,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 223), mark58, mark223, template289, [
       (EN.Certificate.SharedKeys.v27389, maskMove397), (EN.Certificate.SharedKeys.v29636,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 224), mark58, mark224, template289, [
       (EN.Certificate.SharedKeys.v27389, maskMove399), (EN.Certificate.SharedKeys.v29642,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 225), mark58, mark225, template289, [
       (EN.Certificate.SharedKeys.v27391, maskMove397), (EN.Certificate.SharedKeys.v29651,
       maskMove1148)]⟩,
     ⟨(blockIndex 58), (blockIndex 226), mark58, mark226, template290, [
       (EN.Certificate.SharedKeys.v27657, maskMove503), (EN.Certificate.SharedKeys.v29828,
       maskMove1247)]⟩,
     ⟨(blockIndex 58), (blockIndex 227), mark58, mark227, template290, [
       (EN.Certificate.SharedKeys.v27640, maskMove503), (EN.Certificate.SharedKeys.v29828,
       maskMove1248)]⟩,
     ⟨(blockIndex 58), (blockIndex 228), mark58, mark228, template290, [
       (EN.Certificate.SharedKeys.v27649, maskMove503), (EN.Certificate.SharedKeys.v29837,
       maskMove1248)]⟩,
     ⟨(blockIndex 58), (blockIndex 229), mark58, mark229, template290, [
       (EN.Certificate.SharedKeys.v27664, maskMove503), (EN.Certificate.SharedKeys.v29843,
       maskMove1247)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10624
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10656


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
    [⟨(blockIndex 58), (blockIndex 230), mark58, mark230, template290, [
      (EN.Certificate.SharedKeys.v27675, maskMove503), (EN.Certificate.SharedKeys.v29854,
      maskMove1247)]⟩,
     ⟨(blockIndex 58), (blockIndex 231), mark58, mark231, template290, [
       (EN.Certificate.SharedKeys.v27679, maskMove503), (EN.Certificate.SharedKeys.v29855,
       maskMove1247)]⟩,
     ⟨(blockIndex 58), (blockIndex 232), mark58, mark232, template290, [
       (EN.Certificate.SharedKeys.v27677, maskMove503), (EN.Certificate.SharedKeys.v29848,
       maskMove1248)]⟩,
     ⟨(blockIndex 58), (blockIndex 233), mark58, mark233, template290, [
       (EN.Certificate.SharedKeys.v27678, maskMove503), (EN.Certificate.SharedKeys.v29852,
       maskMove1247)]⟩,
     ⟨(blockIndex 58), (blockIndex 234), mark58, mark234, template291, [
       (EN.Certificate.SharedKeys.v27707, maskMove505), (EN.Certificate.SharedKeys.v29874,
       maskMove1250)]⟩,
     ⟨(blockIndex 58), (blockIndex 235), mark58, mark235, template291, [
       (EN.Certificate.SharedKeys.v27696, maskMove506), (EN.Certificate.SharedKeys.v29874,
       maskMove1251)]⟩,
     ⟨(blockIndex 58), (blockIndex 236), mark58, mark236, template291, [
       (EN.Certificate.SharedKeys.v27705, maskMove506), (EN.Certificate.SharedKeys.v29883,
       maskMove1251)]⟩,
     ⟨(blockIndex 58), (blockIndex 237), mark58, mark237, template291, [
       (EN.Certificate.SharedKeys.v27712, maskMove506), (EN.Certificate.SharedKeys.v29889,
       maskMove1250)]⟩,
     ⟨(blockIndex 58), (blockIndex 238), mark58, mark238, template291, [
       (EN.Certificate.SharedKeys.v27698, maskMove505), (EN.Certificate.SharedKeys.v29864,
       maskMove1250)]⟩,
     ⟨(blockIndex 58), (blockIndex 239), mark58, mark239, template291, [
       (EN.Certificate.SharedKeys.v27717, maskMove506), (EN.Certificate.SharedKeys.v29900,
       maskMove1250)]⟩,
     ⟨(blockIndex 58), (blockIndex 240), mark58, mark240, template291, [
       (EN.Certificate.SharedKeys.v27721, maskMove506), (EN.Certificate.SharedKeys.v29901,
       maskMove1250)]⟩,
     ⟨(blockIndex 58), (blockIndex 241), mark58, mark241, template291, [
       (EN.Certificate.SharedKeys.v27719, maskMove506), (EN.Certificate.SharedKeys.v29894,
       maskMove1251)]⟩,
     ⟨(blockIndex 58), (blockIndex 242), mark58, mark242, template291, [
       (EN.Certificate.SharedKeys.v27720, maskMove506), (EN.Certificate.SharedKeys.v29898,
       maskMove1250)]⟩,
     ⟨(blockIndex 58), (blockIndex 243), mark58, mark243, template292, [
       (EN.Certificate.SharedKeys.v28793, maskMove514), (EN.Certificate.SharedKeys.v30076,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 244), mark58, mark244, template292, [
       (EN.Certificate.SharedKeys.v28783, maskMove514), (EN.Certificate.SharedKeys.v30087,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 245), mark58, mark245, template292, [
       (EN.Certificate.SharedKeys.v28802, maskMove514), (EN.Certificate.SharedKeys.v30106,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 246), mark58, mark246, template292, [
       (EN.Certificate.SharedKeys.v28817, maskMove514), (EN.Certificate.SharedKeys.v30114,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 247), mark58, mark247, template292, [
       (EN.Certificate.SharedKeys.v28835, maskMove514), (EN.Certificate.SharedKeys.v30139,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 248), mark58, mark248, template292, [
       (EN.Certificate.SharedKeys.v28837, maskMove514), (EN.Certificate.SharedKeys.v30140,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 249), mark58, mark249, template292, [
       (EN.Certificate.SharedKeys.v28823, maskMove514), (EN.Certificate.SharedKeys.v30121,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 250), mark58, mark250, template292, [
       (EN.Certificate.SharedKeys.v28828, maskMove514), (EN.Certificate.SharedKeys.v30132,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 251), mark58, mark251, template292, [
       (EN.Certificate.SharedKeys.v28832, maskMove514), (EN.Certificate.SharedKeys.v30136,
       maskMove1257)]⟩,
     ⟨(blockIndex 58), (blockIndex 252), mark58, mark252, template293, [
       (EN.Certificate.SharedKeys.v28871, maskMove516), (EN.Certificate.SharedKeys.v30167,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 253), mark58, mark253, template293, [
       (EN.Certificate.SharedKeys.v28861, maskMove516), (EN.Certificate.SharedKeys.v30178,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 254), mark58, mark254, template293, [
       (EN.Certificate.SharedKeys.v28880, maskMove516), (EN.Certificate.SharedKeys.v30197,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 255), mark58, mark255, template293, [
       (EN.Certificate.SharedKeys.v28895, maskMove516), (EN.Certificate.SharedKeys.v30205,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 256), mark58, mark256, template293, [
       (EN.Certificate.SharedKeys.v28850, maskMove516), (EN.Certificate.SharedKeys.v30155,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 257), mark58, mark257, template293, [
       (EN.Certificate.SharedKeys.v28913, maskMove516), (EN.Certificate.SharedKeys.v30230,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 258), mark58, mark258, template293, [
       (EN.Certificate.SharedKeys.v28915, maskMove516), (EN.Certificate.SharedKeys.v30231,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 259), mark58, mark259, template293, [
       (EN.Certificate.SharedKeys.v28901, maskMove516), (EN.Certificate.SharedKeys.v30212,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 260), mark58, mark260, template293, [
       (EN.Certificate.SharedKeys.v28906, maskMove516), (EN.Certificate.SharedKeys.v30223,
       maskMove1259)]⟩,
     ⟨(blockIndex 58), (blockIndex 261), mark58, mark261, template293, [
       (EN.Certificate.SharedKeys.v28910, maskMove516), (EN.Certificate.SharedKeys.v30227,
       maskMove1259)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10656
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10688


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 262), mark58, mark262, template294, [
      (EN.Certificate.SharedKeys.v27990, maskMove552), (EN.Certificate.SharedKeys.v30087,
      maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 263), mark58, mark263, template294, [
       (EN.Certificate.SharedKeys.v27971, maskMove552), (EN.Certificate.SharedKeys.v30076,
       maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 264), mark58, mark264, template294, [
       (EN.Certificate.SharedKeys.v27981, maskMove552), (EN.Certificate.SharedKeys.v30097,
       maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 265), mark58, mark265, template294, [
       (EN.Certificate.SharedKeys.v27998, maskMove552), (EN.Certificate.SharedKeys.v30114,
       maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 266), mark58, mark266, template294, [
       (EN.Certificate.SharedKeys.v28016, maskMove552), (EN.Certificate.SharedKeys.v30139,
       maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 267), mark58, mark267, template294, [
       (EN.Certificate.SharedKeys.v28020, maskMove552), (EN.Certificate.SharedKeys.v30141,
       maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 268), mark58, mark268, template294, [
       (EN.Certificate.SharedKeys.v28011, maskMove552), (EN.Certificate.SharedKeys.v30121,
       maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 269), mark58, mark269, template294, [
       (EN.Certificate.SharedKeys.v28018, maskMove552), (EN.Certificate.SharedKeys.v30127,
       maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 270), mark58, mark270, template294, [
       (EN.Certificate.SharedKeys.v28019, maskMove552), (EN.Certificate.SharedKeys.v30136,
       maskMove1321)]⟩,
     ⟨(blockIndex 58), (blockIndex 271), mark58, mark271, template295, [
       (EN.Certificate.SharedKeys.v28050, maskMove554), (EN.Certificate.SharedKeys.v30178,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 272), mark58, mark272, template295, [
       (EN.Certificate.SharedKeys.v28038, maskMove555), (EN.Certificate.SharedKeys.v30167,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 273), mark58, mark273, template295, [
       (EN.Certificate.SharedKeys.v28048, maskMove555), (EN.Certificate.SharedKeys.v30188,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 274), mark58, mark274, template295, [
       (EN.Certificate.SharedKeys.v28056, maskMove555), (EN.Certificate.SharedKeys.v30205,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 275), mark58, mark275, template295, [
       (EN.Certificate.SharedKeys.v28040, maskMove554), (EN.Certificate.SharedKeys.v30155,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 276), mark58, mark276, template295, [
       (EN.Certificate.SharedKeys.v28065, maskMove555), (EN.Certificate.SharedKeys.v30230,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 277), mark58, mark277, template295, [
       (EN.Certificate.SharedKeys.v28069, maskMove555), (EN.Certificate.SharedKeys.v30232,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 278), mark58, mark278, template295, [
       (EN.Certificate.SharedKeys.v28062, maskMove555), (EN.Certificate.SharedKeys.v30212,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 279), mark58, mark279, template295, [
       (EN.Certificate.SharedKeys.v28067, maskMove555), (EN.Certificate.SharedKeys.v30218,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 280), mark58, mark280, template295, [
       (EN.Certificate.SharedKeys.v28068, maskMove555), (EN.Certificate.SharedKeys.v30227,
       maskMove1323)]⟩,
     ⟨(blockIndex 58), (blockIndex 281), mark58, mark281, template296, [
       (EN.Certificate.SharedKeys.v29511, maskMove562), (EN.Certificate.SharedKeys.v30246,
       maskMove1331)]⟩,
     ⟨(blockIndex 58), (blockIndex 282), mark58, mark282, template296, [
       (EN.Certificate.SharedKeys.v29500, maskMove562), (EN.Certificate.SharedKeys.v30246,
       maskMove1332)]⟩,
     ⟨(blockIndex 58), (blockIndex 283), mark58, mark283, template296, [
       (EN.Certificate.SharedKeys.v29521, maskMove562), (EN.Certificate.SharedKeys.v30255,
       maskMove1332)]⟩,
     ⟨(blockIndex 58), (blockIndex 284), mark58, mark284, template296, [
       (EN.Certificate.SharedKeys.v29538, maskMove562), (EN.Certificate.SharedKeys.v30260,
       maskMove1331)]⟩,
     ⟨(blockIndex 58), (blockIndex 285), mark58, mark285, template296, [
       (EN.Certificate.SharedKeys.v29563, maskMove562), (EN.Certificate.SharedKeys.v30262,
       maskMove1331)]⟩,
     ⟨(blockIndex 58), (blockIndex 286), mark58, mark286, template296, [
       (EN.Certificate.SharedKeys.v29565, maskMove562), (EN.Certificate.SharedKeys.v30263,
       maskMove1331)]⟩,
     ⟨(blockIndex 58), (blockIndex 287), mark58, mark287, template296, [
       (EN.Certificate.SharedKeys.v29551, maskMove562), (EN.Certificate.SharedKeys.v30246,
       maskMove1333)]⟩,
     ⟨(blockIndex 58), (blockIndex 288), mark58, mark288, template296, [
       (EN.Certificate.SharedKeys.v29545, maskMove562), (EN.Certificate.SharedKeys.v30246,
       maskMove1334)]⟩,
     ⟨(blockIndex 58), (blockIndex 289), mark58, mark289, template296, [
       (EN.Certificate.SharedKeys.v29556, maskMove562), (EN.Certificate.SharedKeys.v30255,
       maskMove1334)]⟩,
     ⟨(blockIndex 58), (blockIndex 290), mark58, mark290, template296, [
       (EN.Certificate.SharedKeys.v29560, maskMove562), (EN.Certificate.SharedKeys.v30260,
       maskMove1333)]⟩,
     ⟨(blockIndex 58), (blockIndex 291), mark58, mark291, template297, [
       (EN.Certificate.SharedKeys.v29602, maskMove565), (EN.Certificate.SharedKeys.v30282,
       maskMove1336)]⟩,
     ⟨(blockIndex 58), (blockIndex 292), mark58, mark292, template297, [
       (EN.Certificate.SharedKeys.v29591, maskMove565), (EN.Certificate.SharedKeys.v30282,
       maskMove1337)]⟩,
     ⟨(blockIndex 58), (blockIndex 293), mark58, mark293, template297, [
       (EN.Certificate.SharedKeys.v29612, maskMove565), (EN.Certificate.SharedKeys.v30291,
       maskMove1337)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10688
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10720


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

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 294), mark58, mark294, template297, [
      (EN.Certificate.SharedKeys.v29629, maskMove565), (EN.Certificate.SharedKeys.v30296,
      maskMove1336)]⟩,
     ⟨(blockIndex 58), (blockIndex 295), mark58, mark295, template297, [
       (EN.Certificate.SharedKeys.v29579, maskMove565), (EN.Certificate.SharedKeys.v30270,
       maskMove1336)]⟩,
     ⟨(blockIndex 58), (blockIndex 296), mark58, mark296, template297, [
       (EN.Certificate.SharedKeys.v29654, maskMove565), (EN.Certificate.SharedKeys.v30298,
       maskMove1336)]⟩,
     ⟨(blockIndex 58), (blockIndex 297), mark58, mark297, template297, [
       (EN.Certificate.SharedKeys.v29656, maskMove565), (EN.Certificate.SharedKeys.v30299,
       maskMove1336)]⟩,
     ⟨(blockIndex 58), (blockIndex 298), mark58, mark298, template297, [
       (EN.Certificate.SharedKeys.v29642, maskMove565), (EN.Certificate.SharedKeys.v30282,
       maskMove1338)]⟩,
     ⟨(blockIndex 58), (blockIndex 299), mark58, mark299, template297, [
       (EN.Certificate.SharedKeys.v29636, maskMove565), (EN.Certificate.SharedKeys.v30282,
       maskMove1339)]⟩,
     ⟨(blockIndex 58), (blockIndex 300), mark58, mark300, template297, [
       (EN.Certificate.SharedKeys.v29647, maskMove565), (EN.Certificate.SharedKeys.v30291,
       maskMove1339)]⟩,
     ⟨(blockIndex 58), (blockIndex 301), mark58, mark301, template297, [
       (EN.Certificate.SharedKeys.v29651, maskMove565), (EN.Certificate.SharedKeys.v30296,
       maskMove1338)]⟩,
     ⟨(blockIndex 59), (blockIndex 59), mark59, mark59, template271, [
       (EN.Certificate.SharedKeys.v17235, maskMove142), (EN.Certificate.SharedKeys.v22476,
       maskMove886)]⟩,
     ⟨(blockIndex 59), (blockIndex 60), mark59, mark60, template271, [
       (EN.Certificate.SharedKeys.v17234, maskMove143), (EN.Certificate.SharedKeys.v22477,
       maskMove887)]⟩,
     ⟨(blockIndex 59), (blockIndex 61), mark59, mark61, template272, [
       (EN.Certificate.SharedKeys.v18685, maskMove146), (EN.Certificate.SharedKeys.v23017,
       maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 62), mark59, mark62, template272, [
       (EN.Certificate.SharedKeys.v18687, maskMove147), (EN.Certificate.SharedKeys.v23027,
       maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 63), mark59, mark63, template272, [
       (EN.Certificate.SharedKeys.v18695, maskMove147), (EN.Certificate.SharedKeys.v23044,
       maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 64), mark59, mark64, template272, [
       (EN.Certificate.SharedKeys.v18699, maskMove146), (EN.Certificate.SharedKeys.v23051,
       maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 65), mark59, mark65, template272, [
       (EN.Certificate.SharedKeys.v18702, maskMove146), (EN.Certificate.SharedKeys.v23057,
       maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 66), mark59, mark66, template272, [
       (EN.Certificate.SharedKeys.v18707, maskMove146), (EN.Certificate.SharedKeys.v23066,
       maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 67), mark59, mark67, template272, [
       (EN.Certificate.SharedKeys.v18704, maskMove146), (EN.Certificate.SharedKeys.v23062,
       maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 68), mark59, mark68, template272, [
       (EN.Certificate.SharedKeys.v18706, maskMove147), (EN.Certificate.SharedKeys.v23067,
       maskMove889)]⟩,
     ⟨(blockIndex 59), (blockIndex 69), mark59, mark69, template273, [
       (EN.Certificate.SharedKeys.v18799, maskMove149), (EN.Certificate.SharedKeys.v23124,
       maskMove892)]⟩,
     ⟨(blockIndex 59), (blockIndex 70), mark59, mark70, template273, [
       (EN.Certificate.SharedKeys.v18801, maskMove150), (EN.Certificate.SharedKeys.v23134,
       maskMove892)]⟩,
     ⟨(blockIndex 59), (blockIndex 71), mark59, mark71, template273, [
       (EN.Certificate.SharedKeys.v18815, maskMove150), (EN.Certificate.SharedKeys.v23148,
       maskMove892)]⟩,
     ⟨(blockIndex 59), (blockIndex 72), mark59, mark72, template273, [
       (EN.Certificate.SharedKeys.v18819, maskMove149), (EN.Certificate.SharedKeys.v23153,
       maskMove892)]⟩,
     ⟨(blockIndex 59), (blockIndex 73), mark59, mark73, template273, [
       (EN.Certificate.SharedKeys.v18807, maskMove149), (EN.Certificate.SharedKeys.v23134,
       maskMove893)]⟩,
     ⟨(blockIndex 59), (blockIndex 74), mark59, mark74, template273, [
       (EN.Certificate.SharedKeys.v18822, maskMove149), (EN.Certificate.SharedKeys.v23158,
       maskMove892)]⟩,
     ⟨(blockIndex 59), (blockIndex 75), mark59, mark75, template273, [
       (EN.Certificate.SharedKeys.v18827, maskMove149), (EN.Certificate.SharedKeys.v23162,
       maskMove892)]⟩,
     ⟨(blockIndex 59), (blockIndex 76), mark59, mark76, template273, [
       (EN.Certificate.SharedKeys.v18824, maskMove149), (EN.Certificate.SharedKeys.v23158,
       maskMove893)]⟩,
     ⟨(blockIndex 59), (blockIndex 77), mark59, mark77, template273, [
       (EN.Certificate.SharedKeys.v18826, maskMove150), (EN.Certificate.SharedKeys.v23163,
       maskMove892)]⟩,
     ⟨(blockIndex 59), (blockIndex 96), mark59, mark96, template274, [
       (EN.Certificate.SharedKeys.v18370, maskMove178), (EN.Certificate.SharedKeys.v25736,
       maskMove923)]⟩,
     ⟨(blockIndex 59), (blockIndex 98), mark59, mark98, template274, [
       (EN.Certificate.SharedKeys.v18369, maskMove179), (EN.Certificate.SharedKeys.v25736,
       maskMove928)]⟩,
     ⟨(blockIndex 59), (blockIndex 99), mark59, mark99, template275, [
       (EN.Certificate.SharedKeys.v22287, maskMove181), (EN.Certificate.SharedKeys.v26323,
       maskMove932)]⟩,
     ⟨(blockIndex 59), (blockIndex 100), mark59, mark100, template275, [
       (EN.Certificate.SharedKeys.v22278, maskMove181), (EN.Certificate.SharedKeys.v26342,
       maskMove932)]⟩,
     ⟨(blockIndex 59), (blockIndex 101), mark59, mark101, template275, [
       (EN.Certificate.SharedKeys.v22295, maskMove181), (EN.Certificate.SharedKeys.v26350,
       maskMove932)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10720
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10752


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 102), mark59, mark102, template275, [
      (EN.Certificate.SharedKeys.v22308, maskMove181), (EN.Certificate.SharedKeys.v26357,
      maskMove932)]⟩,
     ⟨(blockIndex 59), (blockIndex 103), mark59, mark103, template275, [
       (EN.Certificate.SharedKeys.v22313, maskMove181), (EN.Certificate.SharedKeys.v26368,
       maskMove932)]⟩,
     ⟨(blockIndex 59), (blockIndex 104), mark59, mark104, template275, [
       (EN.Certificate.SharedKeys.v22320, maskMove181), (EN.Certificate.SharedKeys.v26372,
       maskMove932)]⟩,
     ⟨(blockIndex 59), (blockIndex 105), mark59, mark105, template275, [
       (EN.Certificate.SharedKeys.v22321, maskMove181), (EN.Certificate.SharedKeys.v26363,
       maskMove932)]⟩,
     ⟨(blockIndex 59), (blockIndex 106), mark59, mark106, template275, [
       (EN.Certificate.SharedKeys.v22322, maskMove181), (EN.Certificate.SharedKeys.v26374,
       maskMove932)]⟩,
     ⟨(blockIndex 59), (blockIndex 107), mark59, mark107, template276, [
       (EN.Certificate.SharedKeys.v22450, maskMove184), (EN.Certificate.SharedKeys.v26390,
       maskMove934)]⟩,
     ⟨(blockIndex 59), (blockIndex 108), mark59, mark108, template276, [
       (EN.Certificate.SharedKeys.v22442, maskMove184), (EN.Certificate.SharedKeys.v26402,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 109), mark59, mark109, template276, [
       (EN.Certificate.SharedKeys.v22458, maskMove184), (EN.Certificate.SharedKeys.v26408,
       maskMove934)]⟩,
     ⟨(blockIndex 59), (blockIndex 110), mark59, mark110, template276, [
       (EN.Certificate.SharedKeys.v22470, maskMove184), (EN.Certificate.SharedKeys.v26413,
       maskMove934)]⟩,
     ⟨(blockIndex 59), (blockIndex 111), mark59, mark111, template276, [
       (EN.Certificate.SharedKeys.v22459, maskMove185), (EN.Certificate.SharedKeys.v26392,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 112), mark59, mark112, template276, [
       (EN.Certificate.SharedKeys.v22474, maskMove184), (EN.Certificate.SharedKeys.v26420,
       maskMove934)]⟩,
     ⟨(blockIndex 59), (blockIndex 113), mark59, mark113, template276, [
       (EN.Certificate.SharedKeys.v22479, maskMove184), (EN.Certificate.SharedKeys.v26424,
       maskMove934)]⟩,
     ⟨(blockIndex 59), (blockIndex 114), mark59, mark114, template276, [
       (EN.Certificate.SharedKeys.v22480, maskMove184), (EN.Certificate.SharedKeys.v26417,
       maskMove934)]⟩,
     ⟨(blockIndex 59), (blockIndex 115), mark59, mark115, template276, [
       (EN.Certificate.SharedKeys.v22481, maskMove184), (EN.Certificate.SharedKeys.v26425,
       maskMove934)]⟩,
     ⟨(blockIndex 59), (blockIndex 116), mark59, mark116, template277, [
       (EN.Certificate.SharedKeys.v19168, maskMove235), (EN.Certificate.SharedKeys.v26345,
       maskMove980)]⟩,
     ⟨(blockIndex 59), (blockIndex 117), mark59, mark117, template277, [
       (EN.Certificate.SharedKeys.v19151, maskMove235), (EN.Certificate.SharedKeys.v26326,
       maskMove980)]⟩,
     ⟨(blockIndex 59), (blockIndex 118), mark59, mark118, template277, [
       (EN.Certificate.SharedKeys.v19160, maskMove235), (EN.Certificate.SharedKeys.v26336,
       maskMove980)]⟩,
     ⟨(blockIndex 59), (blockIndex 119), mark59, mark119, template277, [
       (EN.Certificate.SharedKeys.v19181, maskMove235), (EN.Certificate.SharedKeys.v26360,
       maskMove980)]⟩,
     ⟨(blockIndex 59), (blockIndex 120), mark59, mark120, template277, [
       (EN.Certificate.SharedKeys.v19186, maskMove235), (EN.Certificate.SharedKeys.v26371,
       maskMove980)]⟩,
     ⟨(blockIndex 59), (blockIndex 121), mark59, mark121, template277, [
       (EN.Certificate.SharedKeys.v19195, maskMove235), (EN.Certificate.SharedKeys.v26381,
       maskMove980)]⟩,
     ⟨(blockIndex 59), (blockIndex 122), mark59, mark122, template277, [
       (EN.Certificate.SharedKeys.v19190, maskMove235), (EN.Certificate.SharedKeys.v26366,
       maskMove980)]⟩,
     ⟨(blockIndex 59), (blockIndex 123), mark59, mark123, template277, [
       (EN.Certificate.SharedKeys.v19196, maskMove235), (EN.Certificate.SharedKeys.v26378,
       maskMove980)]⟩,
     ⟨(blockIndex 59), (blockIndex 124), mark59, mark124, template278, [
       (EN.Certificate.SharedKeys.v19315, maskMove238), (EN.Certificate.SharedKeys.v26403,
       maskMove983)]⟩,
     ⟨(blockIndex 59), (blockIndex 125), mark59, mark125, template278, [
       (EN.Certificate.SharedKeys.v19300, maskMove238), (EN.Certificate.SharedKeys.v26393,
       maskMove984)]⟩,
     ⟨(blockIndex 59), (blockIndex 126), mark59, mark126, template278, [
       (EN.Certificate.SharedKeys.v19307, maskMove238), (EN.Certificate.SharedKeys.v26403,
       maskMove984)]⟩,
     ⟨(blockIndex 59), (blockIndex 127), mark59, mark127, template278, [
       (EN.Certificate.SharedKeys.v19325, maskMove238), (EN.Certificate.SharedKeys.v26414,
       maskMove984)]⟩,
     ⟨(blockIndex 59), (blockIndex 128), mark59, mark128, template278, [
       (EN.Certificate.SharedKeys.v19316, maskMove239), (EN.Certificate.SharedKeys.v26393,
       maskMove983)]⟩,
     ⟨(blockIndex 59), (blockIndex 129), mark59, mark129, template278, [
       (EN.Certificate.SharedKeys.v19329, maskMove238), (EN.Certificate.SharedKeys.v26423,
       maskMove984)]⟩,
     ⟨(blockIndex 59), (blockIndex 130), mark59, mark130, template278, [
       (EN.Certificate.SharedKeys.v19333, maskMove238), (EN.Certificate.SharedKeys.v26427,
       maskMove984)]⟩,
     ⟨(blockIndex 59), (blockIndex 131), mark59, mark131, template278, [
       (EN.Certificate.SharedKeys.v19330, maskMove239), (EN.Certificate.SharedKeys.v26418,
       maskMove984)]⟩,
     ⟨(blockIndex 59), (blockIndex 132), mark59, mark132, template278, [
       (EN.Certificate.SharedKeys.v19334, maskMove238), (EN.Certificate.SharedKeys.v26423,
       maskMove983)]⟩,
     ⟨(blockIndex 59), (blockIndex 133), mark59, mark133, template279, [
       (EN.Certificate.SharedKeys.v23029, maskMove248), (EN.Certificate.SharedKeys.v27206,
       maskMove995)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10752
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10784


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 134), mark59, mark134, template279, [
      (EN.Certificate.SharedKeys.v23019, maskMove248), (EN.Certificate.SharedKeys.v27207,
      maskMove996)]⟩,
     ⟨(blockIndex 59), (blockIndex 135), mark59, mark135, template279, [
       (EN.Certificate.SharedKeys.v23038, maskMove248), (EN.Certificate.SharedKeys.v27217,
       maskMove996)]⟩,
     ⟨(blockIndex 59), (blockIndex 136), mark59, mark136, template279, [
       (EN.Certificate.SharedKeys.v23053, maskMove248), (EN.Certificate.SharedKeys.v27222,
       maskMove995)]⟩,
     ⟨(blockIndex 59), (blockIndex 137), mark59, mark137, template279, [
       (EN.Certificate.SharedKeys.v23059, maskMove248), (EN.Certificate.SharedKeys.v27236,
       maskMove995)]⟩,
     ⟨(blockIndex 59), (blockIndex 138), mark59, mark138, template279, [
       (EN.Certificate.SharedKeys.v23073, maskMove248), (EN.Certificate.SharedKeys.v27237,
       maskMove995)]⟩,
     ⟨(blockIndex 59), (blockIndex 139), mark59, mark139, template279, [
       (EN.Certificate.SharedKeys.v23071, maskMove248), (EN.Certificate.SharedKeys.v27228,
       maskMove995)]⟩,
     ⟨(blockIndex 59), (blockIndex 140), mark59, mark140, template279, [
       (EN.Certificate.SharedKeys.v23064, maskMove248), (EN.Certificate.SharedKeys.v27229,
       maskMove996)]⟩,
     ⟨(blockIndex 59), (blockIndex 141), mark59, mark141, template279, [
       (EN.Certificate.SharedKeys.v23074, maskMove248), (EN.Certificate.SharedKeys.v27234,
       maskMove996)]⟩,
     ⟨(blockIndex 59), (blockIndex 142), mark59, mark142, template280, [
       (EN.Certificate.SharedKeys.v23136, maskMove251), (EN.Certificate.SharedKeys.v27257,
       maskMove998)]⟩,
     ⟨(blockIndex 59), (blockIndex 143), mark59, mark143, template280, [
       (EN.Certificate.SharedKeys.v23126, maskMove251), (EN.Certificate.SharedKeys.v27258,
       maskMove999)]⟩,
     ⟨(blockIndex 59), (blockIndex 144), mark59, mark144, template280, [
       (EN.Certificate.SharedKeys.v23144, maskMove251), (EN.Certificate.SharedKeys.v27268,
       maskMove999)]⟩,
     ⟨(blockIndex 59), (blockIndex 145), mark59, mark145, template280, [
       (EN.Certificate.SharedKeys.v23155, maskMove251), (EN.Certificate.SharedKeys.v27273,
       maskMove998)]⟩,
     ⟨(blockIndex 59), (blockIndex 146), mark59, mark146, template280, [
       (EN.Certificate.SharedKeys.v23137, maskMove252), (EN.Certificate.SharedKeys.v27246,
       maskMove998)]⟩,
     ⟨(blockIndex 59), (blockIndex 147), mark59, mark147, template280, [
       (EN.Certificate.SharedKeys.v23160, maskMove251), (EN.Certificate.SharedKeys.v27287,
       maskMove998)]⟩,
     ⟨(blockIndex 59), (blockIndex 148), mark59, mark148, template280, [
       (EN.Certificate.SharedKeys.v23167, maskMove251), (EN.Certificate.SharedKeys.v27288,
       maskMove998)]⟩,
     ⟨(blockIndex 59), (blockIndex 149), mark59, mark149, template280, [
       (EN.Certificate.SharedKeys.v23166, maskMove251), (EN.Certificate.SharedKeys.v27279,
       maskMove998)]⟩,
     ⟨(blockIndex 59), (blockIndex 150), mark59, mark150, template280, [
       (EN.Certificate.SharedKeys.v23161, maskMove252), (EN.Certificate.SharedKeys.v27280,
       maskMove999)]⟩,
     ⟨(blockIndex 59), (blockIndex 151), mark59, mark151, template280, [
       (EN.Certificate.SharedKeys.v23168, maskMove251), (EN.Certificate.SharedKeys.v27285,
       maskMove999)]⟩,
     ⟨(blockIndex 59), (blockIndex 152), mark59, mark152, template281, [
       (EN.Certificate.SharedKeys.v05727, maskMove17)]⟩,
     ⟨(blockIndex 59), (blockIndex 153), mark59, mark153, template282, [
       (EN.Certificate.SharedKeys.v24522, maskMove331), (EN.Certificate.SharedKeys.v27641,
       maskMove1081)]⟩,
     ⟨(blockIndex 59), (blockIndex 154), mark59, mark154, template281, [
       (EN.Certificate.SharedKeys.v05734, maskMove18)]⟩,
     ⟨(blockIndex 59), (blockIndex 155), mark59, mark155, template282, [
       (EN.Certificate.SharedKeys.v24523, maskMove332), (EN.Certificate.SharedKeys.v27658,
       maskMove1081)]⟩,
     ⟨(blockIndex 59), (blockIndex 156), mark59, mark156, template281, [
       (EN.Certificate.SharedKeys.v05774, maskMove18)]⟩,
     ⟨(blockIndex 59), (blockIndex 157), mark59, mark157, template282, [
       (EN.Certificate.SharedKeys.v24534, maskMove332), (EN.Certificate.SharedKeys.v27671,
       maskMove1081)]⟩,
     ⟨(blockIndex 59), (blockIndex 158), mark59, mark158, template281, [
       (EN.Certificate.SharedKeys.v05791, maskMove17)]⟩,
     ⟨(blockIndex 59), (blockIndex 159), mark59, mark159, template282, [
       (EN.Certificate.SharedKeys.v24528, maskMove331), (EN.Certificate.SharedKeys.v27665,
       maskMove1081)]⟩,
     ⟨(blockIndex 59), (blockIndex 160), mark59, mark160, template281, [
       (EN.Certificate.SharedKeys.v05803, maskMove17)]⟩,
     ⟨(blockIndex 59), (blockIndex 161), mark59, mark161, template282, [
       (EN.Certificate.SharedKeys.v24537, maskMove331), (EN.Certificate.SharedKeys.v27676,
       maskMove1081)]⟩,
     ⟨(blockIndex 59), (blockIndex 162), mark59, mark162, template281, [
       (EN.Certificate.SharedKeys.v05810, maskMove17)]⟩,
     ⟨(blockIndex 59), (blockIndex 163), mark59, mark163, template282, [
       (EN.Certificate.SharedKeys.v24539, maskMove331), (EN.Certificate.SharedKeys.v27680,
       maskMove1081)]⟩,
     ⟨(blockIndex 59), (blockIndex 164), mark59, mark164, template282, [
       (EN.Certificate.SharedKeys.v24541, maskMove331), (EN.Certificate.SharedKeys.v27682,
       maskMove1081)]⟩,
     ⟨(blockIndex 59), (blockIndex 165), mark59, mark165, template283, [
       (EN.Certificate.SharedKeys.v24605, maskMove335), (EN.Certificate.SharedKeys.v27697,
       maskMove1083)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10784
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10816


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 166), mark59, mark166, template283, [
      (EN.Certificate.SharedKeys.v24606, maskMove337), (EN.Certificate.SharedKeys.v27708,
      maskMove1084)]⟩,
     ⟨(blockIndex 59), (blockIndex 167), mark59, mark167, template283, [
       (EN.Certificate.SharedKeys.v24618, maskMove337), (EN.Certificate.SharedKeys.v27715,
       maskMove1084)]⟩,
     ⟨(blockIndex 59), (blockIndex 168), mark59, mark168, template283, [
       (EN.Certificate.SharedKeys.v24612, maskMove335), (EN.Certificate.SharedKeys.v27713,
       maskMove1083)]⟩,
     ⟨(blockIndex 59), (blockIndex 169), mark59, mark169, template283, [
       (EN.Certificate.SharedKeys.v24612, maskMove336), (EN.Certificate.SharedKeys.v27699,
       maskMove1084)]⟩,
     ⟨(blockIndex 59), (blockIndex 170), mark59, mark170, template283, [
       (EN.Certificate.SharedKeys.v24621, maskMove335), (EN.Certificate.SharedKeys.v27718,
       maskMove1083)]⟩,
     ⟨(blockIndex 59), (blockIndex 171), mark59, mark171, template283, [
       (EN.Certificate.SharedKeys.v24623, maskMove335), (EN.Certificate.SharedKeys.v27722,
       maskMove1083)]⟩,
     ⟨(blockIndex 59), (blockIndex 172), mark59, mark172, template283, [
       (EN.Certificate.SharedKeys.v24625, maskMove335), (EN.Certificate.SharedKeys.v27723,
       maskMove1083)]⟩,
     ⟨(blockIndex 59), (blockIndex 173), mark59, mark173, template284, [
       (EN.Certificate.SharedKeys.v24938, maskMove350), (EN.Certificate.SharedKeys.v27972,
       maskMove1090)]⟩,
     ⟨(blockIndex 59), (blockIndex 174), mark59, mark174, template284, [
       (EN.Certificate.SharedKeys.v24947, maskMove350), (EN.Certificate.SharedKeys.v27991,
       maskMove1090)]⟩,
     ⟨(blockIndex 59), (blockIndex 175), mark59, mark175, template284, [
       (EN.Certificate.SharedKeys.v24968, maskMove350), (EN.Certificate.SharedKeys.v28006,
       maskMove1090)]⟩,
     ⟨(blockIndex 59), (blockIndex 176), mark59, mark176, template284, [
       (EN.Certificate.SharedKeys.v24955, maskMove350), (EN.Certificate.SharedKeys.v27999,
       maskMove1090)]⟩,
     ⟨(blockIndex 59), (blockIndex 177), mark59, mark177, template284, [
       (EN.Certificate.SharedKeys.v24973, maskMove350), (EN.Certificate.SharedKeys.v28017,
       maskMove1090)]⟩,
     ⟨(blockIndex 59), (blockIndex 178), mark59, mark178, template284, [
       (EN.Certificate.SharedKeys.v24980, maskMove350), (EN.Certificate.SharedKeys.v28021,
       maskMove1090)]⟩,
     ⟨(blockIndex 59), (blockIndex 179), mark59, mark179, template284, [
       (EN.Certificate.SharedKeys.v24977, maskMove350), (EN.Certificate.SharedKeys.v28012,
       maskMove1090)]⟩,
     ⟨(blockIndex 59), (blockIndex 180), mark59, mark180, template284, [
       (EN.Certificate.SharedKeys.v24982, maskMove350), (EN.Certificate.SharedKeys.v28023,
       maskMove1090)]⟩,
     ⟨(blockIndex 59), (blockIndex 181), mark59, mark181, template285, [
       (EN.Certificate.SharedKeys.v25022, maskMove352), (EN.Certificate.SharedKeys.v28039,
       maskMove1092)]⟩,
     ⟨(blockIndex 59), (blockIndex 182), mark59, mark182, template285, [
       (EN.Certificate.SharedKeys.v25031, maskMove352), (EN.Certificate.SharedKeys.v28051,
       maskMove1093)]⟩,
     ⟨(blockIndex 59), (blockIndex 183), mark59, mark183, template285, [
       (EN.Certificate.SharedKeys.v25044, maskMove352), (EN.Certificate.SharedKeys.v28059,
       maskMove1093)]⟩,
     ⟨(blockIndex 59), (blockIndex 184), mark59, mark184, template285, [
       (EN.Certificate.SharedKeys.v25039, maskMove352), (EN.Certificate.SharedKeys.v28057,
       maskMove1092)]⟩,
     ⟨(blockIndex 59), (blockIndex 185), mark59, mark185, template285, [
       (EN.Certificate.SharedKeys.v25031, maskMove353), (EN.Certificate.SharedKeys.v28041,
       maskMove1093)]⟩,
     ⟨(blockIndex 59), (blockIndex 186), mark59, mark186, template285, [
       (EN.Certificate.SharedKeys.v25048, maskMove352), (EN.Certificate.SharedKeys.v28066,
       maskMove1092)]⟩,
     ⟨(blockIndex 59), (blockIndex 187), mark59, mark187, template285, [
       (EN.Certificate.SharedKeys.v25051, maskMove352), (EN.Certificate.SharedKeys.v28070,
       maskMove1092)]⟩,
     ⟨(blockIndex 59), (blockIndex 188), mark59, mark188, template285, [
       (EN.Certificate.SharedKeys.v25048, maskMove353), (EN.Certificate.SharedKeys.v28063,
       maskMove1092)]⟩,
     ⟨(blockIndex 59), (blockIndex 189), mark59, mark189, template285, [
       (EN.Certificate.SharedKeys.v25052, maskMove353), (EN.Certificate.SharedKeys.v28071,
       maskMove1092)]⟩,
     ⟨(blockIndex 59), (blockIndex 190), mark59, mark190, template286, [
       (EN.Certificate.SharedKeys.v24948, maskMove382), (EN.Certificate.SharedKeys.v28784,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 191), mark59, mark191, template286, [
       (EN.Certificate.SharedKeys.v24939, maskMove382), (EN.Certificate.SharedKeys.v28794,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 192), mark59, mark192, template286, [
       (EN.Certificate.SharedKeys.v24963, maskMove382), (EN.Certificate.SharedKeys.v28811,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 193), mark59, mark193, template286, [
       (EN.Certificate.SharedKeys.v24956, maskMove382), (EN.Certificate.SharedKeys.v28818,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 194), mark59, mark194, template286, [
       (EN.Certificate.SharedKeys.v24974, maskMove382), (EN.Certificate.SharedKeys.v28836,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 195), mark59, mark195, template286, [
       (EN.Certificate.SharedKeys.v24983, maskMove382), (EN.Certificate.SharedKeys.v28838,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 196), mark59, mark196, template286, [
       (EN.Certificate.SharedKeys.v24978, maskMove382), (EN.Certificate.SharedKeys.v28824,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 197), mark59, mark197, template286, [
       (EN.Certificate.SharedKeys.v24984, maskMove382), (EN.Certificate.SharedKeys.v28833,
       maskMove1131)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10816
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10848


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 198), mark59, mark198, template287, [
      (EN.Certificate.SharedKeys.v25032, maskMove385), (EN.Certificate.SharedKeys.v28862,
      maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 199), mark59, mark199, template287, [
       (EN.Certificate.SharedKeys.v25023, maskMove385), (EN.Certificate.SharedKeys.v28872,
       maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 200), mark59, mark200, template287, [
       (EN.Certificate.SharedKeys.v25041, maskMove386), (EN.Certificate.SharedKeys.v28889,
       maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 201), mark59, mark201, template287, [
       (EN.Certificate.SharedKeys.v25040, maskMove385), (EN.Certificate.SharedKeys.v28896,
       maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 202), mark59, mark202, template287, [
       (EN.Certificate.SharedKeys.v25033, maskMove386), (EN.Certificate.SharedKeys.v28851,
       maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 203), mark59, mark203, template287, [
       (EN.Certificate.SharedKeys.v25049, maskMove385), (EN.Certificate.SharedKeys.v28914,
       maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 204), mark59, mark204, template287, [
       (EN.Certificate.SharedKeys.v25053, maskMove385), (EN.Certificate.SharedKeys.v28916,
       maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 205), mark59, mark205, template287, [
       (EN.Certificate.SharedKeys.v25050, maskMove386), (EN.Certificate.SharedKeys.v28902,
       maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 206), mark59, mark206, template287, [
       (EN.Certificate.SharedKeys.v25054, maskMove385), (EN.Certificate.SharedKeys.v28911,
       maskMove1133)]⟩,
     ⟨(blockIndex 59), (blockIndex 207), mark59, mark207, template288, [
       (EN.Certificate.SharedKeys.v27343, maskMove393), (EN.Certificate.SharedKeys.v29501,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 208), mark59, mark208, template288, [
       (EN.Certificate.SharedKeys.v27345, maskMove394), (EN.Certificate.SharedKeys.v29512,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 209), mark59, mark209, template288, [
       (EN.Certificate.SharedKeys.v27359, maskMove394), (EN.Certificate.SharedKeys.v29531,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 210), mark59, mark210, template288, [
       (EN.Certificate.SharedKeys.v27351, maskMove393), (EN.Certificate.SharedKeys.v29539,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 211), mark59, mark211, template288, [
       (EN.Certificate.SharedKeys.v27363, maskMove393), (EN.Certificate.SharedKeys.v29564,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 212), mark59, mark212, template288, [
       (EN.Certificate.SharedKeys.v27370, maskMove393), (EN.Certificate.SharedKeys.v29566,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 213), mark59, mark213, template288, [
       (EN.Certificate.SharedKeys.v27366, maskMove393), (EN.Certificate.SharedKeys.v29546,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 214), mark59, mark214, template288, [
       (EN.Certificate.SharedKeys.v27368, maskMove394), (EN.Certificate.SharedKeys.v29552,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 215), mark59, mark215, template288, [
       (EN.Certificate.SharedKeys.v27372, maskMove393), (EN.Certificate.SharedKeys.v29561,
       maskMove1145)]⟩,
     ⟨(blockIndex 59), (blockIndex 216), mark59, mark216, template289, [
       (EN.Certificate.SharedKeys.v27379, maskMove397), (EN.Certificate.SharedKeys.v29592,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 217), mark59, mark217, template289, [
       (EN.Certificate.SharedKeys.v27381, maskMove399), (EN.Certificate.SharedKeys.v29603,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 218), mark59, mark218, template289, [
       (EN.Certificate.SharedKeys.v27387, maskMove402), (EN.Certificate.SharedKeys.v29622,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 219), mark59, mark219, template289, [
       (EN.Certificate.SharedKeys.v27386, maskMove397), (EN.Certificate.SharedKeys.v29630,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 220), mark59, mark220, template289, [
       (EN.Certificate.SharedKeys.v27381, maskMove400), (EN.Certificate.SharedKeys.v29580,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 221), mark59, mark221, template289, [
       (EN.Certificate.SharedKeys.v27390, maskMove397), (EN.Certificate.SharedKeys.v29655,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 222), mark59, mark222, template289, [
       (EN.Certificate.SharedKeys.v27392, maskMove397), (EN.Certificate.SharedKeys.v29657,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 223), mark59, mark223, template289, [
       (EN.Certificate.SharedKeys.v27390, maskMove398), (EN.Certificate.SharedKeys.v29637,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 224), mark59, mark224, template289, [
       (EN.Certificate.SharedKeys.v27391, maskMove402), (EN.Certificate.SharedKeys.v29643,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 225), mark59, mark225, template289, [
       (EN.Certificate.SharedKeys.v27393, maskMove398), (EN.Certificate.SharedKeys.v29652,
       maskMove1148)]⟩,
     ⟨(blockIndex 59), (blockIndex 226), mark59, mark226, template290, [
       (EN.Certificate.SharedKeys.v27661, maskMove503), (EN.Certificate.SharedKeys.v29829,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 227), mark59, mark227, template290, [
       (EN.Certificate.SharedKeys.v27644, maskMove503), (EN.Certificate.SharedKeys.v29830,
       maskMove1248)]⟩,
     ⟨(blockIndex 59), (blockIndex 228), mark59, mark228, template290, [
       (EN.Certificate.SharedKeys.v27653, maskMove503), (EN.Certificate.SharedKeys.v29839,
       maskMove1248)]⟩,
     ⟨(blockIndex 59), (blockIndex 229), mark59, mark229, template290, [
       (EN.Certificate.SharedKeys.v27668, maskMove503), (EN.Certificate.SharedKeys.v29844,
       maskMove1247)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10848
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1088


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 203), mark6, mark203, template57, [
      (EN.Certificate.SharedKeys.v10090, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 204), mark6, mark204, template57, [
       (EN.Certificate.SharedKeys.v10097, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 205), mark6, mark205, template57, [
       (EN.Certificate.SharedKeys.v10104, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 206), mark6, mark206, template57, [
       (EN.Certificate.SharedKeys.v10111, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 207), mark6, mark207, template58, [
       (EN.Certificate.SharedKeys.v10417, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 208), mark6, mark208, template58, [
       (EN.Certificate.SharedKeys.v10424, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 209), mark6, mark209, template58, [
       (EN.Certificate.SharedKeys.v10438, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 210), mark6, mark210, template58, [
       (EN.Certificate.SharedKeys.v10431, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 211), mark6, mark211, template58, [
       (EN.Certificate.SharedKeys.v10452, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 212), mark6, mark212, template58, [
       (EN.Certificate.SharedKeys.v10459, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 213), mark6, mark213, template58, [
       (EN.Certificate.SharedKeys.v10445, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 214), mark6, mark214, template58, [
       (EN.Certificate.SharedKeys.v10466, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 215), mark6, mark215, template58, [
       (EN.Certificate.SharedKeys.v10473, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 216), mark6, mark216, template59, [
       (EN.Certificate.SharedKeys.v10732, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 217), mark6, mark217, template59, [
       (EN.Certificate.SharedKeys.v10744, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 218), mark6, mark218, template59, [
       (EN.Certificate.SharedKeys.v10758, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 219), mark6, mark219, template59, [
       (EN.Certificate.SharedKeys.v10751, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 220), mark6, mark220, template59, [
       (EN.Certificate.SharedKeys.v10737, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 221), mark6, mark221, template59, [
       (EN.Certificate.SharedKeys.v10772, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 222), mark6, mark222, template59, [
       (EN.Certificate.SharedKeys.v10779, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 223), mark6, mark223, template59, [
       (EN.Certificate.SharedKeys.v10765, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 224), mark6, mark224, template59, [
       (EN.Certificate.SharedKeys.v10786, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 225), mark6, mark225, template59, [
       (EN.Certificate.SharedKeys.v10793, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 262), mark6, mark262, template60, [
       (EN.Certificate.SharedKeys.v11081, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 263), mark6, mark263, template60, [
       (EN.Certificate.SharedKeys.v11088, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 265), mark6, mark265, template60, [
       (EN.Certificate.SharedKeys.v11094, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 266), mark6, mark266, template60, [
       (EN.Certificate.SharedKeys.v11114, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 268), mark6, mark268, template60, [
       (EN.Certificate.SharedKeys.v11101, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 270), mark6, mark270, template60, [
       (EN.Certificate.SharedKeys.v11107, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 271), mark6, mark271, template61, [
       (EN.Certificate.SharedKeys.v11306, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 272), mark6, mark272, template61, [
       (EN.Certificate.SharedKeys.v11313, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 274), mark6, mark274, template61, [
       (EN.Certificate.SharedKeys.v11319, maskMove70)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1088
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10880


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
    [⟨(blockIndex 59), (blockIndex 230), mark59, mark230, template290, [
      (EN.Certificate.SharedKeys.v27679, maskMove503), (EN.Certificate.SharedKeys.v29855,
      maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 231), mark59, mark231, template290, [
       (EN.Certificate.SharedKeys.v27689, maskMove503), (EN.Certificate.SharedKeys.v29856,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 232), mark59, mark232, template290, [
       (EN.Certificate.SharedKeys.v27686, maskMove503), (EN.Certificate.SharedKeys.v29850,
       maskMove1248)]⟩,
     ⟨(blockIndex 59), (blockIndex 233), mark59, mark233, template290, [
       (EN.Certificate.SharedKeys.v27688, maskMove503), (EN.Certificate.SharedKeys.v29853,
       maskMove1247)]⟩,
     ⟨(blockIndex 59), (blockIndex 234), mark59, mark234, template291, [
       (EN.Certificate.SharedKeys.v27709, maskMove505), (EN.Certificate.SharedKeys.v29875,
       maskMove1250)]⟩,
     ⟨(blockIndex 59), (blockIndex 235), mark59, mark235, template291, [
       (EN.Certificate.SharedKeys.v27700, maskMove506), (EN.Certificate.SharedKeys.v29876,
       maskMove1251)]⟩,
     ⟨(blockIndex 59), (blockIndex 236), mark59, mark236, template291, [
       (EN.Certificate.SharedKeys.v27709, maskMove506), (EN.Certificate.SharedKeys.v29885,
       maskMove1251)]⟩,
     ⟨(blockIndex 59), (blockIndex 237), mark59, mark237, template291, [
       (EN.Certificate.SharedKeys.v27716, maskMove506), (EN.Certificate.SharedKeys.v29890,
       maskMove1250)]⟩,
     ⟨(blockIndex 59), (blockIndex 238), mark59, mark238, template291, [
       (EN.Certificate.SharedKeys.v27700, maskMove505), (EN.Certificate.SharedKeys.v29865,
       maskMove1250)]⟩,
     ⟨(blockIndex 59), (blockIndex 239), mark59, mark239, template291, [
       (EN.Certificate.SharedKeys.v27721, maskMove506), (EN.Certificate.SharedKeys.v29901,
       maskMove1250)]⟩,
     ⟨(blockIndex 59), (blockIndex 240), mark59, mark240, template291, [
       (EN.Certificate.SharedKeys.v27725, maskMove506), (EN.Certificate.SharedKeys.v29902,
       maskMove1250)]⟩,
     ⟨(blockIndex 59), (blockIndex 241), mark59, mark241, template291, [
       (EN.Certificate.SharedKeys.v27721, maskMove505), (EN.Certificate.SharedKeys.v29896,
       maskMove1251)]⟩,
     ⟨(blockIndex 59), (blockIndex 242), mark59, mark242, template291, [
       (EN.Certificate.SharedKeys.v27724, maskMove505), (EN.Certificate.SharedKeys.v29899,
       maskMove1250)]⟩,
     ⟨(blockIndex 59), (blockIndex 243), mark59, mark243, template292, [
       (EN.Certificate.SharedKeys.v28795, maskMove514), (EN.Certificate.SharedKeys.v30077,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 244), mark59, mark244, template292, [
       (EN.Certificate.SharedKeys.v28785, maskMove514), (EN.Certificate.SharedKeys.v30088,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 245), mark59, mark245, template292, [
       (EN.Certificate.SharedKeys.v28804, maskMove514), (EN.Certificate.SharedKeys.v30107,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 246), mark59, mark246, template292, [
       (EN.Certificate.SharedKeys.v28819, maskMove514), (EN.Certificate.SharedKeys.v30115,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 247), mark59, mark247, template292, [
       (EN.Certificate.SharedKeys.v28837, maskMove514), (EN.Certificate.SharedKeys.v30140,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 248), mark59, mark248, template292, [
       (EN.Certificate.SharedKeys.v28840, maskMove514), (EN.Certificate.SharedKeys.v30142,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 249), mark59, mark249, template292, [
       (EN.Certificate.SharedKeys.v28825, maskMove514), (EN.Certificate.SharedKeys.v30122,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 250), mark59, mark250, template292, [
       (EN.Certificate.SharedKeys.v28830, maskMove514), (EN.Certificate.SharedKeys.v30133,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 251), mark59, mark251, template292, [
       (EN.Certificate.SharedKeys.v28834, maskMove514), (EN.Certificate.SharedKeys.v30137,
       maskMove1257)]⟩,
     ⟨(blockIndex 59), (blockIndex 252), mark59, mark252, template293, [
       (EN.Certificate.SharedKeys.v28873, maskMove516), (EN.Certificate.SharedKeys.v30168,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 253), mark59, mark253, template293, [
       (EN.Certificate.SharedKeys.v28863, maskMove516), (EN.Certificate.SharedKeys.v30179,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 254), mark59, mark254, template293, [
       (EN.Certificate.SharedKeys.v28882, maskMove516), (EN.Certificate.SharedKeys.v30198,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 255), mark59, mark255, template293, [
       (EN.Certificate.SharedKeys.v28897, maskMove516), (EN.Certificate.SharedKeys.v30206,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 256), mark59, mark256, template293, [
       (EN.Certificate.SharedKeys.v28852, maskMove516), (EN.Certificate.SharedKeys.v30156,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 257), mark59, mark257, template293, [
       (EN.Certificate.SharedKeys.v28915, maskMove516), (EN.Certificate.SharedKeys.v30231,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 258), mark59, mark258, template293, [
       (EN.Certificate.SharedKeys.v28918, maskMove516), (EN.Certificate.SharedKeys.v30233,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 259), mark59, mark259, template293, [
       (EN.Certificate.SharedKeys.v28903, maskMove516), (EN.Certificate.SharedKeys.v30213,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 260), mark59, mark260, template293, [
       (EN.Certificate.SharedKeys.v28908, maskMove516), (EN.Certificate.SharedKeys.v30224,
       maskMove1259)]⟩,
     ⟨(blockIndex 59), (blockIndex 261), mark59, mark261, template293, [
       (EN.Certificate.SharedKeys.v28912, maskMove516), (EN.Certificate.SharedKeys.v30228,
       maskMove1259)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10880
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10912


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 262), mark59, mark262, template294, [
      (EN.Certificate.SharedKeys.v27994, maskMove552), (EN.Certificate.SharedKeys.v30089,
      maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 263), mark59, mark263, template294, [
       (EN.Certificate.SharedKeys.v27975, maskMove552), (EN.Certificate.SharedKeys.v30078,
       maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 264), mark59, mark264, template294, [
       (EN.Certificate.SharedKeys.v27985, maskMove552), (EN.Certificate.SharedKeys.v30099,
       maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 265), mark59, mark265, template294, [
       (EN.Certificate.SharedKeys.v28002, maskMove552), (EN.Certificate.SharedKeys.v30116,
       maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 266), mark59, mark266, template294, [
       (EN.Certificate.SharedKeys.v28020, maskMove552), (EN.Certificate.SharedKeys.v30141,
       maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 267), mark59, mark267, template294, [
       (EN.Certificate.SharedKeys.v28030, maskMove552), (EN.Certificate.SharedKeys.v30144,
       maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 268), mark59, mark268, template294, [
       (EN.Certificate.SharedKeys.v28015, maskMove552), (EN.Certificate.SharedKeys.v30123,
       maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 269), mark59, mark269, template294, [
       (EN.Certificate.SharedKeys.v28027, maskMove552), (EN.Certificate.SharedKeys.v30129,
       maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 270), mark59, mark270, template294, [
       (EN.Certificate.SharedKeys.v28029, maskMove552), (EN.Certificate.SharedKeys.v30138,
       maskMove1321)]⟩,
     ⟨(blockIndex 59), (blockIndex 271), mark59, mark271, template295, [
       (EN.Certificate.SharedKeys.v28052, maskMove554), (EN.Certificate.SharedKeys.v30180,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 272), mark59, mark272, template295, [
       (EN.Certificate.SharedKeys.v28042, maskMove555), (EN.Certificate.SharedKeys.v30169,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 273), mark59, mark273, template295, [
       (EN.Certificate.SharedKeys.v28052, maskMove555), (EN.Certificate.SharedKeys.v30190,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 274), mark59, mark274, template295, [
       (EN.Certificate.SharedKeys.v28060, maskMove555), (EN.Certificate.SharedKeys.v30207,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 275), mark59, mark275, template295, [
       (EN.Certificate.SharedKeys.v28042, maskMove554), (EN.Certificate.SharedKeys.v30157,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 276), mark59, mark276, template295, [
       (EN.Certificate.SharedKeys.v28069, maskMove555), (EN.Certificate.SharedKeys.v30232,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 277), mark59, mark277, template295, [
       (EN.Certificate.SharedKeys.v28073, maskMove555), (EN.Certificate.SharedKeys.v30235,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 278), mark59, mark278, template295, [
       (EN.Certificate.SharedKeys.v28064, maskMove555), (EN.Certificate.SharedKeys.v30214,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 279), mark59, mark279, template295, [
       (EN.Certificate.SharedKeys.v28069, maskMove554), (EN.Certificate.SharedKeys.v30220,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 280), mark59, mark280, template295, [
       (EN.Certificate.SharedKeys.v28072, maskMove554), (EN.Certificate.SharedKeys.v30229,
       maskMove1323)]⟩,
     ⟨(blockIndex 59), (blockIndex 281), mark59, mark281, template296, [
       (EN.Certificate.SharedKeys.v29513, maskMove562), (EN.Certificate.SharedKeys.v30247,
       maskMove1331)]⟩,
     ⟨(blockIndex 59), (blockIndex 282), mark59, mark282, template296, [
       (EN.Certificate.SharedKeys.v29502, maskMove562), (EN.Certificate.SharedKeys.v30248,
       maskMove1332)]⟩,
     ⟨(blockIndex 59), (blockIndex 283), mark59, mark283, template296, [
       (EN.Certificate.SharedKeys.v29523, maskMove562), (EN.Certificate.SharedKeys.v30257,
       maskMove1332)]⟩,
     ⟨(blockIndex 59), (blockIndex 284), mark59, mark284, template296, [
       (EN.Certificate.SharedKeys.v29540, maskMove562), (EN.Certificate.SharedKeys.v30261,
       maskMove1331)]⟩,
     ⟨(blockIndex 59), (blockIndex 285), mark59, mark285, template296, [
       (EN.Certificate.SharedKeys.v29565, maskMove562), (EN.Certificate.SharedKeys.v30263,
       maskMove1331)]⟩,
     ⟨(blockIndex 59), (blockIndex 286), mark59, mark286, template296, [
       (EN.Certificate.SharedKeys.v29568, maskMove562), (EN.Certificate.SharedKeys.v30264,
       maskMove1331)]⟩,
     ⟨(blockIndex 59), (blockIndex 287), mark59, mark287, template296, [
       (EN.Certificate.SharedKeys.v29553, maskMove562), (EN.Certificate.SharedKeys.v30247,
       maskMove1333)]⟩,
     ⟨(blockIndex 59), (blockIndex 288), mark59, mark288, template296, [
       (EN.Certificate.SharedKeys.v29547, maskMove562), (EN.Certificate.SharedKeys.v30248,
       maskMove1334)]⟩,
     ⟨(blockIndex 59), (blockIndex 289), mark59, mark289, template296, [
       (EN.Certificate.SharedKeys.v29558, maskMove562), (EN.Certificate.SharedKeys.v30257,
       maskMove1334)]⟩,
     ⟨(blockIndex 59), (blockIndex 290), mark59, mark290, template296, [
       (EN.Certificate.SharedKeys.v29562, maskMove562), (EN.Certificate.SharedKeys.v30261,
       maskMove1333)]⟩,
     ⟨(blockIndex 59), (blockIndex 291), mark59, mark291, template297, [
       (EN.Certificate.SharedKeys.v29604, maskMove565), (EN.Certificate.SharedKeys.v30283,
       maskMove1336)]⟩,
     ⟨(blockIndex 59), (blockIndex 292), mark59, mark292, template297, [
       (EN.Certificate.SharedKeys.v29593, maskMove565), (EN.Certificate.SharedKeys.v30284,
       maskMove1337)]⟩,
     ⟨(blockIndex 59), (blockIndex 293), mark59, mark293, template297, [
       (EN.Certificate.SharedKeys.v29614, maskMove565), (EN.Certificate.SharedKeys.v30293,
       maskMove1337)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10912
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10944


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

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 294), mark59, mark294, template297, [
      (EN.Certificate.SharedKeys.v29631, maskMove565), (EN.Certificate.SharedKeys.v30297,
      maskMove1336)]⟩,
     ⟨(blockIndex 59), (blockIndex 295), mark59, mark295, template297, [
       (EN.Certificate.SharedKeys.v29581, maskMove565), (EN.Certificate.SharedKeys.v30271,
       maskMove1336)]⟩,
     ⟨(blockIndex 59), (blockIndex 296), mark59, mark296, template297, [
       (EN.Certificate.SharedKeys.v29656, maskMove565), (EN.Certificate.SharedKeys.v30299,
       maskMove1336)]⟩,
     ⟨(blockIndex 59), (blockIndex 297), mark59, mark297, template297, [
       (EN.Certificate.SharedKeys.v29659, maskMove565), (EN.Certificate.SharedKeys.v30300,
       maskMove1336)]⟩,
     ⟨(blockIndex 59), (blockIndex 298), mark59, mark298, template297, [
       (EN.Certificate.SharedKeys.v29644, maskMove565), (EN.Certificate.SharedKeys.v30283,
       maskMove1338)]⟩,
     ⟨(blockIndex 59), (blockIndex 299), mark59, mark299, template297, [
       (EN.Certificate.SharedKeys.v29638, maskMove565), (EN.Certificate.SharedKeys.v30284,
       maskMove1339)]⟩,
     ⟨(blockIndex 59), (blockIndex 300), mark59, mark300, template297, [
       (EN.Certificate.SharedKeys.v29649, maskMove565), (EN.Certificate.SharedKeys.v30293,
       maskMove1339)]⟩,
     ⟨(blockIndex 59), (blockIndex 301), mark59, mark301, template297, [
       (EN.Certificate.SharedKeys.v29653, maskMove565), (EN.Certificate.SharedKeys.v30297,
       maskMove1338)]⟩,
     ⟨(blockIndex 60), (blockIndex 60), mark60, mark60, template271, [
       (EN.Certificate.SharedKeys.v17233, maskMove142), (EN.Certificate.SharedKeys.v22480,
       maskMove886)]⟩,
     ⟨(blockIndex 60), (blockIndex 61), mark60, mark61, template272, [
       (EN.Certificate.SharedKeys.v18687, maskMove146), (EN.Certificate.SharedKeys.v23019,
       maskMove889)]⟩,
     ⟨(blockIndex 60), (blockIndex 62), mark60, mark62, template272, [
       (EN.Certificate.SharedKeys.v18685, maskMove147), (EN.Certificate.SharedKeys.v23029,
       maskMove889)]⟩,
     ⟨(blockIndex 60), (blockIndex 63), mark60, mark63, template272, [
       (EN.Certificate.SharedKeys.v18693, maskMove147), (EN.Certificate.SharedKeys.v23046,
       maskMove889)]⟩,
     ⟨(blockIndex 60), (blockIndex 64), mark60, mark64, template272, [
       (EN.Certificate.SharedKeys.v18699, maskMove147), (EN.Certificate.SharedKeys.v23053,
       maskMove889)]⟩,
     ⟨(blockIndex 60), (blockIndex 65), mark60, mark65, template272, [
       (EN.Certificate.SharedKeys.v18702, maskMove147), (EN.Certificate.SharedKeys.v23059,
       maskMove889)]⟩,
     ⟨(blockIndex 60), (blockIndex 66), mark60, mark66, template272, [
       (EN.Certificate.SharedKeys.v18708, maskMove146), (EN.Certificate.SharedKeys.v23068,
       maskMove889)]⟩,
     ⟨(blockIndex 60), (blockIndex 67), mark60, mark67, template272, [
       (EN.Certificate.SharedKeys.v18706, maskMove146), (EN.Certificate.SharedKeys.v23064,
       maskMove889)]⟩,
     ⟨(blockIndex 60), (blockIndex 68), mark60, mark68, template272, [
       (EN.Certificate.SharedKeys.v18704, maskMove147), (EN.Certificate.SharedKeys.v23071,
       maskMove889)]⟩,
     ⟨(blockIndex 60), (blockIndex 69), mark60, mark69, template273, [
       (EN.Certificate.SharedKeys.v18801, maskMove149), (EN.Certificate.SharedKeys.v23126,
       maskMove892)]⟩,
     ⟨(blockIndex 60), (blockIndex 70), mark60, mark70, template273, [
       (EN.Certificate.SharedKeys.v18799, maskMove150), (EN.Certificate.SharedKeys.v23136,
       maskMove892)]⟩,
     ⟨(blockIndex 60), (blockIndex 71), mark60, mark71, template273, [
       (EN.Certificate.SharedKeys.v18813, maskMove150), (EN.Certificate.SharedKeys.v23150,
       maskMove892)]⟩,
     ⟨(blockIndex 60), (blockIndex 72), mark60, mark72, template273, [
       (EN.Certificate.SharedKeys.v18819, maskMove150), (EN.Certificate.SharedKeys.v23155,
       maskMove892)]⟩,
     ⟨(blockIndex 60), (blockIndex 73), mark60, mark73, template273, [
       (EN.Certificate.SharedKeys.v18807, maskMove150), (EN.Certificate.SharedKeys.v23137,
       maskMove893)]⟩,
     ⟨(blockIndex 60), (blockIndex 74), mark60, mark74, template273, [
       (EN.Certificate.SharedKeys.v18822, maskMove150), (EN.Certificate.SharedKeys.v23160,
       maskMove892)]⟩,
     ⟨(blockIndex 60), (blockIndex 75), mark60, mark75, template273, [
       (EN.Certificate.SharedKeys.v18828, maskMove149), (EN.Certificate.SharedKeys.v23164,
       maskMove892)]⟩,
     ⟨(blockIndex 60), (blockIndex 76), mark60, mark76, template273, [
       (EN.Certificate.SharedKeys.v18826, maskMove149), (EN.Certificate.SharedKeys.v23161,
       maskMove893)]⟩,
     ⟨(blockIndex 60), (blockIndex 77), mark60, mark77, template273, [
       (EN.Certificate.SharedKeys.v18824, maskMove150), (EN.Certificate.SharedKeys.v23166,
       maskMove892)]⟩,
     ⟨(blockIndex 60), (blockIndex 98), mark60, mark98, template274, [
       (EN.Certificate.SharedKeys.v18373, maskMove178), (EN.Certificate.SharedKeys.v25737,
       maskMove930)]⟩,
     ⟨(blockIndex 60), (blockIndex 99), mark60, mark99, template275, [
       (EN.Certificate.SharedKeys.v22286, maskMove181), (EN.Certificate.SharedKeys.v26326,
       maskMove932)]⟩,
     ⟨(blockIndex 60), (blockIndex 100), mark60, mark100, template275, [
       (EN.Certificate.SharedKeys.v22277, maskMove181), (EN.Certificate.SharedKeys.v26345,
       maskMove932)]⟩,
     ⟨(blockIndex 60), (blockIndex 101), mark60, mark101, template275, [
       (EN.Certificate.SharedKeys.v22294, maskMove181), (EN.Certificate.SharedKeys.v26353,
       maskMove932)]⟩,
     ⟨(blockIndex 60), (blockIndex 102), mark60, mark102, template275, [
       (EN.Certificate.SharedKeys.v22307, maskMove181), (EN.Certificate.SharedKeys.v26360,
       maskMove932)]⟩,
     ⟨(blockIndex 60), (blockIndex 103), mark60, mark103, template275, [
       (EN.Certificate.SharedKeys.v22312, maskMove181), (EN.Certificate.SharedKeys.v26371,
       maskMove932)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10944
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives10976


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 104), mark60, mark104, template275, [
      (EN.Certificate.SharedKeys.v22317, maskMove181), (EN.Certificate.SharedKeys.v26375,
      maskMove932)]⟩,
     ⟨(blockIndex 60), (blockIndex 105), mark60, mark105, template275, [
       (EN.Certificate.SharedKeys.v22318, maskMove181), (EN.Certificate.SharedKeys.v26366,
       maskMove932)]⟩,
     ⟨(blockIndex 60), (blockIndex 106), mark60, mark106, template275, [
       (EN.Certificate.SharedKeys.v22319, maskMove181), (EN.Certificate.SharedKeys.v26380,
       maskMove932)]⟩,
     ⟨(blockIndex 60), (blockIndex 107), mark60, mark107, template276, [
       (EN.Certificate.SharedKeys.v22449, maskMove184), (EN.Certificate.SharedKeys.v26393,
       maskMove934)]⟩,
     ⟨(blockIndex 60), (blockIndex 108), mark60, mark108, template276, [
       (EN.Certificate.SharedKeys.v22441, maskMove184), (EN.Certificate.SharedKeys.v26403,
       maskMove935)]⟩,
     ⟨(blockIndex 60), (blockIndex 109), mark60, mark109, template276, [
       (EN.Certificate.SharedKeys.v22457, maskMove184), (EN.Certificate.SharedKeys.v26409,
       maskMove934)]⟩,
     ⟨(blockIndex 60), (blockIndex 110), mark60, mark110, template276, [
       (EN.Certificate.SharedKeys.v22469, maskMove184), (EN.Certificate.SharedKeys.v26414,
       maskMove934)]⟩,
     ⟨(blockIndex 60), (blockIndex 111), mark60, mark111, template276, [
       (EN.Certificate.SharedKeys.v22457, maskMove185), (EN.Certificate.SharedKeys.v26393,
       maskMove935)]⟩,
     ⟨(blockIndex 60), (blockIndex 112), mark60, mark112, template276, [
       (EN.Certificate.SharedKeys.v22473, maskMove184), (EN.Certificate.SharedKeys.v26423,
       maskMove934)]⟩,
     ⟨(blockIndex 60), (blockIndex 113), mark60, mark113, template276, [
       (EN.Certificate.SharedKeys.v22477, maskMove184), (EN.Certificate.SharedKeys.v26426,
       maskMove934)]⟩,
     ⟨(blockIndex 60), (blockIndex 114), mark60, mark114, template276, [
       (EN.Certificate.SharedKeys.v22477, maskMove185), (EN.Certificate.SharedKeys.v26418,
       maskMove934)]⟩,
     ⟨(blockIndex 60), (blockIndex 115), mark60, mark115, template276, [
       (EN.Certificate.SharedKeys.v22478, maskMove184), (EN.Certificate.SharedKeys.v26426,
       maskMove935)]⟩,
     ⟨(blockIndex 60), (blockIndex 116), mark60, mark116, template277, [
       (EN.Certificate.SharedKeys.v19167, maskMove235), (EN.Certificate.SharedKeys.v26342,
       maskMove980)]⟩,
     ⟨(blockIndex 60), (blockIndex 117), mark60, mark117, template277, [
       (EN.Certificate.SharedKeys.v19150, maskMove235), (EN.Certificate.SharedKeys.v26323,
       maskMove980)]⟩,
     ⟨(blockIndex 60), (blockIndex 118), mark60, mark118, template277, [
       (EN.Certificate.SharedKeys.v19159, maskMove235), (EN.Certificate.SharedKeys.v26333,
       maskMove980)]⟩,
     ⟨(blockIndex 60), (blockIndex 119), mark60, mark119, template277, [
       (EN.Certificate.SharedKeys.v19180, maskMove235), (EN.Certificate.SharedKeys.v26357,
       maskMove980)]⟩,
     ⟨(blockIndex 60), (blockIndex 120), mark60, mark120, template277, [
       (EN.Certificate.SharedKeys.v19185, maskMove235), (EN.Certificate.SharedKeys.v26368,
       maskMove980)]⟩,
     ⟨(blockIndex 60), (blockIndex 121), mark60, mark121, template277, [
       (EN.Certificate.SharedKeys.v19193, maskMove235), (EN.Certificate.SharedKeys.v26375,
       maskMove980)]⟩,
     ⟨(blockIndex 60), (blockIndex 122), mark60, mark122, template277, [
       (EN.Certificate.SharedKeys.v19189, maskMove235), (EN.Certificate.SharedKeys.v26363,
       maskMove980)]⟩,
     ⟨(blockIndex 60), (blockIndex 123), mark60, mark123, template277, [
       (EN.Certificate.SharedKeys.v19194, maskMove235), (EN.Certificate.SharedKeys.v26373,
       maskMove980)]⟩,
     ⟨(blockIndex 60), (blockIndex 124), mark60, mark124, template278, [
       (EN.Certificate.SharedKeys.v19314, maskMove238), (EN.Certificate.SharedKeys.v26402,
       maskMove983)]⟩,
     ⟨(blockIndex 60), (blockIndex 125), mark60, mark125, template278, [
       (EN.Certificate.SharedKeys.v19299, maskMove238), (EN.Certificate.SharedKeys.v26390,
       maskMove984)]⟩,
     ⟨(blockIndex 60), (blockIndex 126), mark60, mark126, template278, [
       (EN.Certificate.SharedKeys.v19306, maskMove238), (EN.Certificate.SharedKeys.v26400,
       maskMove984)]⟩,
     ⟨(blockIndex 60), (blockIndex 127), mark60, mark127, template278, [
       (EN.Certificate.SharedKeys.v19324, maskMove238), (EN.Certificate.SharedKeys.v26413,
       maskMove984)]⟩,
     ⟨(blockIndex 60), (blockIndex 128), mark60, mark128, template278, [
       (EN.Certificate.SharedKeys.v19314, maskMove239), (EN.Certificate.SharedKeys.v26392,
       maskMove983)]⟩,
     ⟨(blockIndex 60), (blockIndex 129), mark60, mark129, template278, [
       (EN.Certificate.SharedKeys.v19328, maskMove238), (EN.Certificate.SharedKeys.v26420,
       maskMove984)]⟩,
     ⟨(blockIndex 60), (blockIndex 130), mark60, mark130, template278, [
       (EN.Certificate.SharedKeys.v19332, maskMove238), (EN.Certificate.SharedKeys.v26426,
       maskMove984)]⟩,
     ⟨(blockIndex 60), (blockIndex 131), mark60, mark131, template278, [
       (EN.Certificate.SharedKeys.v19328, maskMove239), (EN.Certificate.SharedKeys.v26417,
       maskMove984)]⟩,
     ⟨(blockIndex 60), (blockIndex 132), mark60, mark132, template278, [
       (EN.Certificate.SharedKeys.v19332, maskMove239), (EN.Certificate.SharedKeys.v26422,
       maskMove983)]⟩,
     ⟨(blockIndex 60), (blockIndex 133), mark60, mark133, template279, [
       (EN.Certificate.SharedKeys.v23027, maskMove248), (EN.Certificate.SharedKeys.v27207,
       maskMove995)]⟩,
     ⟨(blockIndex 60), (blockIndex 134), mark60, mark134, template279, [
       (EN.Certificate.SharedKeys.v23017, maskMove248), (EN.Certificate.SharedKeys.v27206,
       maskMove996)]⟩,
     ⟨(blockIndex 60), (blockIndex 135), mark60, mark135, template279, [
       (EN.Certificate.SharedKeys.v23036, maskMove248), (EN.Certificate.SharedKeys.v27216,
       maskMove996)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives10976
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11008


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 136), mark60, mark136, template279, [
      (EN.Certificate.SharedKeys.v23051, maskMove248), (EN.Certificate.SharedKeys.v27222,
      maskMove996)]⟩,
     ⟨(blockIndex 60), (blockIndex 137), mark60, mark137, template279, [
       (EN.Certificate.SharedKeys.v23057, maskMove248), (EN.Certificate.SharedKeys.v27236,
       maskMove996)]⟩,
     ⟨(blockIndex 60), (blockIndex 138), mark60, mark138, template279, [
       (EN.Certificate.SharedKeys.v23068, maskMove248), (EN.Certificate.SharedKeys.v27238,
       maskMove995)]⟩,
     ⟨(blockIndex 60), (blockIndex 139), mark60, mark139, template279, [
       (EN.Certificate.SharedKeys.v23067, maskMove248), (EN.Certificate.SharedKeys.v27229,
       maskMove995)]⟩,
     ⟨(blockIndex 60), (blockIndex 140), mark60, mark140, template279, [
       (EN.Certificate.SharedKeys.v23062, maskMove248), (EN.Certificate.SharedKeys.v27228,
       maskMove996)]⟩,
     ⟨(blockIndex 60), (blockIndex 141), mark60, mark141, template279, [
       (EN.Certificate.SharedKeys.v23069, maskMove248), (EN.Certificate.SharedKeys.v27233,
       maskMove996)]⟩,
     ⟨(blockIndex 60), (blockIndex 142), mark60, mark142, template280, [
       (EN.Certificate.SharedKeys.v23134, maskMove251), (EN.Certificate.SharedKeys.v27258,
       maskMove998)]⟩,
     ⟨(blockIndex 60), (blockIndex 143), mark60, mark143, template280, [
       (EN.Certificate.SharedKeys.v23124, maskMove251), (EN.Certificate.SharedKeys.v27257,
       maskMove999)]⟩,
     ⟨(blockIndex 60), (blockIndex 144), mark60, mark144, template280, [
       (EN.Certificate.SharedKeys.v23142, maskMove251), (EN.Certificate.SharedKeys.v27267,
       maskMove999)]⟩,
     ⟨(blockIndex 60), (blockIndex 145), mark60, mark145, template280, [
       (EN.Certificate.SharedKeys.v23153, maskMove251), (EN.Certificate.SharedKeys.v27273,
       maskMove999)]⟩,
     ⟨(blockIndex 60), (blockIndex 146), mark60, mark146, template280, [
       (EN.Certificate.SharedKeys.v23134, maskMove252), (EN.Certificate.SharedKeys.v27246,
       maskMove999)]⟩,
     ⟨(blockIndex 60), (blockIndex 147), mark60, mark147, template280, [
       (EN.Certificate.SharedKeys.v23158, maskMove251), (EN.Certificate.SharedKeys.v27287,
       maskMove999)]⟩,
     ⟨(blockIndex 60), (blockIndex 148), mark60, mark148, template280, [
       (EN.Certificate.SharedKeys.v23164, maskMove251), (EN.Certificate.SharedKeys.v27289,
       maskMove998)]⟩,
     ⟨(blockIndex 60), (blockIndex 149), mark60, mark149, template280, [
       (EN.Certificate.SharedKeys.v23163, maskMove251), (EN.Certificate.SharedKeys.v27280,
       maskMove998)]⟩,
     ⟨(blockIndex 60), (blockIndex 150), mark60, mark150, template280, [
       (EN.Certificate.SharedKeys.v23158, maskMove252), (EN.Certificate.SharedKeys.v27279,
       maskMove999)]⟩,
     ⟨(blockIndex 60), (blockIndex 151), mark60, mark151, template280, [
       (EN.Certificate.SharedKeys.v23164, maskMove252), (EN.Certificate.SharedKeys.v27284,
       maskMove999)]⟩,
     ⟨(blockIndex 60), (blockIndex 152), mark60, mark152, template281, [
       (EN.Certificate.SharedKeys.v05734, maskMove17)]⟩,
     ⟨(blockIndex 60), (blockIndex 153), mark60, mark153, template282, [
       (EN.Certificate.SharedKeys.v24523, maskMove331), (EN.Certificate.SharedKeys.v27644,
       maskMove1081)]⟩,
     ⟨(blockIndex 60), (blockIndex 154), mark60, mark154, template281, [
       (EN.Certificate.SharedKeys.v05727, maskMove18)]⟩,
     ⟨(blockIndex 60), (blockIndex 155), mark60, mark155, template282, [
       (EN.Certificate.SharedKeys.v24522, maskMove332), (EN.Certificate.SharedKeys.v27661,
       maskMove1081)]⟩,
     ⟨(blockIndex 60), (blockIndex 156), mark60, mark156, template281, [
       (EN.Certificate.SharedKeys.v05767, maskMove18)]⟩,
     ⟨(blockIndex 60), (blockIndex 157), mark60, mark157, template282, [
       (EN.Certificate.SharedKeys.v24533, maskMove332), (EN.Certificate.SharedKeys.v27674,
       maskMove1081)]⟩,
     ⟨(blockIndex 60), (blockIndex 158), mark60, mark158, template281, [
       (EN.Certificate.SharedKeys.v05791, maskMove18)]⟩,
     ⟨(blockIndex 60), (blockIndex 159), mark60, mark159, template282, [
       (EN.Certificate.SharedKeys.v24528, maskMove332), (EN.Certificate.SharedKeys.v27668,
       maskMove1081)]⟩,
     ⟨(blockIndex 60), (blockIndex 160), mark60, mark160, template281, [
       (EN.Certificate.SharedKeys.v05803, maskMove18)]⟩,
     ⟨(blockIndex 60), (blockIndex 161), mark60, mark161, template282, [
       (EN.Certificate.SharedKeys.v24537, maskMove332), (EN.Certificate.SharedKeys.v27679,
       maskMove1081)]⟩,
     ⟨(blockIndex 60), (blockIndex 162), mark60, mark162, template281, [
       (EN.Certificate.SharedKeys.v05817, maskMove17)]⟩,
     ⟨(blockIndex 60), (blockIndex 163), mark60, mark163, template282, [
       (EN.Certificate.SharedKeys.v24540, maskMove331), (EN.Certificate.SharedKeys.v27683,
       maskMove1081)]⟩,
     ⟨(blockIndex 60), (blockIndex 164), mark60, mark164, template282, [
       (EN.Certificate.SharedKeys.v24541, maskMove332), (EN.Certificate.SharedKeys.v27688,
       maskMove1081)]⟩,
     ⟨(blockIndex 60), (blockIndex 165), mark60, mark165, template283, [
       (EN.Certificate.SharedKeys.v24606, maskMove335), (EN.Certificate.SharedKeys.v27700,
       maskMove1083)]⟩,
     ⟨(blockIndex 60), (blockIndex 166), mark60, mark166, template283, [
       (EN.Certificate.SharedKeys.v24605, maskMove337), (EN.Certificate.SharedKeys.v27709,
       maskMove1084)]⟩,
     ⟨(blockIndex 60), (blockIndex 167), mark60, mark167, template283, [
       (EN.Certificate.SharedKeys.v24617, maskMove337), (EN.Certificate.SharedKeys.v27716,
       maskMove1084)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11008
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11040


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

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
    [⟨(blockIndex 60), (blockIndex 168), mark60, mark168, template283, [
      (EN.Certificate.SharedKeys.v24612, maskMove337), (EN.Certificate.SharedKeys.v27716,
      maskMove1083)]⟩,
     ⟨(blockIndex 60), (blockIndex 169), mark60, mark169, template283, [
       (EN.Certificate.SharedKeys.v24612, maskMove338), (EN.Certificate.SharedKeys.v27700,
       maskMove1084)]⟩,
     ⟨(blockIndex 60), (blockIndex 170), mark60, mark170, template283, [
       (EN.Certificate.SharedKeys.v24621, maskMove337), (EN.Certificate.SharedKeys.v27721,
       maskMove1083)]⟩,
     ⟨(blockIndex 60), (blockIndex 171), mark60, mark171, template283, [
       (EN.Certificate.SharedKeys.v24624, maskMove335), (EN.Certificate.SharedKeys.v27724,
       maskMove1083)]⟩,
     ⟨(blockIndex 60), (blockIndex 172), mark60, mark172, template283, [
       (EN.Certificate.SharedKeys.v24625, maskMove337), (EN.Certificate.SharedKeys.v27724,
       maskMove1084)]⟩,
     ⟨(blockIndex 60), (blockIndex 173), mark60, mark173, template284, [
       (EN.Certificate.SharedKeys.v24939, maskMove350), (EN.Certificate.SharedKeys.v27975,
       maskMove1090)]⟩,
     ⟨(blockIndex 60), (blockIndex 174), mark60, mark174, template284, [
       (EN.Certificate.SharedKeys.v24948, maskMove350), (EN.Certificate.SharedKeys.v27994,
       maskMove1090)]⟩,
     ⟨(blockIndex 60), (blockIndex 175), mark60, mark175, template284, [
       (EN.Certificate.SharedKeys.v24969, maskMove350), (EN.Certificate.SharedKeys.v28009,
       maskMove1090)]⟩,
     ⟨(blockIndex 60), (blockIndex 176), mark60, mark176, template284, [
       (EN.Certificate.SharedKeys.v24956, maskMove350), (EN.Certificate.SharedKeys.v28002,
       maskMove1090)]⟩,
     ⟨(blockIndex 60), (blockIndex 177), mark60, mark177, template284, [
       (EN.Certificate.SharedKeys.v24974, maskMove350), (EN.Certificate.SharedKeys.v28020,
       maskMove1090)]⟩,
     ⟨(blockIndex 60), (blockIndex 178), mark60, mark178, template284, [
       (EN.Certificate.SharedKeys.v24981, maskMove350), (EN.Certificate.SharedKeys.v28024,
       maskMove1090)]⟩,
     ⟨(blockIndex 60), (blockIndex 179), mark60, mark179, template284, [
       (EN.Certificate.SharedKeys.v24978, maskMove350), (EN.Certificate.SharedKeys.v28015,
       maskMove1090)]⟩,
     ⟨(blockIndex 60), (blockIndex 180), mark60, mark180, template284, [
       (EN.Certificate.SharedKeys.v24984, maskMove350), (EN.Certificate.SharedKeys.v28029,
       maskMove1090)]⟩,
     ⟨(blockIndex 60), (blockIndex 181), mark60, mark181, template285, [
       (EN.Certificate.SharedKeys.v25023, maskMove352), (EN.Certificate.SharedKeys.v28042,
       maskMove1092)]⟩,
     ⟨(blockIndex 60), (blockIndex 182), mark60, mark182, template285, [
       (EN.Certificate.SharedKeys.v25032, maskMove352), (EN.Certificate.SharedKeys.v28052,
       maskMove1093)]⟩,
     ⟨(blockIndex 60), (blockIndex 183), mark60, mark183, template285, [
       (EN.Certificate.SharedKeys.v25045, maskMove352), (EN.Certificate.SharedKeys.v28060,
       maskMove1093)]⟩,
     ⟨(blockIndex 60), (blockIndex 184), mark60, mark184, template285, [
       (EN.Certificate.SharedKeys.v25040, maskMove352), (EN.Certificate.SharedKeys.v28060,
       maskMove1092)]⟩,
     ⟨(blockIndex 60), (blockIndex 185), mark60, mark185, template285, [
       (EN.Certificate.SharedKeys.v25033, maskMove353), (EN.Certificate.SharedKeys.v28042,
       maskMove1093)]⟩,
     ⟨(blockIndex 60), (blockIndex 186), mark60, mark186, template285, [
       (EN.Certificate.SharedKeys.v25049, maskMove352), (EN.Certificate.SharedKeys.v28069,
       maskMove1092)]⟩,
     ⟨(blockIndex 60), (blockIndex 187), mark60, mark187, template285, [
       (EN.Certificate.SharedKeys.v25052, maskMove352), (EN.Certificate.SharedKeys.v28072,
       maskMove1092)]⟩,
     ⟨(blockIndex 60), (blockIndex 188), mark60, mark188, template285, [
       (EN.Certificate.SharedKeys.v25050, maskMove353), (EN.Certificate.SharedKeys.v28064,
       maskMove1092)]⟩,
     ⟨(blockIndex 60), (blockIndex 189), mark60, mark189, template285, [
       (EN.Certificate.SharedKeys.v25054, maskMove352), (EN.Certificate.SharedKeys.v28072,
       maskMove1093)]⟩,
     ⟨(blockIndex 60), (blockIndex 190), mark60, mark190, template286, [
       (EN.Certificate.SharedKeys.v24947, maskMove382), (EN.Certificate.SharedKeys.v28785,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 191), mark60, mark191, template286, [
       (EN.Certificate.SharedKeys.v24938, maskMove382), (EN.Certificate.SharedKeys.v28795,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 192), mark60, mark192, template286, [
       (EN.Certificate.SharedKeys.v24962, maskMove382), (EN.Certificate.SharedKeys.v28812,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 193), mark60, mark193, template286, [
       (EN.Certificate.SharedKeys.v24955, maskMove382), (EN.Certificate.SharedKeys.v28819,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 194), mark60, mark194, template286, [
       (EN.Certificate.SharedKeys.v24973, maskMove382), (EN.Certificate.SharedKeys.v28837,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 195), mark60, mark195, template286, [
       (EN.Certificate.SharedKeys.v24981, maskMove382), (EN.Certificate.SharedKeys.v28839,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 196), mark60, mark196, template286, [
       (EN.Certificate.SharedKeys.v24977, maskMove382), (EN.Certificate.SharedKeys.v28825,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 197), mark60, mark197, template286, [
       (EN.Certificate.SharedKeys.v24982, maskMove382), (EN.Certificate.SharedKeys.v28834,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 198), mark60, mark198, template287, [
       (EN.Certificate.SharedKeys.v25031, maskMove385), (EN.Certificate.SharedKeys.v28863,
       maskMove1133)]⟩,
     ⟨(blockIndex 60), (blockIndex 199), mark60, mark199, template287, [
       (EN.Certificate.SharedKeys.v25022, maskMove385), (EN.Certificate.SharedKeys.v28873,
       maskMove1133)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11040
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11072


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 200), mark60, mark200, template287, [
      (EN.Certificate.SharedKeys.v25039, maskMove386), (EN.Certificate.SharedKeys.v28890,
      maskMove1133)]⟩,
     ⟨(blockIndex 60), (blockIndex 201), mark60, mark201, template287, [
       (EN.Certificate.SharedKeys.v25039, maskMove385), (EN.Certificate.SharedKeys.v28897,
       maskMove1133)]⟩,
     ⟨(blockIndex 60), (blockIndex 202), mark60, mark202, template287, [
       (EN.Certificate.SharedKeys.v25031, maskMove386), (EN.Certificate.SharedKeys.v28852,
       maskMove1133)]⟩,
     ⟨(blockIndex 60), (blockIndex 203), mark60, mark203, template287, [
       (EN.Certificate.SharedKeys.v25048, maskMove385), (EN.Certificate.SharedKeys.v28915,
       maskMove1133)]⟩,
     ⟨(blockIndex 60), (blockIndex 204), mark60, mark204, template287, [
       (EN.Certificate.SharedKeys.v25052, maskMove385), (EN.Certificate.SharedKeys.v28917,
       maskMove1133)]⟩,
     ⟨(blockIndex 60), (blockIndex 205), mark60, mark205, template287, [
       (EN.Certificate.SharedKeys.v25048, maskMove386), (EN.Certificate.SharedKeys.v28903,
       maskMove1133)]⟩,
     ⟨(blockIndex 60), (blockIndex 206), mark60, mark206, template287, [
       (EN.Certificate.SharedKeys.v25052, maskMove386), (EN.Certificate.SharedKeys.v28912,
       maskMove1133)]⟩,
     ⟨(blockIndex 60), (blockIndex 207), mark60, mark207, template288, [
       (EN.Certificate.SharedKeys.v27345, maskMove393), (EN.Certificate.SharedKeys.v29502,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 208), mark60, mark208, template288, [
       (EN.Certificate.SharedKeys.v27343, maskMove394), (EN.Certificate.SharedKeys.v29513,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 209), mark60, mark209, template288, [
       (EN.Certificate.SharedKeys.v27357, maskMove394), (EN.Certificate.SharedKeys.v29532,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 210), mark60, mark210, template288, [
       (EN.Certificate.SharedKeys.v27351, maskMove394), (EN.Certificate.SharedKeys.v29540,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 211), mark60, mark211, template288, [
       (EN.Certificate.SharedKeys.v27363, maskMove394), (EN.Certificate.SharedKeys.v29565,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 212), mark60, mark212, template288, [
       (EN.Certificate.SharedKeys.v27371, maskMove393), (EN.Certificate.SharedKeys.v29567,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 213), mark60, mark213, template288, [
       (EN.Certificate.SharedKeys.v27368, maskMove393), (EN.Certificate.SharedKeys.v29547,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 214), mark60, mark214, template288, [
       (EN.Certificate.SharedKeys.v27366, maskMove394), (EN.Certificate.SharedKeys.v29553,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 215), mark60, mark215, template288, [
       (EN.Certificate.SharedKeys.v27372, maskMove394), (EN.Certificate.SharedKeys.v29562,
       maskMove1145)]⟩,
     ⟨(blockIndex 60), (blockIndex 216), mark60, mark216, template289, [
       (EN.Certificate.SharedKeys.v27381, maskMove397), (EN.Certificate.SharedKeys.v29593,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 217), mark60, mark217, template289, [
       (EN.Certificate.SharedKeys.v27379, maskMove399), (EN.Certificate.SharedKeys.v29604,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 218), mark60, mark218, template289, [
       (EN.Certificate.SharedKeys.v27386, maskMove401), (EN.Certificate.SharedKeys.v29623,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 219), mark60, mark219, template289, [
       (EN.Certificate.SharedKeys.v27386, maskMove399), (EN.Certificate.SharedKeys.v29631,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 220), mark60, mark220, template289, [
       (EN.Certificate.SharedKeys.v27381, maskMove402), (EN.Certificate.SharedKeys.v29581,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 221), mark60, mark221, template289, [
       (EN.Certificate.SharedKeys.v27390, maskMove399), (EN.Certificate.SharedKeys.v29656,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 222), mark60, mark222, template289, [
       (EN.Certificate.SharedKeys.v27393, maskMove397), (EN.Certificate.SharedKeys.v29658,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 223), mark60, mark223, template289, [
       (EN.Certificate.SharedKeys.v27391, maskMove398), (EN.Certificate.SharedKeys.v29638,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 224), mark60, mark224, template289, [
       (EN.Certificate.SharedKeys.v27390, maskMove401), (EN.Certificate.SharedKeys.v29644,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 225), mark60, mark225, template289, [
       (EN.Certificate.SharedKeys.v27393, maskMove402), (EN.Certificate.SharedKeys.v29653,
       maskMove1148)]⟩,
     ⟨(blockIndex 60), (blockIndex 226), mark60, mark226, template290, [
       (EN.Certificate.SharedKeys.v27658, maskMove503), (EN.Certificate.SharedKeys.v29830,
       maskMove1247)]⟩,
     ⟨(blockIndex 60), (blockIndex 227), mark60, mark227, template290, [
       (EN.Certificate.SharedKeys.v27641, maskMove503), (EN.Certificate.SharedKeys.v29829,
       maskMove1248)]⟩,
     ⟨(blockIndex 60), (blockIndex 228), mark60, mark228, template290, [
       (EN.Certificate.SharedKeys.v27650, maskMove503), (EN.Certificate.SharedKeys.v29838,
       maskMove1248)]⟩,
     ⟨(blockIndex 60), (blockIndex 229), mark60, mark229, template290, [
       (EN.Certificate.SharedKeys.v27665, maskMove503), (EN.Certificate.SharedKeys.v29844,
       maskMove1248)]⟩,
     ⟨(blockIndex 60), (blockIndex 230), mark60, mark230, template290, [
       (EN.Certificate.SharedKeys.v27676, maskMove503), (EN.Certificate.SharedKeys.v29855,
       maskMove1248)]⟩,
     ⟨(blockIndex 60), (blockIndex 231), mark60, mark231, template290, [
       (EN.Certificate.SharedKeys.v27683, maskMove503), (EN.Certificate.SharedKeys.v29857,
       maskMove1247)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11072
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11104


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 232), mark60, mark232, template290, [
      (EN.Certificate.SharedKeys.v27681, maskMove503), (EN.Certificate.SharedKeys.v29849,
      maskMove1248)]⟩,
     ⟨(blockIndex 60), (blockIndex 233), mark60, mark233, template290, [
       (EN.Certificate.SharedKeys.v27682, maskMove503), (EN.Certificate.SharedKeys.v29853,
       maskMove1248)]⟩,
     ⟨(blockIndex 60), (blockIndex 234), mark60, mark234, template291, [
       (EN.Certificate.SharedKeys.v27708, maskMove505), (EN.Certificate.SharedKeys.v29876,
       maskMove1250)]⟩,
     ⟨(blockIndex 60), (blockIndex 235), mark60, mark235, template291, [
       (EN.Certificate.SharedKeys.v27697, maskMove506), (EN.Certificate.SharedKeys.v29875,
       maskMove1251)]⟩,
     ⟨(blockIndex 60), (blockIndex 236), mark60, mark236, template291, [
       (EN.Certificate.SharedKeys.v27706, maskMove506), (EN.Certificate.SharedKeys.v29884,
       maskMove1251)]⟩,
     ⟨(blockIndex 60), (blockIndex 237), mark60, mark237, template291, [
       (EN.Certificate.SharedKeys.v27713, maskMove506), (EN.Certificate.SharedKeys.v29890,
       maskMove1251)]⟩,
     ⟨(blockIndex 60), (blockIndex 238), mark60, mark238, template291, [
       (EN.Certificate.SharedKeys.v27699, maskMove505), (EN.Certificate.SharedKeys.v29865,
       maskMove1251)]⟩,
     ⟨(blockIndex 60), (blockIndex 239), mark60, mark239, template291, [
       (EN.Certificate.SharedKeys.v27718, maskMove506), (EN.Certificate.SharedKeys.v29901,
       maskMove1251)]⟩,
     ⟨(blockIndex 60), (blockIndex 240), mark60, mark240, template291, [
       (EN.Certificate.SharedKeys.v27724, maskMove506), (EN.Certificate.SharedKeys.v29903,
       maskMove1250)]⟩,
     ⟨(blockIndex 60), (blockIndex 241), mark60, mark241, template291, [
       (EN.Certificate.SharedKeys.v27720, maskMove505), (EN.Certificate.SharedKeys.v29895,
       maskMove1251)]⟩,
     ⟨(blockIndex 60), (blockIndex 242), mark60, mark242, template291, [
       (EN.Certificate.SharedKeys.v27723, maskMove506), (EN.Certificate.SharedKeys.v29899,
       maskMove1251)]⟩,
     ⟨(blockIndex 60), (blockIndex 243), mark60, mark243, template292, [
       (EN.Certificate.SharedKeys.v28794, maskMove514), (EN.Certificate.SharedKeys.v30078,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 244), mark60, mark244, template292, [
       (EN.Certificate.SharedKeys.v28784, maskMove514), (EN.Certificate.SharedKeys.v30089,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 245), mark60, mark245, template292, [
       (EN.Certificate.SharedKeys.v28803, maskMove514), (EN.Certificate.SharedKeys.v30108,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 246), mark60, mark246, template292, [
       (EN.Certificate.SharedKeys.v28818, maskMove514), (EN.Certificate.SharedKeys.v30116,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 247), mark60, mark247, template292, [
       (EN.Certificate.SharedKeys.v28836, maskMove514), (EN.Certificate.SharedKeys.v30141,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 248), mark60, mark248, template292, [
       (EN.Certificate.SharedKeys.v28839, maskMove514), (EN.Certificate.SharedKeys.v30143,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 249), mark60, mark249, template292, [
       (EN.Certificate.SharedKeys.v28824, maskMove514), (EN.Certificate.SharedKeys.v30123,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 250), mark60, mark250, template292, [
       (EN.Certificate.SharedKeys.v28829, maskMove514), (EN.Certificate.SharedKeys.v30134,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 251), mark60, mark251, template292, [
       (EN.Certificate.SharedKeys.v28833, maskMove514), (EN.Certificate.SharedKeys.v30138,
       maskMove1257)]⟩,
     ⟨(blockIndex 60), (blockIndex 252), mark60, mark252, template293, [
       (EN.Certificate.SharedKeys.v28872, maskMove516), (EN.Certificate.SharedKeys.v30169,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 253), mark60, mark253, template293, [
       (EN.Certificate.SharedKeys.v28862, maskMove516), (EN.Certificate.SharedKeys.v30180,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 254), mark60, mark254, template293, [
       (EN.Certificate.SharedKeys.v28881, maskMove516), (EN.Certificate.SharedKeys.v30199,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 255), mark60, mark255, template293, [
       (EN.Certificate.SharedKeys.v28896, maskMove516), (EN.Certificate.SharedKeys.v30207,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 256), mark60, mark256, template293, [
       (EN.Certificate.SharedKeys.v28851, maskMove516), (EN.Certificate.SharedKeys.v30157,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 257), mark60, mark257, template293, [
       (EN.Certificate.SharedKeys.v28914, maskMove516), (EN.Certificate.SharedKeys.v30232,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 258), mark60, mark258, template293, [
       (EN.Certificate.SharedKeys.v28917, maskMove516), (EN.Certificate.SharedKeys.v30234,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 259), mark60, mark259, template293, [
       (EN.Certificate.SharedKeys.v28902, maskMove516), (EN.Certificate.SharedKeys.v30214,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 260), mark60, mark260, template293, [
       (EN.Certificate.SharedKeys.v28907, maskMove516), (EN.Certificate.SharedKeys.v30225,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 261), mark60, mark261, template293, [
       (EN.Certificate.SharedKeys.v28911, maskMove516), (EN.Certificate.SharedKeys.v30229,
       maskMove1259)]⟩,
     ⟨(blockIndex 60), (blockIndex 262), mark60, mark262, template294, [
       (EN.Certificate.SharedKeys.v27991, maskMove552), (EN.Certificate.SharedKeys.v30088,
       maskMove1321)]⟩,
     ⟨(blockIndex 60), (blockIndex 263), mark60, mark263, template294, [
       (EN.Certificate.SharedKeys.v27972, maskMove552), (EN.Certificate.SharedKeys.v30077,
       maskMove1321)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11104
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11136


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 264), mark60, mark264, template294, [
      (EN.Certificate.SharedKeys.v27982, maskMove552), (EN.Certificate.SharedKeys.v30098,
      maskMove1321)]⟩,
     ⟨(blockIndex 60), (blockIndex 265), mark60, mark265, template294, [
       (EN.Certificate.SharedKeys.v27999, maskMove552), (EN.Certificate.SharedKeys.v30115,
       maskMove1321)]⟩,
     ⟨(blockIndex 60), (blockIndex 266), mark60, mark266, template294, [
       (EN.Certificate.SharedKeys.v28017, maskMove552), (EN.Certificate.SharedKeys.v30140,
       maskMove1321)]⟩,
     ⟨(blockIndex 60), (blockIndex 267), mark60, mark267, template294, [
       (EN.Certificate.SharedKeys.v28024, maskMove552), (EN.Certificate.SharedKeys.v30143,
       maskMove1321)]⟩,
     ⟨(blockIndex 60), (blockIndex 268), mark60, mark268, template294, [
       (EN.Certificate.SharedKeys.v28012, maskMove552), (EN.Certificate.SharedKeys.v30122,
       maskMove1321)]⟩,
     ⟨(blockIndex 60), (blockIndex 269), mark60, mark269, template294, [
       (EN.Certificate.SharedKeys.v28022, maskMove552), (EN.Certificate.SharedKeys.v30128,
       maskMove1321)]⟩,
     ⟨(blockIndex 60), (blockIndex 270), mark60, mark270, template294, [
       (EN.Certificate.SharedKeys.v28023, maskMove552), (EN.Certificate.SharedKeys.v30137,
       maskMove1321)]⟩,
     ⟨(blockIndex 60), (blockIndex 271), mark60, mark271, template295, [
       (EN.Certificate.SharedKeys.v28051, maskMove554), (EN.Certificate.SharedKeys.v30179,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 272), mark60, mark272, template295, [
       (EN.Certificate.SharedKeys.v28039, maskMove555), (EN.Certificate.SharedKeys.v30168,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 273), mark60, mark273, template295, [
       (EN.Certificate.SharedKeys.v28049, maskMove555), (EN.Certificate.SharedKeys.v30189,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 274), mark60, mark274, template295, [
       (EN.Certificate.SharedKeys.v28057, maskMove555), (EN.Certificate.SharedKeys.v30206,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 275), mark60, mark275, template295, [
       (EN.Certificate.SharedKeys.v28041, maskMove554), (EN.Certificate.SharedKeys.v30156,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 276), mark60, mark276, template295, [
       (EN.Certificate.SharedKeys.v28066, maskMove555), (EN.Certificate.SharedKeys.v30231,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 277), mark60, mark277, template295, [
       (EN.Certificate.SharedKeys.v28072, maskMove555), (EN.Certificate.SharedKeys.v30234,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 278), mark60, mark278, template295, [
       (EN.Certificate.SharedKeys.v28063, maskMove555), (EN.Certificate.SharedKeys.v30213,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 279), mark60, mark279, template295, [
       (EN.Certificate.SharedKeys.v28068, maskMove554), (EN.Certificate.SharedKeys.v30219,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 280), mark60, mark280, template295, [
       (EN.Certificate.SharedKeys.v28071, maskMove555), (EN.Certificate.SharedKeys.v30228,
       maskMove1323)]⟩,
     ⟨(blockIndex 60), (blockIndex 281), mark60, mark281, template296, [
       (EN.Certificate.SharedKeys.v29512, maskMove562), (EN.Certificate.SharedKeys.v30248,
       maskMove1331)]⟩,
     ⟨(blockIndex 60), (blockIndex 282), mark60, mark282, template296, [
       (EN.Certificate.SharedKeys.v29501, maskMove562), (EN.Certificate.SharedKeys.v30247,
       maskMove1332)]⟩,
     ⟨(blockIndex 60), (blockIndex 283), mark60, mark283, template296, [
       (EN.Certificate.SharedKeys.v29522, maskMove562), (EN.Certificate.SharedKeys.v30256,
       maskMove1332)]⟩,
     ⟨(blockIndex 60), (blockIndex 284), mark60, mark284, template296, [
       (EN.Certificate.SharedKeys.v29539, maskMove562), (EN.Certificate.SharedKeys.v30261,
       maskMove1332)]⟩,
     ⟨(blockIndex 60), (blockIndex 285), mark60, mark285, template296, [
       (EN.Certificate.SharedKeys.v29564, maskMove562), (EN.Certificate.SharedKeys.v30263,
       maskMove1332)]⟩,
     ⟨(blockIndex 60), (blockIndex 286), mark60, mark286, template296, [
       (EN.Certificate.SharedKeys.v29567, maskMove562), (EN.Certificate.SharedKeys.v30265,
       maskMove1331)]⟩,
     ⟨(blockIndex 60), (blockIndex 287), mark60, mark287, template296, [
       (EN.Certificate.SharedKeys.v29552, maskMove562), (EN.Certificate.SharedKeys.v30248,
       maskMove1333)]⟩,
     ⟨(blockIndex 60), (blockIndex 288), mark60, mark288, template296, [
       (EN.Certificate.SharedKeys.v29546, maskMove562), (EN.Certificate.SharedKeys.v30247,
       maskMove1334)]⟩,
     ⟨(blockIndex 60), (blockIndex 289), mark60, mark289, template296, [
       (EN.Certificate.SharedKeys.v29557, maskMove562), (EN.Certificate.SharedKeys.v30256,
       maskMove1334)]⟩,
     ⟨(blockIndex 60), (blockIndex 290), mark60, mark290, template296, [
       (EN.Certificate.SharedKeys.v29561, maskMove562), (EN.Certificate.SharedKeys.v30261,
       maskMove1334)]⟩,
     ⟨(blockIndex 60), (blockIndex 291), mark60, mark291, template297, [
       (EN.Certificate.SharedKeys.v29603, maskMove565), (EN.Certificate.SharedKeys.v30284,
       maskMove1336)]⟩,
     ⟨(blockIndex 60), (blockIndex 292), mark60, mark292, template297, [
       (EN.Certificate.SharedKeys.v29592, maskMove565), (EN.Certificate.SharedKeys.v30283,
       maskMove1337)]⟩,
     ⟨(blockIndex 60), (blockIndex 293), mark60, mark293, template297, [
       (EN.Certificate.SharedKeys.v29613, maskMove565), (EN.Certificate.SharedKeys.v30292,
       maskMove1337)]⟩,
     ⟨(blockIndex 60), (blockIndex 294), mark60, mark294, template297, [
       (EN.Certificate.SharedKeys.v29630, maskMove565), (EN.Certificate.SharedKeys.v30297,
       maskMove1337)]⟩,
     ⟨(blockIndex 60), (blockIndex 295), mark60, mark295, template297, [
       (EN.Certificate.SharedKeys.v29580, maskMove565), (EN.Certificate.SharedKeys.v30271,
       maskMove1337)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11136
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives11168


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

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 296), mark60, mark296, template297, [
      (EN.Certificate.SharedKeys.v29655, maskMove565), (EN.Certificate.SharedKeys.v30299,
      maskMove1337)]⟩,
     ⟨(blockIndex 60), (blockIndex 297), mark60, mark297, template297, [
       (EN.Certificate.SharedKeys.v29658, maskMove565), (EN.Certificate.SharedKeys.v30301,
       maskMove1336)]⟩,
     ⟨(blockIndex 60), (blockIndex 298), mark60, mark298, template297, [
       (EN.Certificate.SharedKeys.v29643, maskMove565), (EN.Certificate.SharedKeys.v30284,
       maskMove1338)]⟩,
     ⟨(blockIndex 60), (blockIndex 299), mark60, mark299, template297, [
       (EN.Certificate.SharedKeys.v29637, maskMove565), (EN.Certificate.SharedKeys.v30283,
       maskMove1339)]⟩,
     ⟨(blockIndex 60), (blockIndex 300), mark60, mark300, template297, [
       (EN.Certificate.SharedKeys.v29648, maskMove565), (EN.Certificate.SharedKeys.v30292,
       maskMove1339)]⟩,
     ⟨(blockIndex 60), (blockIndex 301), mark60, mark301, template297, [
       (EN.Certificate.SharedKeys.v29652, maskMove565), (EN.Certificate.SharedKeys.v30297,
       maskMove1339)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), mark61, mark61, template298, [
       (EN.Certificate.SharedKeys.v19466, maskMove151), (EN.Certificate.SharedKeys.v23280,
       maskMove894)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), mark61, mark62, template298, [
       (EN.Certificate.SharedKeys.v19467, maskMove151), (EN.Certificate.SharedKeys.v23281,
       maskMove894)]⟩,
     ⟨(blockIndex 61), (blockIndex 63), mark61, mark63, template298, [
       (EN.Certificate.SharedKeys.v19468, maskMove151), (EN.Certificate.SharedKeys.v23282,
       maskMove894)]⟩,
     ⟨(blockIndex 61), (blockIndex 64), mark61, mark64, template298, [
       (EN.Certificate.SharedKeys.v19469, maskMove151), (EN.Certificate.SharedKeys.v23283,
       maskMove894)]⟩,
     ⟨(blockIndex 61), (blockIndex 65), mark61, mark65, template298, [
       (EN.Certificate.SharedKeys.v19470, maskMove151), (EN.Certificate.SharedKeys.v23284,
       maskMove894)]⟩,
     ⟨(blockIndex 61), (blockIndex 66), mark61, mark66, template298, [
       (EN.Certificate.SharedKeys.v19472, maskMove151), (EN.Certificate.SharedKeys.v23286,
       maskMove894)]⟩,
     ⟨(blockIndex 61), (blockIndex 67), mark61, mark67, template298, [
       (EN.Certificate.SharedKeys.v19471, maskMove152), (EN.Certificate.SharedKeys.v23285,
       maskMove895)]⟩,
     ⟨(blockIndex 61), (blockIndex 68), mark61, mark68, template298, [
       (EN.Certificate.SharedKeys.v19473, maskMove152), (EN.Certificate.SharedKeys.v23287,
       maskMove895)]⟩,
     ⟨(blockIndex 61), (blockIndex 69), mark61, mark69, template299, [
       (EN.Certificate.SharedKeys.v19660, maskMove153), (EN.Certificate.SharedKeys.v23370,
       maskMove896)]⟩,
     ⟨(blockIndex 61), (blockIndex 70), mark61, mark70, template299, [
       (EN.Certificate.SharedKeys.v19661, maskMove153), (EN.Certificate.SharedKeys.v23371,
       maskMove896)]⟩,
     ⟨(blockIndex 61), (blockIndex 71), mark61, mark71, template299, [
       (EN.Certificate.SharedKeys.v19663, maskMove153), (EN.Certificate.SharedKeys.v23372,
       maskMove896)]⟩,
     ⟨(blockIndex 61), (blockIndex 72), mark61, mark72, template299, [
       (EN.Certificate.SharedKeys.v19664, maskMove153), (EN.Certificate.SharedKeys.v23373,
       maskMove896)]⟩,
     ⟨(blockIndex 61), (blockIndex 73), mark61, mark73, template299, [
       (EN.Certificate.SharedKeys.v19662, maskMove153), (EN.Certificate.SharedKeys.v23371,
       maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 74), mark61, mark74, template299, [
       (EN.Certificate.SharedKeys.v19665, maskMove153), (EN.Certificate.SharedKeys.v23374,
       maskMove896)]⟩,
     ⟨(blockIndex 61), (blockIndex 75), mark61, mark75, template299, [
       (EN.Certificate.SharedKeys.v19668, maskMove153), (EN.Certificate.SharedKeys.v23376,
       maskMove896)]⟩,
     ⟨(blockIndex 61), (blockIndex 76), mark61, mark76, template299, [
       (EN.Certificate.SharedKeys.v19666, maskMove153), (EN.Certificate.SharedKeys.v23374,
       maskMove897)]⟩,
     ⟨(blockIndex 61), (blockIndex 77), mark61, mark77, template299, [
       (EN.Certificate.SharedKeys.v19669, maskMove153), (EN.Certificate.SharedKeys.v23377,
       maskMove896)]⟩,
     ⟨(blockIndex 61), (blockIndex 99), mark61, mark99, template300, [
       (EN.Certificate.SharedKeys.v24237, maskMove186), (EN.Certificate.SharedKeys.v27014,
       maskMove937)]⟩,
     ⟨(blockIndex 61), (blockIndex 100), mark61, mark100, template300, [
       (EN.Certificate.SharedKeys.v24238, maskMove186), (EN.Certificate.SharedKeys.v27015,
       maskMove936)]⟩,
     ⟨(blockIndex 61), (blockIndex 101), mark61, mark101, template300, [
       (EN.Certificate.SharedKeys.v24238, maskMove187), (EN.Certificate.SharedKeys.v27015,
       maskMove937)]⟩,
     ⟨(blockIndex 61), (blockIndex 102), mark61, mark102, template300, [
       (EN.Certificate.SharedKeys.v24239, maskMove186), (EN.Certificate.SharedKeys.v27016,
       maskMove937)]⟩,
     ⟨(blockIndex 61), (blockIndex 103), mark61, mark103, template300, [
       (EN.Certificate.SharedKeys.v24240, maskMove186), (EN.Certificate.SharedKeys.v27018,
       maskMove936)]⟩,
     ⟨(blockIndex 61), (blockIndex 104), mark61, mark104, template300, [
       (EN.Certificate.SharedKeys.v24240, maskMove187), (EN.Certificate.SharedKeys.v27018,
       maskMove937)]⟩,
     ⟨(blockIndex 61), (blockIndex 105), mark61, mark105, template300, [
       (EN.Certificate.SharedKeys.v24241, maskMove186), (EN.Certificate.SharedKeys.v27017,
       maskMove936)]⟩,
     ⟨(blockIndex 61), (blockIndex 106), mark61, mark106, template300, [
       (EN.Certificate.SharedKeys.v24242, maskMove187), (EN.Certificate.SharedKeys.v27020,
       maskMove936)]⟩,
     ⟨(blockIndex 61), (blockIndex 107), mark61, mark107, template301, [
       (EN.Certificate.SharedKeys.v24364, maskMove188), (EN.Certificate.SharedKeys.v27118,
       maskMove938)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives11168
end
end
end
end
