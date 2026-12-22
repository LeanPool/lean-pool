/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block339.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P044

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock339.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0000


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v02028, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v02049, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 2), mark0, mark2, template0, [
       (EN.Certificate.SharedKeys.v02065, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), mark0, mark3, template0, [
       (EN.Certificate.SharedKeys.v02086, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), mark0, mark4, template0, [
       (EN.Certificate.SharedKeys.v02107, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), mark0, mark5, template0, [
       (EN.Certificate.SharedKeys.v02128, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), mark0, mark6, template1, [
       (EN.Certificate.SharedKeys.v02043, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), mark0, mark7, template2, [
       (EN.Certificate.SharedKeys.v04560, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), mark0, mark8, template1, [
       (EN.Certificate.SharedKeys.v02060, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), mark0, mark9, template2, [
       (EN.Certificate.SharedKeys.v04566, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), mark0, mark10, template1, [
       (EN.Certificate.SharedKeys.v02080, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 11), mark0, mark11, template2, [
       (EN.Certificate.SharedKeys.v04571, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), mark0, mark12, template2, [
       (EN.Certificate.SharedKeys.v04571, maskMove3)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), mark0, mark13, template1, [
       (EN.Certificate.SharedKeys.v02101, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), mark0, mark14, template2, [
       (EN.Certificate.SharedKeys.v04578, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), mark0, mark15, template1, [
       (EN.Certificate.SharedKeys.v02122, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), mark0, mark16, template2, [
       (EN.Certificate.SharedKeys.v04584, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), mark0, mark17, template1, [
       (EN.Certificate.SharedKeys.v02143, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), mark0, mark18, template2, [
       (EN.Certificate.SharedKeys.v04590, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), mark0, mark19, template3, [
       (EN.Certificate.SharedKeys.v02038, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), mark0, mark20, template4, [
       (EN.Certificate.SharedKeys.v05213, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), mark0, mark21, template3, [
       (EN.Certificate.SharedKeys.v02055, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), mark0, mark22, template4, [
       (EN.Certificate.SharedKeys.v05241, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 23), mark0, mark23, template3, [
       (EN.Certificate.SharedKeys.v02075, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 24), mark0, mark24, template4, [
       (EN.Certificate.SharedKeys.v05248, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), mark0, mark25, template3, [
       (EN.Certificate.SharedKeys.v02096, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), mark0, mark26, template4, [
       (EN.Certificate.SharedKeys.v05220, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), mark0, mark27, template3, [
       (EN.Certificate.SharedKeys.v02117, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), mark0, mark28, template4, [
       (EN.Certificate.SharedKeys.v05227, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), mark0, mark29, template4, [
       (EN.Certificate.SharedKeys.v05234, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), mark0, mark30, template3, [
       (EN.Certificate.SharedKeys.v02138, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), mark0, mark31, template4, [
       (EN.Certificate.SharedKeys.v05255, maskMove6)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end Representatives0000

namespace Representatives0032


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 32), mark0, mark32, template5, [
      (EN.Certificate.SharedKeys.v06403, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), mark0, mark33, template5, [
       (EN.Certificate.SharedKeys.v06410, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), mark0, mark34, template5, [
       (EN.Certificate.SharedKeys.v06424, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), mark0, mark35, template5, [
       (EN.Certificate.SharedKeys.v06417, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), mark0, mark36, template5, [
       (EN.Certificate.SharedKeys.v06431, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), mark0, mark37, template5, [
       (EN.Certificate.SharedKeys.v06438, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 38), mark0, mark38, template5, [
       (EN.Certificate.SharedKeys.v06445, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), mark0, mark39, template5, [
       (EN.Certificate.SharedKeys.v06452, maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), mark0, mark40, template6, [
       (EN.Certificate.SharedKeys.v02034, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template7, [
       (EN.Certificate.SharedKeys.v05367, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), mark0, mark42, template6, [
       (EN.Certificate.SharedKeys.v02055, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), mark0, mark43, template7, [
       (EN.Certificate.SharedKeys.v05241, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), mark0, mark44, template6, [
       (EN.Certificate.SharedKeys.v02071, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), mark0, mark45, template7, [
       (EN.Certificate.SharedKeys.v05374, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template6, [
       (EN.Certificate.SharedKeys.v02092, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template7, [
       (EN.Certificate.SharedKeys.v05283, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), mark0, mark48, template6, [
       (EN.Certificate.SharedKeys.v02113, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), mark0, mark49, template7, [
       (EN.Certificate.SharedKeys.v05381, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), mark0, mark50, template6, [
       (EN.Certificate.SharedKeys.v02134, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), mark0, mark51, template7, [
       (EN.Certificate.SharedKeys.v05318, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), mark0, mark52, template7, [
       (EN.Certificate.SharedKeys.v05346, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), mark0, mark53, template8, [
       (EN.Certificate.SharedKeys.v06459, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), mark0, mark54, template8, [
       (EN.Certificate.SharedKeys.v06410, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), mark0, mark55, template8, [
       (EN.Certificate.SharedKeys.v06473, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), mark0, mark56, template8, [
       (EN.Certificate.SharedKeys.v06466, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), mark0, mark57, template8, [
       (EN.Certificate.SharedKeys.v06480, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), mark0, mark58, template8, [
       (EN.Certificate.SharedKeys.v06501, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), mark0, mark59, template8, [
       (EN.Certificate.SharedKeys.v06487, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), mark0, mark60, template8, [
       (EN.Certificate.SharedKeys.v06494, maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), mark0, mark61, template9, [
       (EN.Certificate.SharedKeys.v07497, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), mark0, mark62, template9, [
       (EN.Certificate.SharedKeys.v07510, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), mark0, mark63, template9, [
       (EN.Certificate.SharedKeys.v07522, maskMove10)]⟩] (by checked_rfl)

end Representatives0032

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0064


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 64), mark0, mark64, template9, [
      (EN.Certificate.SharedKeys.v07479, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), mark0, mark65, template9, [
       (EN.Certificate.SharedKeys.v07503, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), mark0, mark66, template9, [
       (EN.Certificate.SharedKeys.v07503, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), mark0, mark67, template9, [
       (EN.Certificate.SharedKeys.v07515, maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), mark0, mark68, template9, [
       (EN.Certificate.SharedKeys.v07515, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), mark0, mark69, template10, [
       (EN.Certificate.SharedKeys.v08908, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), mark0, mark70, template10, [
       (EN.Certificate.SharedKeys.v08915, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), mark0, mark71, template10, [
       (EN.Certificate.SharedKeys.v08928, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), mark0, mark72, template10, [
       (EN.Certificate.SharedKeys.v08921, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), mark0, mark73, template10, [
       (EN.Certificate.SharedKeys.v08935, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), mark0, mark74, template10, [
       (EN.Certificate.SharedKeys.v08949, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 75), mark0, mark75, template10, [
       (EN.Certificate.SharedKeys.v08942, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), mark0, mark76, template10, [
       (EN.Certificate.SharedKeys.v08963, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), mark0, mark77, template10, [
       (EN.Certificate.SharedKeys.v08956, maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 78), mark0, mark78, template11, [
       (EN.Certificate.SharedKeys.v02031, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), mark0, mark79, template12, [
       (EN.Certificate.SharedKeys.v05821, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), mark0, mark80, template11, [
       (EN.Certificate.SharedKeys.v02052, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 81), mark0, mark81, template12, [
       (EN.Certificate.SharedKeys.v05828, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 82), mark0, mark82, template11, [
       (EN.Certificate.SharedKeys.v02068, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), mark0, mark83, template12, [
       (EN.Certificate.SharedKeys.v05834, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 84), mark0, mark84, template11, [
       (EN.Certificate.SharedKeys.v02089, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 85), mark0, mark85, template12, [
       (EN.Certificate.SharedKeys.v05857, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 86), mark0, mark86, template11, [
       (EN.Certificate.SharedKeys.v02110, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 87), mark0, mark87, template12, [
       (EN.Certificate.SharedKeys.v05841, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), mark0, mark88, template11, [
       (EN.Certificate.SharedKeys.v02131, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 89), mark0, mark89, template12, [
       (EN.Certificate.SharedKeys.v05846, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 90), mark0, mark90, template12, [
       (EN.Certificate.SharedKeys.v05850, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 91), mark0, mark91, template13, [
       (EN.Certificate.SharedKeys.v06655, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 92), mark0, mark92, template13, [
       (EN.Certificate.SharedKeys.v06662, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 93), mark0, mark93, template13, [
       (EN.Certificate.SharedKeys.v06675, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 94), mark0, mark94, template13, [
       (EN.Certificate.SharedKeys.v06668, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 95), mark0, mark95, template13, [
       (EN.Certificate.SharedKeys.v06703, maskMove20)]⟩] (by checked_rfl)

end Representatives0064

namespace Representatives0096


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 96), mark0, mark96, template13, [
      (EN.Certificate.SharedKeys.v06682, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 97), mark0, mark97, template13, [
       (EN.Certificate.SharedKeys.v06689, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 98), mark0, mark98, template13, [
       (EN.Certificate.SharedKeys.v06696, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 99), mark0, mark99, template14, [
       (EN.Certificate.SharedKeys.v08656, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 100), mark0, mark100, template14, [
       (EN.Certificate.SharedKeys.v08663, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 101), mark0, mark101, template14, [
       (EN.Certificate.SharedKeys.v08670, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 102), mark0, mark102, template14, [
       (EN.Certificate.SharedKeys.v08684, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 103), mark0, mark103, template14, [
       (EN.Certificate.SharedKeys.v08677, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 104), mark0, mark104, template14, [
       (EN.Certificate.SharedKeys.v08691, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 105), mark0, mark105, template14, [
       (EN.Certificate.SharedKeys.v08698, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 106), mark0, mark106, template14, [
       (EN.Certificate.SharedKeys.v08705, maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 107), mark0, mark107, template15, [
       (EN.Certificate.SharedKeys.v09178, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 108), mark0, mark108, template15, [
       (EN.Certificate.SharedKeys.v09184, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 109), mark0, mark109, template15, [
       (EN.Certificate.SharedKeys.v09191, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 110), mark0, mark110, template15, [
       (EN.Certificate.SharedKeys.v09184, maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 111), mark0, mark111, template15, [
       (EN.Certificate.SharedKeys.v09203, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 112), mark0, mark112, template15, [
       (EN.Certificate.SharedKeys.v09197, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 113), mark0, mark113, template15, [
       (EN.Certificate.SharedKeys.v09203, maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 114), mark0, mark114, template15, [
       (EN.Certificate.SharedKeys.v09210, maskMove23)]⟩,
     ⟨(blockIndex 0), (blockIndex 115), mark0, mark115, template15, [
       (EN.Certificate.SharedKeys.v09210, maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), mark0, mark116, template16, [
       (EN.Certificate.SharedKeys.v08712, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), mark0, mark117, template16, [
       (EN.Certificate.SharedKeys.v08663, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 118), mark0, mark118, template16, [
       (EN.Certificate.SharedKeys.v08719, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), mark0, mark119, template16, [
       (EN.Certificate.SharedKeys.v08733, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 120), mark0, mark120, template16, [
       (EN.Certificate.SharedKeys.v08747, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), mark0, mark121, template16, [
       (EN.Certificate.SharedKeys.v08726, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), mark0, mark122, template16, [
       (EN.Certificate.SharedKeys.v08740, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 123), mark0, mark123, template16, [
       (EN.Certificate.SharedKeys.v08754, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), mark0, mark124, template17, [
       (EN.Certificate.SharedKeys.v09217, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), mark0, mark125, template17, [
       (EN.Certificate.SharedKeys.v09184, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 126), mark0, mark126, template17, [
       (EN.Certificate.SharedKeys.v09230, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), mark0, mark127, template17, [
       (EN.Certificate.SharedKeys.v09224, maskMove26)]⟩] (by checked_rfl)

end Representatives0096

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0128


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 128), mark0, mark128, template17, [
      (EN.Certificate.SharedKeys.v09244, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), mark0, mark129, template17, [
       (EN.Certificate.SharedKeys.v09258, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), mark0, mark130, template17, [
       (EN.Certificate.SharedKeys.v09237, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), mark0, mark131, template17, [
       (EN.Certificate.SharedKeys.v09251, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 132), mark0, mark132, template17, [
       (EN.Certificate.SharedKeys.v09265, maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 133), mark0, mark133, template18, [
       (EN.Certificate.SharedKeys.v12019, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 134), mark0, mark134, template18, [
       (EN.Certificate.SharedKeys.v12025, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 135), mark0, mark135, template18, [
       (EN.Certificate.SharedKeys.v12030, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 136), mark0, mark136, template18, [
       (EN.Certificate.SharedKeys.v12036, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 137), mark0, mark137, template18, [
       (EN.Certificate.SharedKeys.v12042, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 138), mark0, mark138, template18, [
       (EN.Certificate.SharedKeys.v12042, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 139), mark0, mark139, template18, [
       (EN.Certificate.SharedKeys.v12049, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 140), mark0, mark140, template18, [
       (EN.Certificate.SharedKeys.v12049, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 141), mark0, mark141, template18, [
       (EN.Certificate.SharedKeys.v12056, maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), mark0, mark142, template19, [
       (EN.Certificate.SharedKeys.v12137, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 143), mark0, mark143, template19, [
       (EN.Certificate.SharedKeys.v12143, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 144), mark0, mark144, template19, [
       (EN.Certificate.SharedKeys.v12149, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), mark0, mark145, template19, [
       (EN.Certificate.SharedKeys.v12143, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 146), mark0, mark146, template19, [
       (EN.Certificate.SharedKeys.v12155, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 147), mark0, mark147, template19, [
       (EN.Certificate.SharedKeys.v12162, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 148), mark0, mark148, template19, [
       (EN.Certificate.SharedKeys.v12155, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), mark0, mark149, template19, [
       (EN.Certificate.SharedKeys.v12174, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 150), mark0, mark150, template19, [
       (EN.Certificate.SharedKeys.v12168, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 151), mark0, mark151, template19, [
       (EN.Certificate.SharedKeys.v12174, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 152), mark0, mark152, template20, [
       (EN.Certificate.SharedKeys.v02029, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 153), mark0, mark153, template21, [
       (EN.Certificate.SharedKeys.v08616, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 154), mark0, mark154, template20, [
       (EN.Certificate.SharedKeys.v02050, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 155), mark0, mark155, template21, [
       (EN.Certificate.SharedKeys.v08630, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 156), mark0, mark156, template20, [
       (EN.Certificate.SharedKeys.v02066, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 157), mark0, mark157, template21, [
       (EN.Certificate.SharedKeys.v08556, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 158), mark0, mark158, template20, [
       (EN.Certificate.SharedKeys.v02087, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 159), mark0, mark159, template21, [
       (EN.Certificate.SharedKeys.v08602, maskMove38)]⟩] (by checked_rfl)

end Representatives0128

namespace Representatives0160


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 160), mark0, mark160, template20, [
      (EN.Certificate.SharedKeys.v02108, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 161), mark0, mark161, template21, [
       (EN.Certificate.SharedKeys.v08623, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 162), mark0, mark162, template20, [
       (EN.Certificate.SharedKeys.v02129, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 163), mark0, mark163, template21, [
       (EN.Certificate.SharedKeys.v08636, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 164), mark0, mark164, template21, [
       (EN.Certificate.SharedKeys.v08582, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 165), mark0, mark165, template22, [
       (EN.Certificate.SharedKeys.v12372, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 166), mark0, mark166, template22, [
       (EN.Certificate.SharedKeys.v12378, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 167), mark0, mark167, template22, [
       (EN.Certificate.SharedKeys.v12341, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 168), mark0, mark168, template22, [
       (EN.Certificate.SharedKeys.v12341, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 169), mark0, mark169, template22, [
       (EN.Certificate.SharedKeys.v12389, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 170), mark0, mark170, template22, [
       (EN.Certificate.SharedKeys.v12395, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 171), mark0, mark171, template22, [
       (EN.Certificate.SharedKeys.v12401, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 172), mark0, mark172, template22, [
       (EN.Certificate.SharedKeys.v12383, maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 173), mark0, mark173, template23, [
       (EN.Certificate.SharedKeys.v09855, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 174), mark0, mark174, template23, [
       (EN.Certificate.SharedKeys.v09876, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 175), mark0, mark175, template23, [
       (EN.Certificate.SharedKeys.v09890, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 176), mark0, mark176, template23, [
       (EN.Certificate.SharedKeys.v09806, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 177), mark0, mark177, template23, [
       (EN.Certificate.SharedKeys.v09869, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 178), mark0, mark178, template23, [
       (EN.Certificate.SharedKeys.v09862, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 179), mark0, mark179, template23, [
       (EN.Certificate.SharedKeys.v09883, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 180), mark0, mark180, template23, [
       (EN.Certificate.SharedKeys.v09897, maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 181), mark0, mark181, template24, [
       (EN.Certificate.SharedKeys.v12646, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 182), mark0, mark182, template24, [
       (EN.Certificate.SharedKeys.v12650, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 183), mark0, mark183, template24, [
       (EN.Certificate.SharedKeys.v12657, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 184), mark0, mark184, template24, [
       (EN.Certificate.SharedKeys.v12593, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 185), mark0, mark185, template24, [
       (EN.Certificate.SharedKeys.v12593, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 186), mark0, mark186, template24, [
       (EN.Certificate.SharedKeys.v12657, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 187), mark0, mark187, template24, [
       (EN.Certificate.SharedKeys.v12650, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 188), mark0, mark188, template24, [
       (EN.Certificate.SharedKeys.v12664, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 189), mark0, mark189, template24, [
       (EN.Certificate.SharedKeys.v12664, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 190), mark0, mark190, template25, [
       (EN.Certificate.SharedKeys.v09981, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 191), mark0, mark191, template25, [
       (EN.Certificate.SharedKeys.v09876, maskMove47)]⟩] (by checked_rfl)

end Representatives0160

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0192


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 192), mark0, mark192, template25, [
      (EN.Certificate.SharedKeys.v09995, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 193), mark0, mark193, template25, [
       (EN.Certificate.SharedKeys.v09827, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 194), mark0, mark194, template25, [
       (EN.Certificate.SharedKeys.v09988, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 195), mark0, mark195, template25, [
       (EN.Certificate.SharedKeys.v09953, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 196), mark0, mark196, template25, [
       (EN.Certificate.SharedKeys.v09918, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 197), mark0, mark197, template25, [
       (EN.Certificate.SharedKeys.v10002, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 198), mark0, mark198, template26, [
       (EN.Certificate.SharedKeys.v12671, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 199), mark0, mark199, template26, [
       (EN.Certificate.SharedKeys.v12650, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 200), mark0, mark200, template26, [
       (EN.Certificate.SharedKeys.v12678, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 201), mark0, mark201, template26, [
       (EN.Certificate.SharedKeys.v12600, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 202), mark0, mark202, template26, [
       (EN.Certificate.SharedKeys.v12614, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 203), mark0, mark203, template26, [
       (EN.Certificate.SharedKeys.v12703, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 204), mark0, mark204, template26, [
       (EN.Certificate.SharedKeys.v12696, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 205), mark0, mark205, template26, [
       (EN.Certificate.SharedKeys.v12685, maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 206), mark0, mark206, template26, [
       (EN.Certificate.SharedKeys.v12689, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 207), mark0, mark207, template27, [
       (EN.Certificate.SharedKeys.v10995, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 208), mark0, mark208, template27, [
       (EN.Certificate.SharedKeys.v11015, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 209), mark0, mark209, template27, [
       (EN.Certificate.SharedKeys.v11033, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 210), mark0, mark210, template27, [
       (EN.Certificate.SharedKeys.v10976, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 211), mark0, mark211, template27, [
       (EN.Certificate.SharedKeys.v11008, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 212), mark0, mark212, template27, [
       (EN.Certificate.SharedKeys.v11002, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 213), mark0, mark213, template27, [
       (EN.Certificate.SharedKeys.v11026, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 214), mark0, mark214, template27, [
       (EN.Certificate.SharedKeys.v11021, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 215), mark0, mark215, template27, [
       (EN.Certificate.SharedKeys.v11040, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 216), mark0, mark216, template28, [
       (EN.Certificate.SharedKeys.v13416, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 217), mark0, mark217, template28, [
       (EN.Certificate.SharedKeys.v13420, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 218), mark0, mark218, template28, [
       (EN.Certificate.SharedKeys.v13426, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 219), mark0, mark219, template28, [
       (EN.Certificate.SharedKeys.v13394, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 220), mark0, mark220, template28, [
       (EN.Certificate.SharedKeys.v13394, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 221), mark0, mark221, template28, [
       (EN.Certificate.SharedKeys.v13426, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 222), mark0, mark222, template28, [
       (EN.Certificate.SharedKeys.v13420, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 223), mark0, mark223, template28, [
       (EN.Certificate.SharedKeys.v13436, maskMove58)]⟩] (by checked_rfl)

end Representatives0192

namespace Representatives0224


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 224), mark0, mark224, template28, [
      (EN.Certificate.SharedKeys.v13433, maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 225), mark0, mark225, template28, [
       (EN.Certificate.SharedKeys.v13436, maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 226), mark0, mark226, template29, [
       (EN.Certificate.SharedKeys.v12746, maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 227), mark0, mark227, template29, [
       (EN.Certificate.SharedKeys.v12753, maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 228), mark0, mark228, template29, [
       (EN.Certificate.SharedKeys.v12759, maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 229), mark0, mark229, template29, [
       (EN.Certificate.SharedKeys.v12789, maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 230), mark0, mark230, template29, [
       (EN.Certificate.SharedKeys.v12780, maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 231), mark0, mark231, template29, [
       (EN.Certificate.SharedKeys.v12785, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 232), mark0, mark232, template29, [
       (EN.Certificate.SharedKeys.v12766, maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 233), mark0, mark233, template29, [
       (EN.Certificate.SharedKeys.v12773, maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 234), mark0, mark234, template30, [
       (EN.Certificate.SharedKeys.v12874, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 235), mark0, mark235, template30, [
       (EN.Certificate.SharedKeys.v12881, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 236), mark0, mark236, template30, [
       (EN.Certificate.SharedKeys.v12887, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 237), mark0, mark237, template30, [
       (EN.Certificate.SharedKeys.v12836, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 238), mark0, mark238, template30, [
       (EN.Certificate.SharedKeys.v12922, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 239), mark0, mark239, template30, [
       (EN.Certificate.SharedKeys.v12908, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 240), mark0, mark240, template30, [
       (EN.Certificate.SharedKeys.v12915, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 241), mark0, mark241, template30, [
       (EN.Certificate.SharedKeys.v12894, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 242), mark0, mark242, template30, [
       (EN.Certificate.SharedKeys.v12901, maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 243), mark0, mark243, template31, [
       (EN.Certificate.SharedKeys.v13458, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 244), mark0, mark244, template31, [
       (EN.Certificate.SharedKeys.v13465, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 245), mark0, mark245, template31, [
       (EN.Certificate.SharedKeys.v13472, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 246), mark0, mark246, template31, [
       (EN.Certificate.SharedKeys.v13505, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 247), mark0, mark247, template31, [
       (EN.Certificate.SharedKeys.v13498, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 248), mark0, mark248, template31, [
       (EN.Certificate.SharedKeys.v13479, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 249), mark0, mark249, template31, [
       (EN.Certificate.SharedKeys.v13512, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 250), mark0, mark250, template31, [
       (EN.Certificate.SharedKeys.v13484, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 251), mark0, mark251, template31, [
       (EN.Certificate.SharedKeys.v13491, maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 252), mark0, mark252, template32, [
       (EN.Certificate.SharedKeys.v13661, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 253), mark0, mark253, template32, [
       (EN.Certificate.SharedKeys.v13668, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 254), mark0, mark254, template32, [
       (EN.Certificate.SharedKeys.v13675, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 255), mark0, mark255, template32, [
       (EN.Certificate.SharedKeys.v13628, maskMove70)]⟩] (by checked_rfl)

end Representatives0224

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0256


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 256), mark0, mark256, template32, [
      (EN.Certificate.SharedKeys.v13708, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 257), mark0, mark257, template32, [
       (EN.Certificate.SharedKeys.v13701, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 258), mark0, mark258, template32, [
       (EN.Certificate.SharedKeys.v13682, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 259), mark0, mark259, template32, [
       (EN.Certificate.SharedKeys.v13715, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 260), mark0, mark260, template32, [
       (EN.Certificate.SharedKeys.v13687, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 261), mark0, mark261, template32, [
       (EN.Certificate.SharedKeys.v13694, maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 262), mark0, mark262, template33, [
       (EN.Certificate.SharedKeys.v13519, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 263), mark0, mark263, template33, [
       (EN.Certificate.SharedKeys.v13465, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 264), mark0, mark264, template33, [
       (EN.Certificate.SharedKeys.v13526, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 265), mark0, mark265, template33, [
       (EN.Certificate.SharedKeys.v13552, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 266), mark0, mark266, template33, [
       (EN.Certificate.SharedKeys.v13559, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 267), mark0, mark267, template33, [
       (EN.Certificate.SharedKeys.v13545, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 268), mark0, mark268, template33, [
       (EN.Certificate.SharedKeys.v13484, maskMove73)]⟩,
     ⟨(blockIndex 0), (blockIndex 269), mark0, mark269, template33, [
       (EN.Certificate.SharedKeys.v13533, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 270), mark0, mark270, template33, [
       (EN.Certificate.SharedKeys.v13538, maskMove72)]⟩,
     ⟨(blockIndex 0), (blockIndex 271), mark0, mark271, template34, [
       (EN.Certificate.SharedKeys.v13722, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 272), mark0, mark272, template34, [
       (EN.Certificate.SharedKeys.v13668, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 273), mark0, mark273, template34, [
       (EN.Certificate.SharedKeys.v13729, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 274), mark0, mark274, template34, [
       (EN.Certificate.SharedKeys.v13635, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 275), mark0, mark275, template34, [
       (EN.Certificate.SharedKeys.v13755, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 276), mark0, mark276, template34, [
       (EN.Certificate.SharedKeys.v13762, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 277), mark0, mark277, template34, [
       (EN.Certificate.SharedKeys.v13748, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 278), mark0, mark278, template34, [
       (EN.Certificate.SharedKeys.v13687, maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 279), mark0, mark279, template34, [
       (EN.Certificate.SharedKeys.v13736, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 280), mark0, mark280, template34, [
       (EN.Certificate.SharedKeys.v13741, maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 281), mark0, mark281, template35, [
       (EN.Certificate.SharedKeys.v13965, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 282), mark0, mark282, template35, [
       (EN.Certificate.SharedKeys.v13972, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 283), mark0, mark283, template35, [
       (EN.Certificate.SharedKeys.v13978, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 284), mark0, mark284, template35, [
       (EN.Certificate.SharedKeys.v13985, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 285), mark0, mark285, template35, [
       (EN.Certificate.SharedKeys.v13992, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 286), mark0, mark286, template35, [
       (EN.Certificate.SharedKeys.v13853, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 287), mark0, mark287, template35, [
       (EN.Certificate.SharedKeys.v13999, maskMove76)]⟩] (by checked_rfl)

end Representatives0256

namespace Representatives0288


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 288), mark0, mark288, template35, [
      (EN.Certificate.SharedKeys.v13860, maskMove77)]⟩,
     ⟨(blockIndex 0), (blockIndex 289), mark0, mark289, template35, [
       (EN.Certificate.SharedKeys.v13907, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 290), mark0, mark290, template35, [
       (EN.Certificate.SharedKeys.v13939, maskMove76)]⟩,
     ⟨(blockIndex 0), (blockIndex 291), mark0, mark291, template36, [
       (EN.Certificate.SharedKeys.v14241, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 292), mark0, mark292, template36, [
       (EN.Certificate.SharedKeys.v14248, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 293), mark0, mark293, template36, [
       (EN.Certificate.SharedKeys.v14254, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 294), mark0, mark294, template36, [
       (EN.Certificate.SharedKeys.v14076, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 295), mark0, mark295, template36, [
       (EN.Certificate.SharedKeys.v14261, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 296), mark0, mark296, template36, [
       (EN.Certificate.SharedKeys.v14268, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 297), mark0, mark297, template36, [
       (EN.Certificate.SharedKeys.v14129, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 298), mark0, mark298, template36, [
       (EN.Certificate.SharedKeys.v14275, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 299), mark0, mark299, template36, [
       (EN.Certificate.SharedKeys.v14136, maskMove79)]⟩,
     ⟨(blockIndex 0), (blockIndex 300), mark0, mark300, template36, [
       (EN.Certificate.SharedKeys.v14183, maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 301), mark0, mark301, template36, [
       (EN.Certificate.SharedKeys.v14215, maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 2), mark2, mark2, template0, [
       (EN.Certificate.SharedKeys.v02149, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 3), mark2, mark3, template0, [
       (EN.Certificate.SharedKeys.v02165, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 4), mark2, mark4, template0, [
       (EN.Certificate.SharedKeys.v02181, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 6), mark2, mark6, template1, [
       (EN.Certificate.SharedKeys.v02080, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 7), mark2, mark7, template2, [
       (EN.Certificate.SharedKeys.v04571, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 10), mark2, mark10, template1, [
       (EN.Certificate.SharedKeys.v02160, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 11), mark2, mark11, template2, [
       (EN.Certificate.SharedKeys.v04596, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 12), mark2, mark12, template2, [
       (EN.Certificate.SharedKeys.v04602, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 13), mark2, mark13, template1, [
       (EN.Certificate.SharedKeys.v02176, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 14), mark2, mark14, template2, [
       (EN.Certificate.SharedKeys.v04607, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 15), mark2, mark15, template1, [
       (EN.Certificate.SharedKeys.v02196, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 16), mark2, mark16, template2, [
       (EN.Certificate.SharedKeys.v04613, maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 19), mark2, mark19, template3, [
       (EN.Certificate.SharedKeys.v02075, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 20), mark2, mark20, template4, [
       (EN.Certificate.SharedKeys.v05248, maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 21), mark2, mark21, template3, [
       (EN.Certificate.SharedKeys.v02071, maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 22), mark2, mark22, template4, [
       (EN.Certificate.SharedKeys.v05374, maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 23), mark2, mark23, template3, [
       (EN.Certificate.SharedKeys.v02155, maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 24), mark2, mark24, template4, [
       (EN.Certificate.SharedKeys.v05388, maskMove6)]⟩] (by checked_rfl)

end Representatives0288

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0320


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 25), mark2, mark25, template3, [
      (EN.Certificate.SharedKeys.v02171, maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 26), mark2, mark26, template4, [
       (EN.Certificate.SharedKeys.v05290, maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 27), mark2, mark27, template3, [
       (EN.Certificate.SharedKeys.v02191, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 28), mark2, mark28, template4, [
       (EN.Certificate.SharedKeys.v05325, maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 29), mark2, mark29, template4, [
       (EN.Certificate.SharedKeys.v05353, maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 30), mark2, mark30, template3, [
       (EN.Certificate.SharedKeys.v02187, maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 31), mark2, mark31, template4, [
       (EN.Certificate.SharedKeys.v05395, maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 32), mark2, mark32, template5, [
       (EN.Certificate.SharedKeys.v06424, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 33), mark2, mark33, template5, [
       (EN.Certificate.SharedKeys.v06473, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 34), mark2, mark34, template5, [
       (EN.Certificate.SharedKeys.v06550, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 35), mark2, mark35, template5, [
       (EN.Certificate.SharedKeys.v06515, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 36), mark2, mark36, template5, [
       (EN.Certificate.SharedKeys.v06557, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 37), mark2, mark37, template5, [
       (EN.Certificate.SharedKeys.v06564, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 38), mark2, mark38, template5, [
       (EN.Certificate.SharedKeys.v06571, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 39), mark2, mark39, template5, [
       (EN.Certificate.SharedKeys.v06578, maskMove7)]⟩,
     ⟨(blockIndex 2), (blockIndex 61), mark2, mark61, template9, [
       (EN.Certificate.SharedKeys.v07522, maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 63), mark2, mark63, template9, [
       (EN.Certificate.SharedKeys.v07559, maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 64), mark2, mark64, template9, [
       (EN.Certificate.SharedKeys.v07492, maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 65), mark2, mark65, template9, [
       (EN.Certificate.SharedKeys.v07552, maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 66), mark2, mark66, template9, [
       (EN.Certificate.SharedKeys.v07552, maskMove11)]⟩,
     ⟨(blockIndex 2), (blockIndex 69), mark2, mark69, template10, [
       (EN.Certificate.SharedKeys.v08928, maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 71), mark2, mark71, template10, [
       (EN.Certificate.SharedKeys.v09002, maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 72), mark2, mark72, template10, [
       (EN.Certificate.SharedKeys.v08976, maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 73), mark2, mark73, template10, [
       (EN.Certificate.SharedKeys.v09008, maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 74), mark2, mark74, template10, [
       (EN.Certificate.SharedKeys.v09021, maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 75), mark2, mark75, template10, [
       (EN.Certificate.SharedKeys.v09014, maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 78), mark2, mark78, template11, [
       (EN.Certificate.SharedKeys.v02068, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 79), mark2, mark79, template12, [
       (EN.Certificate.SharedKeys.v05834, maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 82), mark2, mark82, template11, [
       (EN.Certificate.SharedKeys.v02152, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 83), mark2, mark83, template12, [
       (EN.Certificate.SharedKeys.v05864, maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 84), mark2, mark84, template11, [
       (EN.Certificate.SharedKeys.v02168, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 85), mark2, mark85, template12, [
       (EN.Certificate.SharedKeys.v05874, maskMove16)]⟩] (by checked_rfl)

end Representatives0320

namespace Representatives0352


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 86), mark2, mark86, template11, [
      (EN.Certificate.SharedKeys.v02184, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 87), mark2, mark87, template12, [
       (EN.Certificate.SharedKeys.v05850, maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 90), mark2, mark90, template12, [
       (EN.Certificate.SharedKeys.v05870, maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 91), mark2, mark91, template13, [
       (EN.Certificate.SharedKeys.v06675, maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 93), mark2, mark93, template13, [
       (EN.Certificate.SharedKeys.v06741, maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 94), mark2, mark94, template13, [
       (EN.Certificate.SharedKeys.v06716, maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 95), mark2, mark95, template13, [
       (EN.Certificate.SharedKeys.v06760, maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 96), mark2, mark96, template13, [
       (EN.Certificate.SharedKeys.v06747, maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 98), mark2, mark98, template13, [
       (EN.Certificate.SharedKeys.v06754, maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 99), mark2, mark99, template14, [
       (EN.Certificate.SharedKeys.v08670, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 100), mark2, mark100, template14, [
       (EN.Certificate.SharedKeys.v08719, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 101), mark2, mark101, template14, [
       (EN.Certificate.SharedKeys.v08761, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 102), mark2, mark102, template14, [
       (EN.Certificate.SharedKeys.v08775, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 103), mark2, mark103, template14, [
       (EN.Certificate.SharedKeys.v08768, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 104), mark2, mark104, template14, [
       (EN.Certificate.SharedKeys.v08782, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 105), mark2, mark105, template14, [
       (EN.Certificate.SharedKeys.v08789, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 106), mark2, mark106, template14, [
       (EN.Certificate.SharedKeys.v08796, maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 107), mark2, mark107, template15, [
       (EN.Certificate.SharedKeys.v09191, maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 108), mark2, mark108, template15, [
       (EN.Certificate.SharedKeys.v09230, maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 109), mark2, mark109, template15, [
       (EN.Certificate.SharedKeys.v09272, maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 110), mark2, mark110, template15, [
       (EN.Certificate.SharedKeys.v09230, maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 111), mark2, mark111, template15, [
       (EN.Certificate.SharedKeys.v09284, maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 112), mark2, mark112, template15, [
       (EN.Certificate.SharedKeys.v09278, maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 113), mark2, mark113, template15, [
       (EN.Certificate.SharedKeys.v09284, maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 114), mark2, mark114, template15, [
       (EN.Certificate.SharedKeys.v09291, maskMove23)]⟩,
     ⟨(blockIndex 2), (blockIndex 115), mark2, mark115, template15, [
       (EN.Certificate.SharedKeys.v09291, maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 133), mark2, mark133, template18, [
       (EN.Certificate.SharedKeys.v12030, maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 135), mark2, mark135, template18, [
       (EN.Certificate.SharedKeys.v12062, maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 136), mark2, mark136, template18, [
       (EN.Certificate.SharedKeys.v12067, maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 137), mark2, mark137, template18, [
       (EN.Certificate.SharedKeys.v12072, maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 138), mark2, mark138, template18, [
       (EN.Certificate.SharedKeys.v12072, maskMove29)]⟩,
     ⟨(blockIndex 2), (blockIndex 141), mark2, mark141, template18, [
       (EN.Certificate.SharedKeys.v12079, maskMove28)]⟩] (by checked_rfl)

end Representatives0352

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0384


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 142), mark2, mark142, template19, [
      (EN.Certificate.SharedKeys.v12149, maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 144), mark2, mark144, template19, [
       (EN.Certificate.SharedKeys.v12181, maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 145), mark2, mark145, template19, [
       (EN.Certificate.SharedKeys.v12149, maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 146), mark2, mark146, template19, [
       (EN.Certificate.SharedKeys.v12186, maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 147), mark2, mark147, template19, [
       (EN.Certificate.SharedKeys.v12192, maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 148), mark2, mark148, template19, [
       (EN.Certificate.SharedKeys.v12186, maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 151), mark2, mark151, template19, [
       (EN.Certificate.SharedKeys.v12192, maskMove35)]⟩,
     ⟨(blockIndex 2), (blockIndex 152), mark2, mark152, template20, [
       (EN.Certificate.SharedKeys.v02066, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 153), mark2, mark153, template21, [
       (EN.Certificate.SharedKeys.v08556, maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 156), mark2, mark156, template20, [
       (EN.Certificate.SharedKeys.v02150, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 157), mark2, mark157, template21, [
       (EN.Certificate.SharedKeys.v08538, maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 158), mark2, mark158, template20, [
       (EN.Certificate.SharedKeys.v02166, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 159), mark2, mark159, template21, [
       (EN.Certificate.SharedKeys.v08550, maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 160), mark2, mark160, template20, [
       (EN.Certificate.SharedKeys.v02182, maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 161), mark2, mark161, template21, [
       (EN.Certificate.SharedKeys.v08563, maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 164), mark2, mark164, template21, [
       (EN.Certificate.SharedKeys.v08544, maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 165), mark2, mark165, template22, [
       (EN.Certificate.SharedKeys.v12341, maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 167), mark2, mark167, template22, [
       (EN.Certificate.SharedKeys.v12335, maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 168), mark2, mark168, template22, [
       (EN.Certificate.SharedKeys.v12348, maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 169), mark2, mark169, template22, [
       (EN.Certificate.SharedKeys.v12359, maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 170), mark2, mark170, template22, [
       (EN.Certificate.SharedKeys.v12365, maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 172), mark2, mark172, template22, [
       (EN.Certificate.SharedKeys.v12353, maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 173), mark2, mark173, template23, [
       (EN.Certificate.SharedKeys.v09890, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 174), mark2, mark174, template23, [
       (EN.Certificate.SharedKeys.v09995, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 175), mark2, mark175, template23, [
       (EN.Certificate.SharedKeys.v10030, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 176), mark2, mark176, template23, [
       (EN.Certificate.SharedKeys.v09841, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 177), mark2, mark177, template23, [
       (EN.Certificate.SharedKeys.v09967, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 178), mark2, mark178, template23, [
       (EN.Certificate.SharedKeys.v09932, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 179), mark2, mark179, template23, [
       (EN.Certificate.SharedKeys.v10016, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 180), mark2, mark180, template23, [
       (EN.Certificate.SharedKeys.v10037, maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 181), mark2, mark181, template24, [
       (EN.Certificate.SharedKeys.v12657, maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 182), mark2, mark182, template24, [
       (EN.Certificate.SharedKeys.v12678, maskMove45)]⟩] (by checked_rfl)

end Representatives0384

namespace Representatives0416


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 183), mark2, mark183, template24, [
      (EN.Certificate.SharedKeys.v12710, maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 184), mark2, mark184, template24, [
       (EN.Certificate.SharedKeys.v12607, maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 185), mark2, mark185, template24, [
       (EN.Certificate.SharedKeys.v12632, maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 186), mark2, mark186, template24, [
       (EN.Certificate.SharedKeys.v12724, maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 187), mark2, mark187, template24, [
       (EN.Certificate.SharedKeys.v12696, maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 188), mark2, mark188, template24, [
       (EN.Certificate.SharedKeys.v12728, maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 189), mark2, mark189, template24, [
       (EN.Certificate.SharedKeys.v12717, maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 207), mark2, mark207, template27, [
       (EN.Certificate.SharedKeys.v11033, maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 209), mark2, mark209, template27, [
       (EN.Certificate.SharedKeys.v11065, maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 210), mark2, mark210, template27, [
       (EN.Certificate.SharedKeys.v10989, maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 211), mark2, mark211, template27, [
       (EN.Certificate.SharedKeys.v11058, maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 212), mark2, mark212, template27, [
       (EN.Certificate.SharedKeys.v11040, maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 215), mark2, mark215, template27, [
       (EN.Certificate.SharedKeys.v11071, maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 216), mark2, mark216, template28, [
       (EN.Certificate.SharedKeys.v13426, maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 218), mark2, mark218, template28, [
       (EN.Certificate.SharedKeys.v13443, maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 219), mark2, mark219, template28, [
       (EN.Certificate.SharedKeys.v13401, maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 220), mark2, mark220, template28, [
       (EN.Certificate.SharedKeys.v13410, maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 221), mark2, mark221, template28, [
       (EN.Certificate.SharedKeys.v13454, maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 222), mark2, mark222, template28, [
       (EN.Certificate.SharedKeys.v13436, maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 225), mark2, mark225, template28, [
       (EN.Certificate.SharedKeys.v13449, maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 226), mark2, mark226, template29, [
       (EN.Certificate.SharedKeys.v12759, maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 228), mark2, mark228, template29, [
       (EN.Certificate.SharedKeys.v12796, maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 229), mark2, mark229, template29, [
       (EN.Certificate.SharedKeys.v12812, maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 230), mark2, mark230, template29, [
       (EN.Certificate.SharedKeys.v12766, maskMove64)]⟩,
     ⟨(blockIndex 2), (blockIndex 232), mark2, mark232, template29, [
       (EN.Certificate.SharedKeys.v12802, maskMove64)]⟩,
     ⟨(blockIndex 2), (blockIndex 233), mark2, mark233, template29, [
       (EN.Certificate.SharedKeys.v12806, maskMove62)]⟩,
     ⟨(blockIndex 2), (blockIndex 234), mark2, mark234, template30, [
       (EN.Certificate.SharedKeys.v12887, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 236), mark2, mark236, template30, [
       (EN.Certificate.SharedKeys.v12929, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 237), mark2, mark237, template30, [
       (EN.Certificate.SharedKeys.v12843, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 238), mark2, mark238, template30, [
       (EN.Certificate.SharedKeys.v12954, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 239), mark2, mark239, template30, [
       (EN.Certificate.SharedKeys.v12947, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 241), mark2, mark241, template30, [
       (EN.Certificate.SharedKeys.v12935, maskMove66)]⟩] (by checked_rfl)

end Representatives0416

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0448


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 242), mark2, mark242, template30, [
      (EN.Certificate.SharedKeys.v12941, maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 243), mark2, mark243, template31, [
       (EN.Certificate.SharedKeys.v13472, maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 244), mark2, mark244, template31, [
       (EN.Certificate.SharedKeys.v13526, maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 245), mark2, mark245, template31, [
       (EN.Certificate.SharedKeys.v13566, maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 246), mark2, mark246, template31, [
       (EN.Certificate.SharedKeys.v13585, maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 247), mark2, mark247, template31, [
       (EN.Certificate.SharedKeys.v13578, maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 248), mark2, mark248, template31, [
       (EN.Certificate.SharedKeys.v13491, maskMove69)]⟩,
     ⟨(blockIndex 2), (blockIndex 249), mark2, mark249, template31, [
       (EN.Certificate.SharedKeys.v13592, maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 250), mark2, mark250, template31, [
       (EN.Certificate.SharedKeys.v13538, maskMove69)]⟩,
     ⟨(blockIndex 2), (blockIndex 251), mark2, mark251, template31, [
       (EN.Certificate.SharedKeys.v13573, maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 252), mark2, mark252, template32, [
       (EN.Certificate.SharedKeys.v13675, maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 253), mark2, mark253, template32, [
       (EN.Certificate.SharedKeys.v13729, maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 254), mark2, mark254, template32, [
       (EN.Certificate.SharedKeys.v13769, maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 255), mark2, mark255, template32, [
       (EN.Certificate.SharedKeys.v13642, maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 256), mark2, mark256, template32, [
       (EN.Certificate.SharedKeys.v13788, maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 257), mark2, mark257, template32, [
       (EN.Certificate.SharedKeys.v13781, maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 258), mark2, mark258, template32, [
       (EN.Certificate.SharedKeys.v13694, maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 259), mark2, mark259, template32, [
       (EN.Certificate.SharedKeys.v13795, maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 260), mark2, mark260, template32, [
       (EN.Certificate.SharedKeys.v13741, maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 261), mark2, mark261, template32, [
       (EN.Certificate.SharedKeys.v13776, maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 281), mark2, mark281, template35, [
       (EN.Certificate.SharedKeys.v13978, maskMove76)]⟩,
     ⟨(blockIndex 2), (blockIndex 283), mark2, mark283, template35, [
       (EN.Certificate.SharedKeys.v14006, maskMove76)]⟩,
     ⟨(blockIndex 2), (blockIndex 284), mark2, mark284, template35, [
       (EN.Certificate.SharedKeys.v14012, maskMove76)]⟩,
     ⟨(blockIndex 2), (blockIndex 285), mark2, mark285, template35, [
       (EN.Certificate.SharedKeys.v14018, maskMove76)]⟩,
     ⟨(blockIndex 2), (blockIndex 286), mark2, mark286, template35, [
       (EN.Certificate.SharedKeys.v13867, maskMove76)]⟩,
     ⟨(blockIndex 2), (blockIndex 289), mark2, mark289, template35, [
       (EN.Certificate.SharedKeys.v13914, maskMove76)]⟩,
     ⟨(blockIndex 2), (blockIndex 290), mark2, mark290, template35, [
       (EN.Certificate.SharedKeys.v13946, maskMove76)]⟩,
     ⟨(blockIndex 2), (blockIndex 291), mark2, mark291, template36, [
       (EN.Certificate.SharedKeys.v14254, maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 293), mark2, mark293, template36, [
       (EN.Certificate.SharedKeys.v14282, maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 294), mark2, mark294, template36, [
       (EN.Certificate.SharedKeys.v14083, maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 295), mark2, mark295, template36, [
       (EN.Certificate.SharedKeys.v14288, maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 296), mark2, mark296, template36, [
       (EN.Certificate.SharedKeys.v14294, maskMove78)]⟩] (by checked_rfl)

end Representatives0448

namespace Representatives0480


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 297), mark2, mark297, template36, [
      (EN.Certificate.SharedKeys.v14143, maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 300), mark2, mark300, template36, [
       (EN.Certificate.SharedKeys.v14190, maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 301), mark2, mark301, template36, [
       (EN.Certificate.SharedKeys.v14222, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 3), mark3, mark3, template0, [
       (EN.Certificate.SharedKeys.v02202, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 4), mark3, mark4, template0, [
       (EN.Certificate.SharedKeys.v02218, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 6), mark3, mark6, template1, [
       (EN.Certificate.SharedKeys.v02101, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 7), mark3, mark7, template2, [
       (EN.Certificate.SharedKeys.v04578, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 10), mark3, mark10, template1, [
       (EN.Certificate.SharedKeys.v02176, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 11), mark3, mark11, template2, [
       (EN.Certificate.SharedKeys.v04607, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 12), mark3, mark12, template2, [
       (EN.Certificate.SharedKeys.v04607, maskMove3)]⟩,
     ⟨(blockIndex 3), (blockIndex 13), mark3, mark13, template1, [
       (EN.Certificate.SharedKeys.v02213, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 14), mark3, mark14, template2, [
       (EN.Certificate.SharedKeys.v04620, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 15), mark3, mark15, template1, [
       (EN.Certificate.SharedKeys.v02233, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 16), mark3, mark16, template2, [
       (EN.Certificate.SharedKeys.v04625, maskMove2)]⟩,
     ⟨(blockIndex 3), (blockIndex 19), mark3, mark19, template3, [
       (EN.Certificate.SharedKeys.v02096, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 20), mark3, mark20, template4, [
       (EN.Certificate.SharedKeys.v05220, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 21), mark3, mark21, template3, [
       (EN.Certificate.SharedKeys.v02092, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 22), mark3, mark22, template4, [
       (EN.Certificate.SharedKeys.v05283, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 23), mark3, mark23, template3, [
       (EN.Certificate.SharedKeys.v02171, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 24), mark3, mark24, template4, [
       (EN.Certificate.SharedKeys.v05290, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 25), mark3, mark25, template3, [
       (EN.Certificate.SharedKeys.v02208, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 26), mark3, mark26, template4, [
       (EN.Certificate.SharedKeys.v05262, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 27), mark3, mark27, template3, [
       (EN.Certificate.SharedKeys.v02228, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 28), mark3, mark28, template4, [
       (EN.Certificate.SharedKeys.v05269, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 29), mark3, mark29, template4, [
       (EN.Certificate.SharedKeys.v05276, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 30), mark3, mark30, template3, [
       (EN.Certificate.SharedKeys.v02224, maskMove1)]⟩,
     ⟨(blockIndex 3), (blockIndex 31), mark3, mark31, template4, [
       (EN.Certificate.SharedKeys.v05297, maskMove6)]⟩,
     ⟨(blockIndex 3), (blockIndex 32), mark3, mark32, template5, [
       (EN.Certificate.SharedKeys.v06431, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 33), mark3, mark33, template5, [
       (EN.Certificate.SharedKeys.v06480, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 34), mark3, mark34, template5, [
       (EN.Certificate.SharedKeys.v06557, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 35), mark3, mark35, template5, [
       (EN.Certificate.SharedKeys.v06522, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 36), mark3, mark36, template5, [
       (EN.Certificate.SharedKeys.v06585, maskMove7)]⟩] (by checked_rfl)

end Representatives0480

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0512


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 37), mark3, mark37, template5, [
      (EN.Certificate.SharedKeys.v06592, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 38), mark3, mark38, template5, [
       (EN.Certificate.SharedKeys.v06599, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 39), mark3, mark39, template5, [
       (EN.Certificate.SharedKeys.v06606, maskMove7)]⟩,
     ⟨(blockIndex 3), (blockIndex 61), mark3, mark61, template9, [
       (EN.Certificate.SharedKeys.v07479, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 63), mark3, mark63, template9, [
       (EN.Certificate.SharedKeys.v07492, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 64), mark3, mark64, template9, [
       (EN.Certificate.SharedKeys.v07474, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 65), mark3, mark65, template9, [
       (EN.Certificate.SharedKeys.v07485, maskMove10)]⟩,
     ⟨(blockIndex 3), (blockIndex 66), mark3, mark66, template9, [
       (EN.Certificate.SharedKeys.v07485, maskMove11)]⟩,
     ⟨(blockIndex 3), (blockIndex 69), mark3, mark69, template10, [
       (EN.Certificate.SharedKeys.v08935, maskMove14)]⟩,
     ⟨(blockIndex 3), (blockIndex 71), mark3, mark71, template10, [
       (EN.Certificate.SharedKeys.v09008, maskMove14)]⟩,
     ⟨(blockIndex 3), (blockIndex 72), mark3, mark72, template10, [
       (EN.Certificate.SharedKeys.v08982, maskMove14)]⟩,
     ⟨(blockIndex 3), (blockIndex 73), mark3, mark73, template10, [
       (EN.Certificate.SharedKeys.v09028, maskMove14)]⟩,
     ⟨(blockIndex 3), (blockIndex 74), mark3, mark74, template10, [
       (EN.Certificate.SharedKeys.v09041, maskMove14)]⟩,
     ⟨(blockIndex 3), (blockIndex 75), mark3, mark75, template10, [
       (EN.Certificate.SharedKeys.v09034, maskMove14)]⟩,
     ⟨(blockIndex 3), (blockIndex 78), mark3, mark78, template11, [
       (EN.Certificate.SharedKeys.v02089, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 79), mark3, mark79, template12, [
       (EN.Certificate.SharedKeys.v05857, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 82), mark3, mark82, template11, [
       (EN.Certificate.SharedKeys.v02168, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 83), mark3, mark83, template12, [
       (EN.Certificate.SharedKeys.v05874, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 84), mark3, mark84, template11, [
       (EN.Certificate.SharedKeys.v02205, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 85), mark3, mark85, template12, [
       (EN.Certificate.SharedKeys.v05880, maskMove16)]⟩,
     ⟨(blockIndex 3), (blockIndex 86), mark3, mark86, template11, [
       (EN.Certificate.SharedKeys.v02221, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 87), mark3, mark87, template12, [
       (EN.Certificate.SharedKeys.v05857, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 90), mark3, mark90, template12, [
       (EN.Certificate.SharedKeys.v05874, maskMove18)]⟩,
     ⟨(blockIndex 3), (blockIndex 91), mark3, mark91, template13, [
       (EN.Certificate.SharedKeys.v06703, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 93), mark3, mark93, template13, [
       (EN.Certificate.SharedKeys.v06760, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 94), mark3, mark94, template13, [
       (EN.Certificate.SharedKeys.v06735, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 95), mark3, mark95, template13, [
       (EN.Certificate.SharedKeys.v06805, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 96), mark3, mark96, template13, [
       (EN.Certificate.SharedKeys.v06786, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 98), mark3, mark98, template13, [
       (EN.Certificate.SharedKeys.v06799, maskMove20)]⟩,
     ⟨(blockIndex 3), (blockIndex 99), mark3, mark99, template14, [
       (EN.Certificate.SharedKeys.v08684, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 100), mark3, mark100, template14, [
       (EN.Certificate.SharedKeys.v08733, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 101), mark3, mark101, template14, [
       (EN.Certificate.SharedKeys.v08775, maskMove22)]⟩] (by checked_rfl)

end Representatives0512

namespace Representatives0544


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 102), mark3, mark102, template14, [
      (EN.Certificate.SharedKeys.v08838, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 103), mark3, mark103, template14, [
       (EN.Certificate.SharedKeys.v08810, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 104), mark3, mark104, template14, [
       (EN.Certificate.SharedKeys.v08845, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 105), mark3, mark105, template14, [
       (EN.Certificate.SharedKeys.v08852, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 106), mark3, mark106, template14, [
       (EN.Certificate.SharedKeys.v08859, maskMove22)]⟩,
     ⟨(blockIndex 3), (blockIndex 107), mark3, mark107, template15, [
       (EN.Certificate.SharedKeys.v09203, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 108), mark3, mark108, template15, [
       (EN.Certificate.SharedKeys.v09244, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 109), mark3, mark109, template15, [
       (EN.Certificate.SharedKeys.v09284, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 110), mark3, mark110, template15, [
       (EN.Certificate.SharedKeys.v09251, maskMove24)]⟩,
     ⟨(blockIndex 3), (blockIndex 111), mark3, mark111, template15, [
       (EN.Certificate.SharedKeys.v09318, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 112), mark3, mark112, template15, [
       (EN.Certificate.SharedKeys.v09304, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 113), mark3, mark113, template15, [
       (EN.Certificate.SharedKeys.v09325, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 114), mark3, mark114, template15, [
       (EN.Certificate.SharedKeys.v09331, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 115), mark3, mark115, template15, [
       (EN.Certificate.SharedKeys.v09338, maskMove23)]⟩,
     ⟨(blockIndex 3), (blockIndex 133), mark3, mark133, template18, [
       (EN.Certificate.SharedKeys.v12036, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 135), mark3, mark135, template18, [
       (EN.Certificate.SharedKeys.v12067, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 136), mark3, mark136, template18, [
       (EN.Certificate.SharedKeys.v12084, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 137), mark3, mark137, template18, [
       (EN.Certificate.SharedKeys.v12089, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 138), mark3, mark138, template18, [
       (EN.Certificate.SharedKeys.v12089, maskMove29)]⟩,
     ⟨(blockIndex 3), (blockIndex 141), mark3, mark141, template18, [
       (EN.Certificate.SharedKeys.v12096, maskMove28)]⟩,
     ⟨(blockIndex 3), (blockIndex 142), mark3, mark142, template19, [
       (EN.Certificate.SharedKeys.v12155, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 144), mark3, mark144, template19, [
       (EN.Certificate.SharedKeys.v12186, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 145), mark3, mark145, template19, [
       (EN.Certificate.SharedKeys.v12168, maskMove35)]⟩,
     ⟨(blockIndex 3), (blockIndex 146), mark3, mark146, template19, [
       (EN.Certificate.SharedKeys.v12198, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 147), mark3, mark147, template19, [
       (EN.Certificate.SharedKeys.v12210, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 148), mark3, mark148, template19, [
       (EN.Certificate.SharedKeys.v12204, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 151), mark3, mark151, template19, [
       (EN.Certificate.SharedKeys.v12217, maskMove32)]⟩,
     ⟨(blockIndex 3), (blockIndex 152), mark3, mark152, template20, [
       (EN.Certificate.SharedKeys.v02087, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 153), mark3, mark153, template21, [
       (EN.Certificate.SharedKeys.v08602, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 156), mark3, mark156, template20, [
       (EN.Certificate.SharedKeys.v02166, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 157), mark3, mark157, template21, [
       (EN.Certificate.SharedKeys.v08550, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 158), mark3, mark158, template20, [
       (EN.Certificate.SharedKeys.v02203, maskMove0)]⟩] (by checked_rfl)

end Representatives0544

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0576


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 159), mark3, mark159, template21, [
      (EN.Certificate.SharedKeys.v08596, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 160), mark3, mark160, template20, [
       (EN.Certificate.SharedKeys.v02219, maskMove0)]⟩,
     ⟨(blockIndex 3), (blockIndex 161), mark3, mark161, template21, [
       (EN.Certificate.SharedKeys.v08609, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 164), mark3, mark164, template21, [
       (EN.Certificate.SharedKeys.v08576, maskMove38)]⟩,
     ⟨(blockIndex 3), (blockIndex 165), mark3, mark165, template22, [
       (EN.Certificate.SharedKeys.v12389, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 167), mark3, mark167, template22, [
       (EN.Certificate.SharedKeys.v12359, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 168), mark3, mark168, template22, [
       (EN.Certificate.SharedKeys.v12359, maskMove41)]⟩,
     ⟨(blockIndex 3), (blockIndex 169), mark3, mark169, template22, [
       (EN.Certificate.SharedKeys.v12423, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 170), mark3, mark170, template22, [
       (EN.Certificate.SharedKeys.v12428, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 172), mark3, mark172, template22, [
       (EN.Certificate.SharedKeys.v12412, maskMove40)]⟩,
     ⟨(blockIndex 3), (blockIndex 173), mark3, mark173, template23, [
       (EN.Certificate.SharedKeys.v09806, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 174), mark3, mark174, template23, [
       (EN.Certificate.SharedKeys.v09827, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 175), mark3, mark175, template23, [
       (EN.Certificate.SharedKeys.v09841, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 176), mark3, mark176, template23, [
       (EN.Certificate.SharedKeys.v09799, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 177), mark3, mark177, template23, [
       (EN.Certificate.SharedKeys.v09820, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 178), mark3, mark178, template23, [
       (EN.Certificate.SharedKeys.v09813, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 179), mark3, mark179, template23, [
       (EN.Certificate.SharedKeys.v09834, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 180), mark3, mark180, template23, [
       (EN.Certificate.SharedKeys.v09848, maskMove44)]⟩,
     ⟨(blockIndex 3), (blockIndex 181), mark3, mark181, template24, [
       (EN.Certificate.SharedKeys.v12593, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 182), mark3, mark182, template24, [
       (EN.Certificate.SharedKeys.v12614, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 183), mark3, mark183, template24, [
       (EN.Certificate.SharedKeys.v12632, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 184), mark3, mark184, template24, [
       (EN.Certificate.SharedKeys.v12628, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 185), mark3, mark185, template24, [
       (EN.Certificate.SharedKeys.v12586, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 186), mark3, mark186, template24, [
       (EN.Certificate.SharedKeys.v12607, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 187), mark3, mark187, template24, [
       (EN.Certificate.SharedKeys.v12600, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 188), mark3, mark188, template24, [
       (EN.Certificate.SharedKeys.v12621, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 189), mark3, mark189, template24, [
       (EN.Certificate.SharedKeys.v12639, maskMove46)]⟩,
     ⟨(blockIndex 3), (blockIndex 207), mark3, mark207, template27, [
       (EN.Certificate.SharedKeys.v10976, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 209), mark3, mark209, template27, [
       (EN.Certificate.SharedKeys.v10989, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 210), mark3, mark210, template27, [
       (EN.Certificate.SharedKeys.v10971, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 211), mark3, mark211, template27, [
       (EN.Certificate.SharedKeys.v10983, maskMove50)]⟩,
     ⟨(blockIndex 3), (blockIndex 212), mark3, mark212, template27, [
       (EN.Certificate.SharedKeys.v10976, maskMove52)]⟩] (by checked_rfl)

end Representatives0576

namespace Representatives0608


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 215), mark3, mark215, template27, [
      (EN.Certificate.SharedKeys.v10989, maskMove52)]⟩,
     ⟨(blockIndex 3), (blockIndex 216), mark3, mark216, template28, [
       (EN.Certificate.SharedKeys.v13394, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 218), mark3, mark218, template28, [
       (EN.Certificate.SharedKeys.v13410, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 219), mark3, mark219, template28, [
       (EN.Certificate.SharedKeys.v13407, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 220), mark3, mark220, template28, [
       (EN.Certificate.SharedKeys.v13389, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 221), mark3, mark221, template28, [
       (EN.Certificate.SharedKeys.v13401, maskMove58)]⟩,
     ⟨(blockIndex 3), (blockIndex 222), mark3, mark222, template28, [
       (EN.Certificate.SharedKeys.v13394, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 225), mark3, mark225, template28, [
       (EN.Certificate.SharedKeys.v13410, maskMove60)]⟩,
     ⟨(blockIndex 3), (blockIndex 226), mark3, mark226, template29, [
       (EN.Certificate.SharedKeys.v12789, maskMove62)]⟩,
     ⟨(blockIndex 3), (blockIndex 228), mark3, mark228, template29, [
       (EN.Certificate.SharedKeys.v12812, maskMove62)]⟩,
     ⟨(blockIndex 3), (blockIndex 229), mark3, mark229, template29, [
       (EN.Certificate.SharedKeys.v12826, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 230), mark3, mark230, template29, [
       (EN.Certificate.SharedKeys.v12789, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 232), mark3, mark232, template29, [
       (EN.Certificate.SharedKeys.v12812, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 233), mark3, mark233, template29, [
       (EN.Certificate.SharedKeys.v12822, maskMove64)]⟩,
     ⟨(blockIndex 3), (blockIndex 234), mark3, mark234, template30, [
       (EN.Certificate.SharedKeys.v12922, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 236), mark3, mark236, template30, [
       (EN.Certificate.SharedKeys.v12954, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 237), mark3, mark237, template30, [
       (EN.Certificate.SharedKeys.v12868, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 238), mark3, mark238, template30, [
       (EN.Certificate.SharedKeys.v13024, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 239), mark3, mark239, template30, [
       (EN.Certificate.SharedKeys.v13017, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 241), mark3, mark241, template30, [
       (EN.Certificate.SharedKeys.v12979, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 242), mark3, mark242, template30, [
       (EN.Certificate.SharedKeys.v12998, maskMove66)]⟩,
     ⟨(blockIndex 3), (blockIndex 243), mark3, mark243, template31, [
       (EN.Certificate.SharedKeys.v13505, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 244), mark3, mark244, template31, [
       (EN.Certificate.SharedKeys.v13552, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 245), mark3, mark245, template31, [
       (EN.Certificate.SharedKeys.v13585, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 246), mark3, mark246, template31, [
       (EN.Certificate.SharedKeys.v13599, maskMove69)]⟩,
     ⟨(blockIndex 3), (blockIndex 247), mark3, mark247, template31, [
       (EN.Certificate.SharedKeys.v13606, maskMove68)]⟩,
     ⟨(blockIndex 3), (blockIndex 248), mark3, mark248, template31, [
       (EN.Certificate.SharedKeys.v13498, maskMove69)]⟩,
     ⟨(blockIndex 3), (blockIndex 249), mark3, mark249, template31, [
       (EN.Certificate.SharedKeys.v13611, maskMove69)]⟩,
     ⟨(blockIndex 3), (blockIndex 250), mark3, mark250, template31, [
       (EN.Certificate.SharedKeys.v13545, maskMove69)]⟩,
     ⟨(blockIndex 3), (blockIndex 251), mark3, mark251, template31, [
       (EN.Certificate.SharedKeys.v13578, maskMove69)]⟩,
     ⟨(blockIndex 3), (blockIndex 252), mark3, mark252, template32, [
       (EN.Certificate.SharedKeys.v13708, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 253), mark3, mark253, template32, [
       (EN.Certificate.SharedKeys.v13755, maskMove70)]⟩] (by checked_rfl)

end Representatives0608

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0640


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 3), (blockIndex 254), mark3, mark254, template32, [
      (EN.Certificate.SharedKeys.v13788, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 255), mark3, mark255, template32, [
       (EN.Certificate.SharedKeys.v13649, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 256), mark3, mark256, template32, [
       (EN.Certificate.SharedKeys.v13802, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 257), mark3, mark257, template32, [
       (EN.Certificate.SharedKeys.v13809, maskMove70)]⟩,
     ⟨(blockIndex 3), (blockIndex 258), mark3, mark258, template32, [
       (EN.Certificate.SharedKeys.v13701, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 259), mark3, mark259, template32, [
       (EN.Certificate.SharedKeys.v13814, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 260), mark3, mark260, template32, [
       (EN.Certificate.SharedKeys.v13748, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 261), mark3, mark261, template32, [
       (EN.Certificate.SharedKeys.v13781, maskMove71)]⟩,
     ⟨(blockIndex 3), (blockIndex 281), mark3, mark281, template35, [
       (EN.Certificate.SharedKeys.v13985, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 283), mark3, mark283, template35, [
       (EN.Certificate.SharedKeys.v14012, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 284), mark3, mark284, template35, [
       (EN.Certificate.SharedKeys.v14025, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 285), mark3, mark285, template35, [
       (EN.Certificate.SharedKeys.v14031, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 286), mark3, mark286, template35, [
       (EN.Certificate.SharedKeys.v13874, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 289), mark3, mark289, template35, [
       (EN.Certificate.SharedKeys.v13920, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 290), mark3, mark290, template35, [
       (EN.Certificate.SharedKeys.v13952, maskMove76)]⟩,
     ⟨(blockIndex 3), (blockIndex 291), mark3, mark291, template36, [
       (EN.Certificate.SharedKeys.v14261, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 293), mark3, mark293, template36, [
       (EN.Certificate.SharedKeys.v14288, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 294), mark3, mark294, template36, [
       (EN.Certificate.SharedKeys.v14089, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 295), mark3, mark295, template36, [
       (EN.Certificate.SharedKeys.v14301, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 296), mark3, mark296, template36, [
       (EN.Certificate.SharedKeys.v14307, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 297), mark3, mark297, template36, [
       (EN.Certificate.SharedKeys.v14150, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 300), mark3, mark300, template36, [
       (EN.Certificate.SharedKeys.v14196, maskMove78)]⟩,
     ⟨(blockIndex 3), (blockIndex 301), mark3, mark301, template36, [
       (EN.Certificate.SharedKeys.v14228, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 4), mark4, mark4, template0, [
       (EN.Certificate.SharedKeys.v02239, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 5), mark4, mark5, template0, [
       (EN.Certificate.SharedKeys.v02260, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 6), mark4, mark6, template1, [
       (EN.Certificate.SharedKeys.v02122, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 7), mark4, mark7, template2, [
       (EN.Certificate.SharedKeys.v04584, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 8), mark4, mark8, template1, [
       (EN.Certificate.SharedKeys.v02143, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 9), mark4, mark9, template2, [
       (EN.Certificate.SharedKeys.v04590, maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 10), mark4, mark10, template1, [
       (EN.Certificate.SharedKeys.v02196, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 11), mark4, mark11, template2, [
       (EN.Certificate.SharedKeys.v04613, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 12), mark4, mark12, template2, [
       (EN.Certificate.SharedKeys.v04613, maskMove3)]⟩] (by checked_rfl)

end Representatives0640

namespace Representatives0672


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 13), mark4, mark13, template1, [
      (EN.Certificate.SharedKeys.v02233, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 14), mark4, mark14, template2, [
       (EN.Certificate.SharedKeys.v04625, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 15), mark4, mark15, template1, [
       (EN.Certificate.SharedKeys.v02254, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 16), mark4, mark16, template2, [
       (EN.Certificate.SharedKeys.v04631, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 17), mark4, mark17, template1, [
       (EN.Certificate.SharedKeys.v02271, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 18), mark4, mark18, template2, [
       (EN.Certificate.SharedKeys.v04637, maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 19), mark4, mark19, template3, [
       (EN.Certificate.SharedKeys.v02117, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 20), mark4, mark20, template4, [
       (EN.Certificate.SharedKeys.v05227, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 21), mark4, mark21, template3, [
       (EN.Certificate.SharedKeys.v02134, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 22), mark4, mark22, template4, [
       (EN.Certificate.SharedKeys.v05318, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 23), mark4, mark23, template3, [
       (EN.Certificate.SharedKeys.v02191, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 24), mark4, mark24, template4, [
       (EN.Certificate.SharedKeys.v05325, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 25), mark4, mark25, template3, [
       (EN.Certificate.SharedKeys.v02228, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 26), mark4, mark26, template4, [
       (EN.Certificate.SharedKeys.v05269, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 27), mark4, mark27, template3, [
       (EN.Certificate.SharedKeys.v02249, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 28), mark4, mark28, template4, [
       (EN.Certificate.SharedKeys.v05304, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 29), mark4, mark29, template4, [
       (EN.Certificate.SharedKeys.v05311, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 30), mark4, mark30, template3, [
       (EN.Certificate.SharedKeys.v02266, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 31), mark4, mark31, template4, [
       (EN.Certificate.SharedKeys.v05332, maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 32), mark4, mark32, template5, [
       (EN.Certificate.SharedKeys.v06438, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 33), mark4, mark33, template5, [
       (EN.Certificate.SharedKeys.v06487, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 34), mark4, mark34, template5, [
       (EN.Certificate.SharedKeys.v06564, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 35), mark4, mark35, template5, [
       (EN.Certificate.SharedKeys.v06529, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 36), mark4, mark36, template5, [
       (EN.Certificate.SharedKeys.v06592, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 37), mark4, mark37, template5, [
       (EN.Certificate.SharedKeys.v06613, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 38), mark4, mark38, template5, [
       (EN.Certificate.SharedKeys.v06620, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 39), mark4, mark39, template5, [
       (EN.Certificate.SharedKeys.v06627, maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 40), mark4, mark40, template6, [
       (EN.Certificate.SharedKeys.v02113, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 41), mark4, mark41, template7, [
       (EN.Certificate.SharedKeys.v05381, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 42), mark4, mark42, template6, [
       (EN.Certificate.SharedKeys.v02138, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 43), mark4, mark43, template7, [
       (EN.Certificate.SharedKeys.v05255, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 44), mark4, mark44, template6, [
       (EN.Certificate.SharedKeys.v02187, maskMove0)]⟩] (by checked_rfl)

end Representatives0672

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0704


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 45), mark4, mark45, template7, [
      (EN.Certificate.SharedKeys.v05395, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 46), mark4, mark46, template6, [
       (EN.Certificate.SharedKeys.v02224, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 47), mark4, mark47, template7, [
       (EN.Certificate.SharedKeys.v05297, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 48), mark4, mark48, template6, [
       (EN.Certificate.SharedKeys.v02245, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 49), mark4, mark49, template7, [
       (EN.Certificate.SharedKeys.v05402, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 50), mark4, mark50, template6, [
       (EN.Certificate.SharedKeys.v02266, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 51), mark4, mark51, template7, [
       (EN.Certificate.SharedKeys.v05332, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 52), mark4, mark52, template7, [
       (EN.Certificate.SharedKeys.v05360, maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 53), mark4, mark53, template8, [
       (EN.Certificate.SharedKeys.v06501, maskMove9)]⟩,
     ⟨(blockIndex 4), (blockIndex 54), mark4, mark54, template8, [
       (EN.Certificate.SharedKeys.v06452, maskMove9)]⟩,
     ⟨(blockIndex 4), (blockIndex 55), mark4, mark55, template8, [
       (EN.Certificate.SharedKeys.v06578, maskMove9)]⟩,
     ⟨(blockIndex 4), (blockIndex 56), mark4, mark56, template8, [
       (EN.Certificate.SharedKeys.v06543, maskMove9)]⟩,
     ⟨(blockIndex 4), (blockIndex 57), mark4, mark57, template8, [
       (EN.Certificate.SharedKeys.v06606, maskMove9)]⟩,
     ⟨(blockIndex 4), (blockIndex 58), mark4, mark58, template8, [
       (EN.Certificate.SharedKeys.v06648, maskMove9)]⟩,
     ⟨(blockIndex 4), (blockIndex 59), mark4, mark59, template8, [
       (EN.Certificate.SharedKeys.v06627, maskMove9)]⟩,
     ⟨(blockIndex 4), (blockIndex 60), mark4, mark60, template8, [
       (EN.Certificate.SharedKeys.v06641, maskMove9)]⟩,
     ⟨(blockIndex 4), (blockIndex 61), mark4, mark61, template9, [
       (EN.Certificate.SharedKeys.v07503, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 62), mark4, mark62, template9, [
       (EN.Certificate.SharedKeys.v07515, maskMove12)]⟩,
     ⟨(blockIndex 4), (blockIndex 63), mark4, mark63, template9, [
       (EN.Certificate.SharedKeys.v07552, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 64), mark4, mark64, template9, [
       (EN.Certificate.SharedKeys.v07485, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 65), mark4, mark65, template9, [
       (EN.Certificate.SharedKeys.v07528, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 66), mark4, mark66, template9, [
       (EN.Certificate.SharedKeys.v07535, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 67), mark4, mark67, template9, [
       (EN.Certificate.SharedKeys.v07541, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 68), mark4, mark68, template9, [
       (EN.Certificate.SharedKeys.v07547, maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 69), mark4, mark69, template10, [
       (EN.Certificate.SharedKeys.v08949, maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 70), mark4, mark70, template10, [
       (EN.Certificate.SharedKeys.v08963, maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 71), mark4, mark71, template10, [
       (EN.Certificate.SharedKeys.v09021, maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 72), mark4, mark72, template10, [
       (EN.Certificate.SharedKeys.v08995, maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 73), mark4, mark73, template10, [
       (EN.Certificate.SharedKeys.v09041, maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 74), mark4, mark74, template10, [
       (EN.Certificate.SharedKeys.v09075, maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 75), mark4, mark75, template10, [
       (EN.Certificate.SharedKeys.v09055, maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 76), mark4, mark76, template10, [
       (EN.Certificate.SharedKeys.v09082, maskMove14)]⟩] (by checked_rfl)

end Representatives0704

namespace Representatives0736


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 77), mark4, mark77, template10, [
      (EN.Certificate.SharedKeys.v09068, maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 78), mark4, mark78, template11, [
       (EN.Certificate.SharedKeys.v02110, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 79), mark4, mark79, template12, [
       (EN.Certificate.SharedKeys.v05841, maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 80), mark4, mark80, template11, [
       (EN.Certificate.SharedKeys.v02131, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 81), mark4, mark81, template12, [
       (EN.Certificate.SharedKeys.v05846, maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 82), mark4, mark82, template11, [
       (EN.Certificate.SharedKeys.v02184, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 83), mark4, mark83, template12, [
       (EN.Certificate.SharedKeys.v05850, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 84), mark4, mark84, template11, [
       (EN.Certificate.SharedKeys.v02221, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 85), mark4, mark85, template12, [
       (EN.Certificate.SharedKeys.v05857, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 86), mark4, mark86, template11, [
       (EN.Certificate.SharedKeys.v02242, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 87), mark4, mark87, template12, [
       (EN.Certificate.SharedKeys.v05821, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 88), mark4, mark88, template11, [
       (EN.Certificate.SharedKeys.v02263, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 89), mark4, mark89, template12, [
       (EN.Certificate.SharedKeys.v05828, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 90), mark4, mark90, template12, [
       (EN.Certificate.SharedKeys.v05834, maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 91), mark4, mark91, template13, [
       (EN.Certificate.SharedKeys.v06682, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 92), mark4, mark92, template13, [
       (EN.Certificate.SharedKeys.v06689, maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 93), mark4, mark93, template13, [
       (EN.Certificate.SharedKeys.v06747, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 94), mark4, mark94, template13, [
       (EN.Certificate.SharedKeys.v06722, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 95), mark4, mark95, template13, [
       (EN.Certificate.SharedKeys.v06786, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 96), mark4, mark96, template13, [
       (EN.Certificate.SharedKeys.v06766, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 97), mark4, mark97, template13, [
       (EN.Certificate.SharedKeys.v06773, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 98), mark4, mark98, template13, [
       (EN.Certificate.SharedKeys.v06779, maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 99), mark4, mark99, template14, [
       (EN.Certificate.SharedKeys.v08677, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 100), mark4, mark100, template14, [
       (EN.Certificate.SharedKeys.v08726, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 101), mark4, mark101, template14, [
       (EN.Certificate.SharedKeys.v08768, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 102), mark4, mark102, template14, [
       (EN.Certificate.SharedKeys.v08810, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 103), mark4, mark103, template14, [
       (EN.Certificate.SharedKeys.v08803, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 104), mark4, mark104, template14, [
       (EN.Certificate.SharedKeys.v08817, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 105), mark4, mark105, template14, [
       (EN.Certificate.SharedKeys.v08824, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 106), mark4, mark106, template14, [
       (EN.Certificate.SharedKeys.v08831, maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 107), mark4, mark107, template15, [
       (EN.Certificate.SharedKeys.v09197, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 108), mark4, mark108, template15, [
       (EN.Certificate.SharedKeys.v09237, maskMove23)]⟩] (by checked_rfl)

end Representatives0736

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0768


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 109), mark4, mark109, template15, [
      (EN.Certificate.SharedKeys.v09278, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 110), mark4, mark110, template15, [
       (EN.Certificate.SharedKeys.v09237, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 111), mark4, mark111, template15, [
       (EN.Certificate.SharedKeys.v09304, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 112), mark4, mark112, template15, [
       (EN.Certificate.SharedKeys.v09298, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 113), mark4, mark113, template15, [
       (EN.Certificate.SharedKeys.v09304, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 114), mark4, mark114, template15, [
       (EN.Certificate.SharedKeys.v09311, maskMove23)]⟩,
     ⟨(blockIndex 4), (blockIndex 115), mark4, mark115, template15, [
       (EN.Certificate.SharedKeys.v09311, maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 116), mark4, mark116, template16, [
       (EN.Certificate.SharedKeys.v08747, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 117), mark4, mark117, template16, [
       (EN.Certificate.SharedKeys.v08698, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 118), mark4, mark118, template16, [
       (EN.Certificate.SharedKeys.v08789, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 119), mark4, mark119, template16, [
       (EN.Certificate.SharedKeys.v08852, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 120), mark4, mark120, template16, [
       (EN.Certificate.SharedKeys.v08887, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 121), mark4, mark121, template16, [
       (EN.Certificate.SharedKeys.v08824, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 122), mark4, mark122, template16, [
       (EN.Certificate.SharedKeys.v08873, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 123), mark4, mark123, template16, [
       (EN.Certificate.SharedKeys.v08894, maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 124), mark4, mark124, template17, [
       (EN.Certificate.SharedKeys.v09258, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 125), mark4, mark125, template17, [
       (EN.Certificate.SharedKeys.v09210, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 126), mark4, mark126, template17, [
       (EN.Certificate.SharedKeys.v09291, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 127), mark4, mark127, template17, [
       (EN.Certificate.SharedKeys.v09265, maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 128), mark4, mark128, template17, [
       (EN.Certificate.SharedKeys.v09331, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 129), mark4, mark129, template17, [
       (EN.Certificate.SharedKeys.v09345, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 130), mark4, mark130, template17, [
       (EN.Certificate.SharedKeys.v09311, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 131), mark4, mark131, template17, [
       (EN.Certificate.SharedKeys.v09338, maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 132), mark4, mark132, template17, [
       (EN.Certificate.SharedKeys.v09352, maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 133), mark4, mark133, template18, [
       (EN.Certificate.SharedKeys.v12042, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 134), mark4, mark134, template18, [
       (EN.Certificate.SharedKeys.v12049, maskMove30)]⟩,
     ⟨(blockIndex 4), (blockIndex 135), mark4, mark135, template18, [
       (EN.Certificate.SharedKeys.v12072, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 136), mark4, mark136, template18, [
       (EN.Certificate.SharedKeys.v12089, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 137), mark4, mark137, template18, [
       (EN.Certificate.SharedKeys.v12101, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 138), mark4, mark138, template18, [
       (EN.Certificate.SharedKeys.v12108, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 139), mark4, mark139, template18, [
       (EN.Certificate.SharedKeys.v12114, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 140), mark4, mark140, template18, [
       (EN.Certificate.SharedKeys.v12120, maskMove28)]⟩] (by checked_rfl)

end Representatives0768

namespace Representatives0800


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 141), mark4, mark141, template18, [
      (EN.Certificate.SharedKeys.v12125, maskMove28)]⟩,
     ⟨(blockIndex 4), (blockIndex 142), mark4, mark142, template19, [
       (EN.Certificate.SharedKeys.v12162, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 143), mark4, mark143, template19, [
       (EN.Certificate.SharedKeys.v12174, maskMove34)]⟩,
     ⟨(blockIndex 4), (blockIndex 144), mark4, mark144, template19, [
       (EN.Certificate.SharedKeys.v12192, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 145), mark4, mark145, template19, [
       (EN.Certificate.SharedKeys.v12174, maskMove35)]⟩,
     ⟨(blockIndex 4), (blockIndex 146), mark4, mark146, template19, [
       (EN.Certificate.SharedKeys.v12210, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 147), mark4, mark147, template19, [
       (EN.Certificate.SharedKeys.v12223, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 148), mark4, mark148, template19, [
       (EN.Certificate.SharedKeys.v12210, maskMove33)]⟩,
     ⟨(blockIndex 4), (blockIndex 149), mark4, mark149, template19, [
       (EN.Certificate.SharedKeys.v12229, maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 150), mark4, mark150, template19, [
       (EN.Certificate.SharedKeys.v12217, maskMove37)]⟩,
     ⟨(blockIndex 4), (blockIndex 151), mark4, mark151, template19, [
       (EN.Certificate.SharedKeys.v12229, maskMove33)]⟩,
     ⟨(blockIndex 4), (blockIndex 152), mark4, mark152, template20, [
       (EN.Certificate.SharedKeys.v02108, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 153), mark4, mark153, template21, [
       (EN.Certificate.SharedKeys.v08623, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 154), mark4, mark154, template20, [
       (EN.Certificate.SharedKeys.v02129, maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 155), mark4, mark155, template21, [
       (EN.Certificate.SharedKeys.v08636, maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 156), mark4, mark156, template20, [
       (EN.Certificate.SharedKeys.v02182, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 157), mark4, mark157, template21, [
       (EN.Certificate.SharedKeys.v08563, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 158), mark4, mark158, template20, [
       (EN.Certificate.SharedKeys.v02219, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 159), mark4, mark159, template21, [
       (EN.Certificate.SharedKeys.v08609, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 160), mark4, mark160, template20, [
       (EN.Certificate.SharedKeys.v02240, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 161), mark4, mark161, template21, [
       (EN.Certificate.SharedKeys.v08643, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 162), mark4, mark162, template20, [
       (EN.Certificate.SharedKeys.v02261, maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 163), mark4, mark163, template21, [
       (EN.Certificate.SharedKeys.v08650, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 164), mark4, mark164, template21, [
       (EN.Certificate.SharedKeys.v08589, maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 165), mark4, mark165, template22, [
       (EN.Certificate.SharedKeys.v12395, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 166), mark4, mark166, template22, [
       (EN.Certificate.SharedKeys.v12401, maskMove42)]⟩,
     ⟨(blockIndex 4), (blockIndex 167), mark4, mark167, template22, [
       (EN.Certificate.SharedKeys.v12365, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 168), mark4, mark168, template22, [
       (EN.Certificate.SharedKeys.v12365, maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 169), mark4, mark169, template22, [
       (EN.Certificate.SharedKeys.v12428, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 170), mark4, mark170, template22, [
       (EN.Certificate.SharedKeys.v12434, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 171), mark4, mark171, template22, [
       (EN.Certificate.SharedKeys.v12440, maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 172), mark4, mark172, template22, [
       (EN.Certificate.SharedKeys.v12417, maskMove40)]⟩] (by checked_rfl)

end Representatives0800

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0832


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 173), mark4, mark173, template23, [
      (EN.Certificate.SharedKeys.v09869, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 174), mark4, mark174, template23, [
       (EN.Certificate.SharedKeys.v09953, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 175), mark4, mark175, template23, [
       (EN.Certificate.SharedKeys.v09967, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 176), mark4, mark176, template23, [
       (EN.Certificate.SharedKeys.v09820, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 177), mark4, mark177, template23, [
       (EN.Certificate.SharedKeys.v09946, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 178), mark4, mark178, template23, [
       (EN.Certificate.SharedKeys.v09911, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 179), mark4, mark179, template23, [
       (EN.Certificate.SharedKeys.v09960, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 180), mark4, mark180, template23, [
       (EN.Certificate.SharedKeys.v09974, maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 181), mark4, mark181, template24, [
       (EN.Certificate.SharedKeys.v12657, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 182), mark4, mark182, template24, [
       (EN.Certificate.SharedKeys.v12696, maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 183), mark4, mark183, template24, [
       (EN.Certificate.SharedKeys.v12724, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 184), mark4, mark184, template24, [
       (EN.Certificate.SharedKeys.v12632, maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 185), mark4, mark185, template24, [
       (EN.Certificate.SharedKeys.v12607, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 186), mark4, mark186, template24, [
       (EN.Certificate.SharedKeys.v12710, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 187), mark4, mark187, template24, [
       (EN.Certificate.SharedKeys.v12678, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 188), mark4, mark188, template24, [
       (EN.Certificate.SharedKeys.v12717, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 189), mark4, mark189, template24, [
       (EN.Certificate.SharedKeys.v12728, maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 190), mark4, mark190, template25, [
       (EN.Certificate.SharedKeys.v09988, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 191), mark4, mark191, template25, [
       (EN.Certificate.SharedKeys.v09883, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 192), mark4, mark192, template25, [
       (EN.Certificate.SharedKeys.v10016, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 193), mark4, mark193, template25, [
       (EN.Certificate.SharedKeys.v09834, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 194), mark4, mark194, template25, [
       (EN.Certificate.SharedKeys.v10009, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 195), mark4, mark195, template25, [
       (EN.Certificate.SharedKeys.v09960, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 196), mark4, mark196, template25, [
       (EN.Certificate.SharedKeys.v09925, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 197), mark4, mark197, template25, [
       (EN.Certificate.SharedKeys.v10023, maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 198), mark4, mark198, template26, [
       (EN.Certificate.SharedKeys.v12703, maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 199), mark4, mark199, template26, [
       (EN.Certificate.SharedKeys.v12664, maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 200), mark4, mark200, template26, [
       (EN.Certificate.SharedKeys.v12728, maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 201), mark4, mark201, template26, [
       (EN.Certificate.SharedKeys.v12639, maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 202), mark4, mark202, template26, [
       (EN.Certificate.SharedKeys.v12621, maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 203), mark4, mark203, template26, [
       (EN.Certificate.SharedKeys.v12735, maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 204), mark4, mark204, template26, [
       (EN.Certificate.SharedKeys.v12717, maskMove49)]⟩] (by checked_rfl)

end Representatives0832

namespace Representatives0864


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 205), mark4, mark205, template26, [
      (EN.Certificate.SharedKeys.v12689, maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 206), mark4, mark206, template26, [
       (EN.Certificate.SharedKeys.v12742, maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 207), mark4, mark207, template27, [
       (EN.Certificate.SharedKeys.v11008, maskMove50)]⟩,
     ⟨(blockIndex 4), (blockIndex 208), mark4, mark208, template27, [
       (EN.Certificate.SharedKeys.v11026, maskMove51)]⟩,
     ⟨(blockIndex 4), (blockIndex 209), mark4, mark209, template27, [
       (EN.Certificate.SharedKeys.v11058, maskMove50)]⟩,
     ⟨(blockIndex 4), (blockIndex 210), mark4, mark210, template27, [
       (EN.Certificate.SharedKeys.v10983, maskMove50)]⟩,
     ⟨(blockIndex 4), (blockIndex 211), mark4, mark211, template27, [
       (EN.Certificate.SharedKeys.v11047, maskMove50)]⟩,
     ⟨(blockIndex 4), (blockIndex 212), mark4, mark212, template27, [
       (EN.Certificate.SharedKeys.v11008, maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 213), mark4, mark213, template27, [
       (EN.Certificate.SharedKeys.v11053, maskMove50)]⟩,
     ⟨(blockIndex 4), (blockIndex 214), mark4, mark214, template27, [
       (EN.Certificate.SharedKeys.v11026, maskMove53)]⟩,
     ⟨(blockIndex 4), (blockIndex 215), mark4, mark215, template27, [
       (EN.Certificate.SharedKeys.v11058, maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 216), mark4, mark216, template28, [
       (EN.Certificate.SharedKeys.v13426, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 217), mark4, mark217, template28, [
       (EN.Certificate.SharedKeys.v13436, maskMove59)]⟩,
     ⟨(blockIndex 4), (blockIndex 218), mark4, mark218, template28, [
       (EN.Certificate.SharedKeys.v13454, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 219), mark4, mark219, template28, [
       (EN.Certificate.SharedKeys.v13410, maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 220), mark4, mark220, template28, [
       (EN.Certificate.SharedKeys.v13401, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 221), mark4, mark221, template28, [
       (EN.Certificate.SharedKeys.v13443, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 222), mark4, mark222, template28, [
       (EN.Certificate.SharedKeys.v13426, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 223), mark4, mark223, template28, [
       (EN.Certificate.SharedKeys.v13449, maskMove58)]⟩,
     ⟨(blockIndex 4), (blockIndex 224), mark4, mark224, template28, [
       (EN.Certificate.SharedKeys.v13436, maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 225), mark4, mark225, template28, [
       (EN.Certificate.SharedKeys.v13454, maskMove60)]⟩,
     ⟨(blockIndex 4), (blockIndex 226), mark4, mark226, template29, [
       (EN.Certificate.SharedKeys.v12780, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 227), mark4, mark227, template29, [
       (EN.Certificate.SharedKeys.v12785, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 228), mark4, mark228, template29, [
       (EN.Certificate.SharedKeys.v12766, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 229), mark4, mark229, template29, [
       (EN.Certificate.SharedKeys.v12789, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 230), mark4, mark230, template29, [
       (EN.Certificate.SharedKeys.v12746, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 231), mark4, mark231, template29, [
       (EN.Certificate.SharedKeys.v12753, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 232), mark4, mark232, template29, [
       (EN.Certificate.SharedKeys.v12759, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 233), mark4, mark233, template29, [
       (EN.Certificate.SharedKeys.v12773, maskMove64)]⟩,
     ⟨(blockIndex 4), (blockIndex 234), mark4, mark234, template30, [
       (EN.Certificate.SharedKeys.v12908, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 235), mark4, mark235, template30, [
       (EN.Certificate.SharedKeys.v12915, maskMove67)]⟩,
     ⟨(blockIndex 4), (blockIndex 236), mark4, mark236, template30, [
       (EN.Certificate.SharedKeys.v12947, maskMove66)]⟩] (by checked_rfl)

end Representatives0864

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0896


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 237), mark4, mark237, template30, [
      (EN.Certificate.SharedKeys.v12861, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 238), mark4, mark238, template30, [
       (EN.Certificate.SharedKeys.v13017, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 239), mark4, mark239, template30, [
       (EN.Certificate.SharedKeys.v13004, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 240), mark4, mark240, template30, [
       (EN.Certificate.SharedKeys.v13011, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 241), mark4, mark241, template30, [
       (EN.Certificate.SharedKeys.v12972, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 242), mark4, mark242, template30, [
       (EN.Certificate.SharedKeys.v12991, maskMove66)]⟩,
     ⟨(blockIndex 4), (blockIndex 243), mark4, mark243, template31, [
       (EN.Certificate.SharedKeys.v13498, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 244), mark4, mark244, template31, [
       (EN.Certificate.SharedKeys.v13545, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 245), mark4, mark245, template31, [
       (EN.Certificate.SharedKeys.v13578, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 246), mark4, mark246, template31, [
       (EN.Certificate.SharedKeys.v13606, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 247), mark4, mark247, template31, [
       (EN.Certificate.SharedKeys.v13599, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 248), mark4, mark248, template31, [
       (EN.Certificate.SharedKeys.v13505, maskMove69)]⟩,
     ⟨(blockIndex 4), (blockIndex 249), mark4, mark249, template31, [
       (EN.Certificate.SharedKeys.v13611, maskMove68)]⟩,
     ⟨(blockIndex 4), (blockIndex 250), mark4, mark250, template31, [
       (EN.Certificate.SharedKeys.v13552, maskMove69)]⟩,
     ⟨(blockIndex 4), (blockIndex 251), mark4, mark251, template31, [
       (EN.Certificate.SharedKeys.v13585, maskMove69)]⟩,
     ⟨(blockIndex 4), (blockIndex 252), mark4, mark252, template32, [
       (EN.Certificate.SharedKeys.v13701, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 253), mark4, mark253, template32, [
       (EN.Certificate.SharedKeys.v13748, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 254), mark4, mark254, template32, [
       (EN.Certificate.SharedKeys.v13781, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 255), mark4, mark255, template32, [
       (EN.Certificate.SharedKeys.v13649, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 256), mark4, mark256, template32, [
       (EN.Certificate.SharedKeys.v13809, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 257), mark4, mark257, template32, [
       (EN.Certificate.SharedKeys.v13802, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 258), mark4, mark258, template32, [
       (EN.Certificate.SharedKeys.v13708, maskMove71)]⟩,
     ⟨(blockIndex 4), (blockIndex 259), mark4, mark259, template32, [
       (EN.Certificate.SharedKeys.v13814, maskMove70)]⟩,
     ⟨(blockIndex 4), (blockIndex 260), mark4, mark260, template32, [
       (EN.Certificate.SharedKeys.v13755, maskMove71)]⟩,
     ⟨(blockIndex 4), (blockIndex 261), mark4, mark261, template32, [
       (EN.Certificate.SharedKeys.v13788, maskMove71)]⟩,
     ⟨(blockIndex 4), (blockIndex 262), mark4, mark262, template33, [
       (EN.Certificate.SharedKeys.v13559, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 263), mark4, mark263, template33, [
       (EN.Certificate.SharedKeys.v13512, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 264), mark4, mark264, template33, [
       (EN.Certificate.SharedKeys.v13592, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 265), mark4, mark265, template33, [
       (EN.Certificate.SharedKeys.v13611, maskMove73)]⟩,
     ⟨(blockIndex 4), (blockIndex 266), mark4, mark266, template33, [
       (EN.Certificate.SharedKeys.v13618, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 267), mark4, mark267, template33, [
       (EN.Certificate.SharedKeys.v13611, maskMove72)]⟩,
     ⟨(blockIndex 4), (blockIndex 268), mark4, mark268, template33, [
       (EN.Certificate.SharedKeys.v13512, maskMove73)]⟩] (by checked_rfl)

end Representatives0896

namespace Representatives0928


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 269), mark4, mark269, template33, [
      (EN.Certificate.SharedKeys.v13559, maskMove73)]⟩,
     ⟨(blockIndex 4), (blockIndex 270), mark4, mark270, template33, [
       (EN.Certificate.SharedKeys.v13592, maskMove73)]⟩,
     ⟨(blockIndex 4), (blockIndex 271), mark4, mark271, template34, [
       (EN.Certificate.SharedKeys.v13762, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 272), mark4, mark272, template34, [
       (EN.Certificate.SharedKeys.v13715, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 273), mark4, mark273, template34, [
       (EN.Certificate.SharedKeys.v13795, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 274), mark4, mark274, template34, [
       (EN.Certificate.SharedKeys.v13656, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 275), mark4, mark275, template34, [
       (EN.Certificate.SharedKeys.v13814, maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 276), mark4, mark276, template34, [
       (EN.Certificate.SharedKeys.v13821, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 277), mark4, mark277, template34, [
       (EN.Certificate.SharedKeys.v13814, maskMove74)]⟩,
     ⟨(blockIndex 4), (blockIndex 278), mark4, mark278, template34, [
       (EN.Certificate.SharedKeys.v13715, maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 279), mark4, mark279, template34, [
       (EN.Certificate.SharedKeys.v13762, maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 280), mark4, mark280, template34, [
       (EN.Certificate.SharedKeys.v13795, maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 281), mark4, mark281, template35, [
       (EN.Certificate.SharedKeys.v13992, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 282), mark4, mark282, template35, [
       (EN.Certificate.SharedKeys.v13999, maskMove77)]⟩,
     ⟨(blockIndex 4), (blockIndex 283), mark4, mark283, template35, [
       (EN.Certificate.SharedKeys.v14018, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 284), mark4, mark284, template35, [
       (EN.Certificate.SharedKeys.v14031, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 285), mark4, mark285, template35, [
       (EN.Certificate.SharedKeys.v14038, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 286), mark4, mark286, template35, [
       (EN.Certificate.SharedKeys.v13881, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 287), mark4, mark287, template35, [
       (EN.Certificate.SharedKeys.v14045, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 288), mark4, mark288, template35, [
       (EN.Certificate.SharedKeys.v13888, maskMove77)]⟩,
     ⟨(blockIndex 4), (blockIndex 289), mark4, mark289, template35, [
       (EN.Certificate.SharedKeys.v13926, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 290), mark4, mark290, template35, [
       (EN.Certificate.SharedKeys.v13958, maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 291), mark4, mark291, template36, [
       (EN.Certificate.SharedKeys.v14268, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 292), mark4, mark292, template36, [
       (EN.Certificate.SharedKeys.v14275, maskMove79)]⟩,
     ⟨(blockIndex 4), (blockIndex 293), mark4, mark293, template36, [
       (EN.Certificate.SharedKeys.v14294, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 294), mark4, mark294, template36, [
       (EN.Certificate.SharedKeys.v14095, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 295), mark4, mark295, template36, [
       (EN.Certificate.SharedKeys.v14307, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 296), mark4, mark296, template36, [
       (EN.Certificate.SharedKeys.v14314, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 297), mark4, mark297, template36, [
       (EN.Certificate.SharedKeys.v14157, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 298), mark4, mark298, template36, [
       (EN.Certificate.SharedKeys.v14321, maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 299), mark4, mark299, template36, [
       (EN.Certificate.SharedKeys.v14164, maskMove79)]⟩,
     ⟨(blockIndex 4), (blockIndex 300), mark4, mark300, template36, [
       (EN.Certificate.SharedKeys.v14202, maskMove78)]⟩] (by checked_rfl)

end Representatives0928

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives0960


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 301), mark4, mark301, template36, [
      (EN.Certificate.SharedKeys.v14234, maskMove78)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), mark6, mark6, template37, [
       (EN.Certificate.SharedKeys.v02048, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 7), mark6, mark7, template38, [
       (EN.Certificate.SharedKeys.v04565, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), mark6, mark8, template37, [
       (EN.Certificate.SharedKeys.v02064, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), mark6, mark9, template38, [
       (EN.Certificate.SharedKeys.v04570, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 10), mark6, mark10, template37, [
       (EN.Certificate.SharedKeys.v02085, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 11), mark6, mark11, template38, [
       (EN.Certificate.SharedKeys.v04577, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), mark6, mark12, template38, [
       (EN.Certificate.SharedKeys.v04577, maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), mark6, mark13, template37, [
       (EN.Certificate.SharedKeys.v02106, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), mark6, mark14, template38, [
       (EN.Certificate.SharedKeys.v04583, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), mark6, mark15, template37, [
       (EN.Certificate.SharedKeys.v02127, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), mark6, mark16, template38, [
       (EN.Certificate.SharedKeys.v04589, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), mark6, mark17, template37, [
       (EN.Certificate.SharedKeys.v02148, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), mark6, mark18, template38, [
       (EN.Certificate.SharedKeys.v04595, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), mark6, mark19, template39, [
       (EN.Certificate.SharedKeys.v02047, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), mark6, mark20, template40, [
       (EN.Certificate.SharedKeys.v05218, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), mark6, mark21, template39, [
       (EN.Certificate.SharedKeys.v02063, maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), mark6, mark22, template40, [
       (EN.Certificate.SharedKeys.v05246, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 23), mark6, mark23, template39, [
       (EN.Certificate.SharedKeys.v02084, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 24), mark6, mark24, template40, [
       (EN.Certificate.SharedKeys.v05253, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), mark6, mark25, template39, [
       (EN.Certificate.SharedKeys.v02105, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), mark6, mark26, template40, [
       (EN.Certificate.SharedKeys.v05225, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), mark6, mark27, template39, [
       (EN.Certificate.SharedKeys.v02126, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), mark6, mark28, template40, [
       (EN.Certificate.SharedKeys.v05232, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 29), mark6, mark29, template40, [
       (EN.Certificate.SharedKeys.v05239, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 30), mark6, mark30, template39, [
       (EN.Certificate.SharedKeys.v02147, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), mark6, mark31, template40, [
       (EN.Certificate.SharedKeys.v05260, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), mark6, mark32, template41, [
       (EN.Certificate.SharedKeys.v06409, maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), mark6, mark33, template41, [
       (EN.Certificate.SharedKeys.v06416, maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 34), mark6, mark34, template41, [
       (EN.Certificate.SharedKeys.v06430, maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), mark6, mark35, template41, [
       (EN.Certificate.SharedKeys.v06423, maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), mark6, mark36, template41, [
       (EN.Certificate.SharedKeys.v06437, maskMove7)]⟩] (by checked_rfl)

end Representatives0960

namespace Representatives0992


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 37), mark6, mark37, template41, [
      (EN.Certificate.SharedKeys.v06444, maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 38), mark6, mark38, template41, [
       (EN.Certificate.SharedKeys.v06451, maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), mark6, mark39, template41, [
       (EN.Certificate.SharedKeys.v06458, maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 40), mark6, mark40, template42, [
       (EN.Certificate.SharedKeys.v02046, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), mark6, mark41, template43, [
       (EN.Certificate.SharedKeys.v05372, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), mark6, mark42, template42, [
       (EN.Certificate.SharedKeys.v02063, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), mark6, mark43, template43, [
       (EN.Certificate.SharedKeys.v05246, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), mark6, mark44, template42, [
       (EN.Certificate.SharedKeys.v02083, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), mark6, mark45, template43, [
       (EN.Certificate.SharedKeys.v05379, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), mark6, mark46, template42, [
       (EN.Certificate.SharedKeys.v02104, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), mark6, mark47, template43, [
       (EN.Certificate.SharedKeys.v05288, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), mark6, mark48, template42, [
       (EN.Certificate.SharedKeys.v02125, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), mark6, mark49, template43, [
       (EN.Certificate.SharedKeys.v05386, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), mark6, mark50, template42, [
       (EN.Certificate.SharedKeys.v02146, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), mark6, mark51, template43, [
       (EN.Certificate.SharedKeys.v05323, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), mark6, mark52, template43, [
       (EN.Certificate.SharedKeys.v05351, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), mark6, mark53, template44, [
       (EN.Certificate.SharedKeys.v06465, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), mark6, mark54, template44, [
       (EN.Certificate.SharedKeys.v06416, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), mark6, mark55, template44, [
       (EN.Certificate.SharedKeys.v06479, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), mark6, mark56, template44, [
       (EN.Certificate.SharedKeys.v06472, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), mark6, mark57, template44, [
       (EN.Certificate.SharedKeys.v06486, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), mark6, mark58, template44, [
       (EN.Certificate.SharedKeys.v06507, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), mark6, mark59, template44, [
       (EN.Certificate.SharedKeys.v06493, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), mark6, mark60, template44, [
       (EN.Certificate.SharedKeys.v06500, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), mark6, mark61, template45, [
       (EN.Certificate.SharedKeys.v07500, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), mark6, mark62, template45, [
       (EN.Certificate.SharedKeys.v07513, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), mark6, mark63, template45, [
       (EN.Certificate.SharedKeys.v07525, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), mark6, mark64, template45, [
       (EN.Certificate.SharedKeys.v07482, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), mark6, mark65, template45, [
       (EN.Certificate.SharedKeys.v07507, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), mark6, mark66, template45, [
       (EN.Certificate.SharedKeys.v07507, maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), mark6, mark67, template45, [
       (EN.Certificate.SharedKeys.v07519, maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), mark6, mark68, template45, [
       (EN.Certificate.SharedKeys.v07519, maskMove11)]⟩] (by checked_rfl)

end Representatives0992

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10048


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 87), mark73, mark87, template237, [
      (EN.Certificate.SharedKeys.v22602, maskMove155), (EN.Certificate.SharedKeys.v30362,
      maskMove883)]⟩,
     ⟨(blockIndex 73), (blockIndex 90), mark73, mark90, template237, [
       (EN.Certificate.SharedKeys.v22606, maskMove155), (EN.Certificate.SharedKeys.v30364,
       maskMove883)]⟩,
     ⟨(blockIndex 73), (blockIndex 91), mark73, mark91, template238, [
       (EN.Certificate.SharedKeys.v23084, maskMove159), (EN.Certificate.SharedKeys.v30678,
       maskMove889)]⟩,
     ⟨(blockIndex 73), (blockIndex 93), mark73, mark93, template238, [
       (EN.Certificate.SharedKeys.v23103, maskMove159), (EN.Certificate.SharedKeys.v30691,
       maskMove889)]⟩,
     ⟨(blockIndex 73), (blockIndex 94), mark73, mark94, template238, [
       (EN.Certificate.SharedKeys.v23098, maskMove159), (EN.Certificate.SharedKeys.v30685,
       maskMove889)]⟩,
     ⟨(blockIndex 73), (blockIndex 95), mark73, mark95, template238, [
       (EN.Certificate.SharedKeys.v23114, maskMove159), (EN.Certificate.SharedKeys.v30709,
       maskMove889)]⟩,
     ⟨(blockIndex 73), (blockIndex 96), mark73, mark96, template238, [
       (EN.Certificate.SharedKeys.v23108, maskMove159), (EN.Certificate.SharedKeys.v30706,
       maskMove889)]⟩,
     ⟨(blockIndex 73), (blockIndex 98), mark73, mark98, template238, [
       (EN.Certificate.SharedKeys.v23112, maskMove159), (EN.Certificate.SharedKeys.v30708,
       maskMove889)]⟩,
     ⟨(blockIndex 73), (blockIndex 99), mark73, mark99, template239, [
       (EN.Certificate.SharedKeys.v26778, maskMove162), (EN.Certificate.SharedKeys.v36820,
       maskMove893)]⟩,
     ⟨(blockIndex 73), (blockIndex 100), mark73, mark100, template239, [
       (EN.Certificate.SharedKeys.v26788, maskMove162), (EN.Certificate.SharedKeys.v36828,
       maskMove893)]⟩,
     ⟨(blockIndex 73), (blockIndex 101), mark73, mark101, template239, [
       (EN.Certificate.SharedKeys.v26805, maskMove162), (EN.Certificate.SharedKeys.v36837,
       maskMove893)]⟩,
     ⟨(blockIndex 73), (blockIndex 102), mark73, mark102, template239, [
       (EN.Certificate.SharedKeys.v26818, maskMove162), (EN.Certificate.SharedKeys.v36842,
       maskMove893)]⟩,
     ⟨(blockIndex 73), (blockIndex 103), mark73, mark103, template239, [
       (EN.Certificate.SharedKeys.v26812, maskMove162), (EN.Certificate.SharedKeys.v36845,
       maskMove893)]⟩,
     ⟨(blockIndex 73), (blockIndex 104), mark73, mark104, template239, [
       (EN.Certificate.SharedKeys.v26820, maskMove162), (EN.Certificate.SharedKeys.v36843,
       maskMove893)]⟩,
     ⟨(blockIndex 73), (blockIndex 105), mark73, mark105, template239, [
       (EN.Certificate.SharedKeys.v26821, maskMove162), (EN.Certificate.SharedKeys.v36847,
       maskMove893)]⟩,
     ⟨(blockIndex 73), (blockIndex 106), mark73, mark106, template239, [
       (EN.Certificate.SharedKeys.v26822, maskMove162), (EN.Certificate.SharedKeys.v36849,
       maskMove893)]⟩,
     ⟨(blockIndex 73), (blockIndex 107), mark73, mark107, template240, [
       (EN.Certificate.SharedKeys.v27123, maskMove164), (EN.Certificate.SharedKeys.v36913,
       maskMove899)]⟩,
     ⟨(blockIndex 73), (blockIndex 108), mark73, mark108, template240, [
       (EN.Certificate.SharedKeys.v27134, maskMove164), (EN.Certificate.SharedKeys.v36922,
       maskMove899)]⟩,
     ⟨(blockIndex 73), (blockIndex 109), mark73, mark109, template240, [
       (EN.Certificate.SharedKeys.v27161, maskMove164), (EN.Certificate.SharedKeys.v36938,
       maskMove899)]⟩,
     ⟨(blockIndex 73), (blockIndex 110), mark73, mark110, template240, [
       (EN.Certificate.SharedKeys.v27144, maskMove164), (EN.Certificate.SharedKeys.v36923,
       maskMove900)]⟩,
     ⟨(blockIndex 73), (blockIndex 111), mark73, mark111, template240, [
       (EN.Certificate.SharedKeys.v27168, maskMove164), (EN.Certificate.SharedKeys.v36943,
       maskMove899)]⟩,
     ⟨(blockIndex 73), (blockIndex 112), mark73, mark112, template240, [
       (EN.Certificate.SharedKeys.v27169, maskMove164), (EN.Certificate.SharedKeys.v36946,
       maskMove899)]⟩,
     ⟨(blockIndex 73), (blockIndex 113), mark73, mark113, template240, [
       (EN.Certificate.SharedKeys.v27170, maskMove164), (EN.Certificate.SharedKeys.v36944,
       maskMove899)]⟩,
     ⟨(blockIndex 73), (blockIndex 114), mark73, mark114, template240, [
       (EN.Certificate.SharedKeys.v27172, maskMove164), (EN.Certificate.SharedKeys.v36948,
       maskMove899)]⟩,
     ⟨(blockIndex 73), (blockIndex 115), mark73, mark115, template240, [
       (EN.Certificate.SharedKeys.v27174, maskMove164), (EN.Certificate.SharedKeys.v36950,
       maskMove899)]⟩,
     ⟨(blockIndex 73), (blockIndex 133), mark73, mark133, template243, [
       (EN.Certificate.SharedKeys.v30943, maskMove202), (EN.Certificate.SharedKeys.v37928,
       maskMove933)]⟩,
     ⟨(blockIndex 73), (blockIndex 135), mark73, mark135, template243, [
       (EN.Certificate.SharedKeys.v30956, maskMove202), (EN.Certificate.SharedKeys.v37946,
       maskMove933)]⟩,
     ⟨(blockIndex 73), (blockIndex 136), mark73, mark136, template243, [
       (EN.Certificate.SharedKeys.v30960, maskMove202), (EN.Certificate.SharedKeys.v37952,
       maskMove933)]⟩,
     ⟨(blockIndex 73), (blockIndex 137), mark73, mark137, template243, [
       (EN.Certificate.SharedKeys.v30961, maskMove202), (EN.Certificate.SharedKeys.v37955,
       maskMove933)]⟩,
     ⟨(blockIndex 73), (blockIndex 138), mark73, mark138, template243, [
       (EN.Certificate.SharedKeys.v30961, maskMove203), (EN.Certificate.SharedKeys.v37953,
       maskMove933)]⟩,
     ⟨(blockIndex 73), (blockIndex 141), mark73, mark141, template243, [
       (EN.Certificate.SharedKeys.v30963, maskMove202), (EN.Certificate.SharedKeys.v37957,
       maskMove933)]⟩,
     ⟨(blockIndex 73), (blockIndex 142), mark73, mark142, template244, [
       (EN.Certificate.SharedKeys.v31100, maskMove208), (EN.Certificate.SharedKeys.v37983,
       maskMove945)]⟩] (by checked_rfl)

end Representatives10048

namespace Representatives10080


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 144), mark73, mark144, template244, [
      (EN.Certificate.SharedKeys.v31124, maskMove208), (EN.Certificate.SharedKeys.v37995,
      maskMove945)]⟩,
     ⟨(blockIndex 73), (blockIndex 145), mark73, mark145, template244, [
       (EN.Certificate.SharedKeys.v31111, maskMove208), (EN.Certificate.SharedKeys.v37986,
       maskMove948)]⟩,
     ⟨(blockIndex 73), (blockIndex 146), mark73, mark146, template244, [
       (EN.Certificate.SharedKeys.v31129, maskMove208), (EN.Certificate.SharedKeys.v37998,
       maskMove945)]⟩,
     ⟨(blockIndex 73), (blockIndex 147), mark73, mark147, template244, [
       (EN.Certificate.SharedKeys.v31131, maskMove208), (EN.Certificate.SharedKeys.v38001,
       maskMove945)]⟩,
     ⟨(blockIndex 73), (blockIndex 148), mark73, mark148, template244, [
       (EN.Certificate.SharedKeys.v31130, maskMove208), (EN.Certificate.SharedKeys.v37999,
       maskMove945)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), mark73, mark151, template244, [
       (EN.Certificate.SharedKeys.v31133, maskMove208), (EN.Certificate.SharedKeys.v38003,
       maskMove945)]⟩,
     ⟨(blockIndex 73), (blockIndex 152), mark73, mark152, template245, [
       (EN.Certificate.SharedKeys.v08936, maskMove14)]⟩,
     ⟨(blockIndex 73), (blockIndex 153), mark73, mark153, template246, [
       (EN.Certificate.SharedKeys.v28102, maskMove298), (EN.Certificate.SharedKeys.v37010,
       maskMove1055)]⟩,
     ⟨(blockIndex 73), (blockIndex 156), mark73, mark156, template245, [
       (EN.Certificate.SharedKeys.v09009, maskMove14)]⟩,
     ⟨(blockIndex 73), (blockIndex 157), mark73, mark157, template246, [
       (EN.Certificate.SharedKeys.v28105, maskMove298), (EN.Certificate.SharedKeys.v37013,
       maskMove1055)]⟩,
     ⟨(blockIndex 73), (blockIndex 158), mark73, mark158, template245, [
       (EN.Certificate.SharedKeys.v09029, maskMove14)]⟩,
     ⟨(blockIndex 73), (blockIndex 159), mark73, mark159, template246, [
       (EN.Certificate.SharedKeys.v28101, maskMove298), (EN.Certificate.SharedKeys.v37009,
       maskMove1055)]⟩,
     ⟨(blockIndex 73), (blockIndex 160), mark73, mark160, template245, [
       (EN.Certificate.SharedKeys.v09042, maskMove14)]⟩,
     ⟨(blockIndex 73), (blockIndex 161), mark73, mark161, template246, [
       (EN.Certificate.SharedKeys.v28104, maskMove298), (EN.Certificate.SharedKeys.v37011,
       maskMove1055)]⟩,
     ⟨(blockIndex 73), (blockIndex 164), mark73, mark164, template246, [
       (EN.Certificate.SharedKeys.v28106, maskMove298), (EN.Certificate.SharedKeys.v37014,
       maskMove1055)]⟩,
     ⟨(blockIndex 73), (blockIndex 165), mark73, mark165, template247, [
       (EN.Certificate.SharedKeys.v32553, maskMove306), (EN.Certificate.SharedKeys.v38197,
       maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 167), mark73, mark167, template247, [
       (EN.Certificate.SharedKeys.v32556, maskMove306), (EN.Certificate.SharedKeys.v38212,
       maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 168), mark73, mark168, template247, [
       (EN.Certificate.SharedKeys.v32556, maskMove307), (EN.Certificate.SharedKeys.v38188,
       maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 169), mark73, mark169, template247, [
       (EN.Certificate.SharedKeys.v32552, maskMove306), (EN.Certificate.SharedKeys.v38224,
       maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 170), mark73, mark170, template247, [
       (EN.Certificate.SharedKeys.v32555, maskMove306), (EN.Certificate.SharedKeys.v38226,
       maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 172), mark73, mark172, template247, [
       (EN.Certificate.SharedKeys.v32558, maskMove306), (EN.Certificate.SharedKeys.v38221,
       maskMove1060)]⟩,
     ⟨(blockIndex 73), (blockIndex 173), mark73, mark173, template248, [
       (EN.Certificate.SharedKeys.v28710, maskMove311), (EN.Certificate.SharedKeys.v37128,
       maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 174), mark73, mark174, template248, [
       (EN.Certificate.SharedKeys.v28714, maskMove311), (EN.Certificate.SharedKeys.v37132,
       maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 175), mark73, mark175, template248, [
       (EN.Certificate.SharedKeys.v28717, maskMove311), (EN.Certificate.SharedKeys.v37136,
       maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 176), mark73, mark176, template248, [
       (EN.Certificate.SharedKeys.v28709, maskMove311), (EN.Certificate.SharedKeys.v37127,
       maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 177), mark73, mark177, template248, [
       (EN.Certificate.SharedKeys.v28713, maskMove311), (EN.Certificate.SharedKeys.v37131,
       maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 178), mark73, mark178, template248, [
       (EN.Certificate.SharedKeys.v28712, maskMove311), (EN.Certificate.SharedKeys.v37129,
       maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 179), mark73, mark179, template248, [
       (EN.Certificate.SharedKeys.v28716, maskMove311), (EN.Certificate.SharedKeys.v37134,
       maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 180), mark73, mark180, template248, [
       (EN.Certificate.SharedKeys.v28718, maskMove311), (EN.Certificate.SharedKeys.v37138,
       maskMove1063)]⟩,
     ⟨(blockIndex 73), (blockIndex 181), mark73, mark181, template249, [
       (EN.Certificate.SharedKeys.v32775, maskMove314), (EN.Certificate.SharedKeys.v38748,
       maskMove1066)]⟩,
     ⟨(blockIndex 73), (blockIndex 182), mark73, mark182, template249, [
       (EN.Certificate.SharedKeys.v32779, maskMove314), (EN.Certificate.SharedKeys.v38752,
       maskMove1066)]⟩,
     ⟨(blockIndex 73), (blockIndex 183), mark73, mark183, template249, [
       (EN.Certificate.SharedKeys.v32783, maskMove314), (EN.Certificate.SharedKeys.v38757,
       maskMove1066)]⟩] (by checked_rfl)

end Representatives10080

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10112


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 184), mark73, mark184, template249, [
      (EN.Certificate.SharedKeys.v32782, maskMove314), (EN.Certificate.SharedKeys.v38755,
      maskMove1066)]⟩,
     ⟨(blockIndex 73), (blockIndex 185), mark73, mark185, template249, [
       (EN.Certificate.SharedKeys.v32774, maskMove314), (EN.Certificate.SharedKeys.v38747,
       maskMove1066)]⟩,
     ⟨(blockIndex 73), (blockIndex 186), mark73, mark186, template249, [
       (EN.Certificate.SharedKeys.v32778, maskMove314), (EN.Certificate.SharedKeys.v38751,
       maskMove1066)]⟩,
     ⟨(blockIndex 73), (blockIndex 187), mark73, mark187, template249, [
       (EN.Certificate.SharedKeys.v32776, maskMove314), (EN.Certificate.SharedKeys.v38749,
       maskMove1066)]⟩,
     ⟨(blockIndex 73), (blockIndex 188), mark73, mark188, template249, [
       (EN.Certificate.SharedKeys.v32781, maskMove314), (EN.Certificate.SharedKeys.v38754,
       maskMove1066)]⟩,
     ⟨(blockIndex 73), (blockIndex 189), mark73, mark189, template249, [
       (EN.Certificate.SharedKeys.v32785, maskMove314), (EN.Certificate.SharedKeys.v38759,
       maskMove1066)]⟩,
     ⟨(blockIndex 73), (blockIndex 207), mark73, mark207, template252, [
       (EN.Certificate.SharedKeys.v29943, maskMove347), (EN.Certificate.SharedKeys.v37512,
       maskMove1100)]⟩,
     ⟨(blockIndex 73), (blockIndex 209), mark73, mark209, template252, [
       (EN.Certificate.SharedKeys.v29947, maskMove347), (EN.Certificate.SharedKeys.v37516,
       maskMove1100)]⟩,
     ⟨(blockIndex 73), (blockIndex 210), mark73, mark210, template252, [
       (EN.Certificate.SharedKeys.v29942, maskMove347), (EN.Certificate.SharedKeys.v37511,
       maskMove1100)]⟩,
     ⟨(blockIndex 73), (blockIndex 211), mark73, mark211, template252, [
       (EN.Certificate.SharedKeys.v29946, maskMove347), (EN.Certificate.SharedKeys.v37514,
       maskMove1100)]⟩,
     ⟨(blockIndex 73), (blockIndex 212), mark73, mark212, template252, [
       (EN.Certificate.SharedKeys.v29944, maskMove347), (EN.Certificate.SharedKeys.v37512,
       maskMove1102)]⟩,
     ⟨(blockIndex 73), (blockIndex 215), mark73, mark215, template252, [
       (EN.Certificate.SharedKeys.v29949, maskMove347), (EN.Certificate.SharedKeys.v37516,
       maskMove1102)]⟩,
     ⟨(blockIndex 73), (blockIndex 216), mark73, mark216, template253, [
       (EN.Certificate.SharedKeys.v33878, maskMove357), (EN.Certificate.SharedKeys.v39802,
       maskMove1108)]⟩,
     ⟨(blockIndex 73), (blockIndex 218), mark73, mark218, template253, [
       (EN.Certificate.SharedKeys.v33883, maskMove357), (EN.Certificate.SharedKeys.v39807,
       maskMove1108)]⟩,
     ⟨(blockIndex 73), (blockIndex 219), mark73, mark219, template253, [
       (EN.Certificate.SharedKeys.v33882, maskMove357), (EN.Certificate.SharedKeys.v39805,
       maskMove1108)]⟩,
     ⟨(blockIndex 73), (blockIndex 220), mark73, mark220, template253, [
       (EN.Certificate.SharedKeys.v33877, maskMove357), (EN.Certificate.SharedKeys.v39801,
       maskMove1108)]⟩,
     ⟨(blockIndex 73), (blockIndex 221), mark73, mark221, template253, [
       (EN.Certificate.SharedKeys.v33881, maskMove357), (EN.Certificate.SharedKeys.v39804,
       maskMove1108)]⟩,
     ⟨(blockIndex 73), (blockIndex 222), mark73, mark222, template253, [
       (EN.Certificate.SharedKeys.v33879, maskMove357), (EN.Certificate.SharedKeys.v39802,
       maskMove1110)]⟩,
     ⟨(blockIndex 73), (blockIndex 225), mark73, mark225, template253, [
       (EN.Certificate.SharedKeys.v33885, maskMove357), (EN.Certificate.SharedKeys.v39807,
       maskMove1110)]⟩,
     ⟨(blockIndex 73), (blockIndex 226), mark73, mark226, template254, [
       (EN.Certificate.SharedKeys.v38359, maskMove487), (EN.Certificate.SharedKeys.v39920,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 228), mark73, mark228, template254, [
       (EN.Certificate.SharedKeys.v38374, maskMove487), (EN.Certificate.SharedKeys.v39931,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 229), mark73, mark229, template254, [
       (EN.Certificate.SharedKeys.v38386, maskMove487), (EN.Certificate.SharedKeys.v39934,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 230), mark73, mark230, template254, [
       (EN.Certificate.SharedKeys.v38387, maskMove487), (EN.Certificate.SharedKeys.v39936,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 232), mark73, mark232, template254, [
       (EN.Certificate.SharedKeys.v38379, maskMove487), (EN.Certificate.SharedKeys.v39906,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 233), mark73, mark233, template254, [
       (EN.Certificate.SharedKeys.v38383, maskMove487), (EN.Certificate.SharedKeys.v39913,
       maskMove1245)]⟩,
     ⟨(blockIndex 73), (blockIndex 234), mark73, mark234, template255, [
       (EN.Certificate.SharedKeys.v38410, maskMove491), (EN.Certificate.SharedKeys.v39981,
       maskMove1251)]⟩,
     ⟨(blockIndex 73), (blockIndex 236), mark73, mark236, template255, [
       (EN.Certificate.SharedKeys.v38425, maskMove491), (EN.Certificate.SharedKeys.v39992,
       maskMove1251)]⟩,
     ⟨(blockIndex 73), (blockIndex 237), mark73, mark237, template255, [
       (EN.Certificate.SharedKeys.v38401, maskMove491), (EN.Certificate.SharedKeys.v39950,
       maskMove1251)]⟩,
     ⟨(blockIndex 73), (blockIndex 238), mark73, mark238, template255, [
       (EN.Certificate.SharedKeys.v38437, maskMove491), (EN.Certificate.SharedKeys.v39995,
       maskMove1251)]⟩,
     ⟨(blockIndex 73), (blockIndex 239), mark73, mark239, template255, [
       (EN.Certificate.SharedKeys.v38438, maskMove491), (EN.Certificate.SharedKeys.v39997,
       maskMove1251)]⟩,
     ⟨(blockIndex 73), (blockIndex 241), mark73, mark241, template255, [
       (EN.Certificate.SharedKeys.v38430, maskMove491), (EN.Certificate.SharedKeys.v39967,
       maskMove1251)]⟩,
     ⟨(blockIndex 73), (blockIndex 242), mark73, mark242, template255, [
       (EN.Certificate.SharedKeys.v38434, maskMove491), (EN.Certificate.SharedKeys.v39974,
       maskMove1251)]⟩] (by checked_rfl)

end Representatives10112

namespace Representatives10144


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 243), mark73, mark243, template256, [
      (EN.Certificate.SharedKeys.v38961, maskMove494), (EN.Certificate.SharedKeys.v40054,
      maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 244), mark73, mark244, template256, [
       (EN.Certificate.SharedKeys.v38972, maskMove494), (EN.Certificate.SharedKeys.v40062,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 245), mark73, mark245, template256, [
       (EN.Certificate.SharedKeys.v38991, maskMove494), (EN.Certificate.SharedKeys.v40075,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 246), mark73, mark246, template256, [
       (EN.Certificate.SharedKeys.v39017, maskMove494), (EN.Certificate.SharedKeys.v40080,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 247), mark73, mark247, template256, [
       (EN.Certificate.SharedKeys.v39018, maskMove494), (EN.Certificate.SharedKeys.v40082,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 248), mark73, mark248, template256, [
       (EN.Certificate.SharedKeys.v38999, maskMove494), (EN.Certificate.SharedKeys.v40012,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 249), mark73, mark249, template256, [
       (EN.Certificate.SharedKeys.v39020, maskMove494), (EN.Certificate.SharedKeys.v40084,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 250), mark73, mark250, template256, [
       (EN.Certificate.SharedKeys.v39006, maskMove494), (EN.Certificate.SharedKeys.v40035,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 251), mark73, mark251, template256, [
       (EN.Certificate.SharedKeys.v39012, maskMove494), (EN.Certificate.SharedKeys.v40045,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 252), mark73, mark252, template257, [
       (EN.Certificate.SharedKeys.v39052, maskMove496), (EN.Certificate.SharedKeys.v40159,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 253), mark73, mark253, template257, [
       (EN.Certificate.SharedKeys.v39063, maskMove496), (EN.Certificate.SharedKeys.v40167,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 254), mark73, mark254, template257, [
       (EN.Certificate.SharedKeys.v39082, maskMove496), (EN.Certificate.SharedKeys.v40180,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 255), mark73, mark255, template257, [
       (EN.Certificate.SharedKeys.v39040, maskMove496), (EN.Certificate.SharedKeys.v40104,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 256), mark73, mark256, template257, [
       (EN.Certificate.SharedKeys.v39108, maskMove496), (EN.Certificate.SharedKeys.v40185,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 257), mark73, mark257, template257, [
       (EN.Certificate.SharedKeys.v39109, maskMove496), (EN.Certificate.SharedKeys.v40187,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 258), mark73, mark258, template257, [
       (EN.Certificate.SharedKeys.v39090, maskMove496), (EN.Certificate.SharedKeys.v40117,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 259), mark73, mark259, template257, [
       (EN.Certificate.SharedKeys.v39111, maskMove496), (EN.Certificate.SharedKeys.v40189,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 260), mark73, mark260, template257, [
       (EN.Certificate.SharedKeys.v39097, maskMove496), (EN.Certificate.SharedKeys.v40140,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 261), mark73, mark261, template257, [
       (EN.Certificate.SharedKeys.v39103, maskMove496), (EN.Certificate.SharedKeys.v40150,
       maskMove1258)]⟩,
     ⟨(blockIndex 73), (blockIndex 281), mark73, mark281, template260, [
       (EN.Certificate.SharedKeys.v39832, maskMove519), (EN.Certificate.SharedKeys.v40242,
       maskMove1287)]⟩,
     ⟨(blockIndex 73), (blockIndex 283), mark73, mark283, template260, [
       (EN.Certificate.SharedKeys.v39846, maskMove519), (EN.Certificate.SharedKeys.v40253,
       maskMove1287)]⟩,
     ⟨(blockIndex 73), (blockIndex 284), mark73, mark284, template260, [
       (EN.Certificate.SharedKeys.v39849, maskMove519), (EN.Certificate.SharedKeys.v40256,
       maskMove1287)]⟩,
     ⟨(blockIndex 73), (blockIndex 285), mark73, mark285, template260, [
       (EN.Certificate.SharedKeys.v39850, maskMove519), (EN.Certificate.SharedKeys.v40258,
       maskMove1287)]⟩,
     ⟨(blockIndex 73), (blockIndex 286), mark73, mark286, template260, [
       (EN.Certificate.SharedKeys.v39832, maskMove521), (EN.Certificate.SharedKeys.v40209,
       maskMove1287)]⟩,
     ⟨(blockIndex 73), (blockIndex 289), mark73, mark289, template260, [
       (EN.Certificate.SharedKeys.v39841, maskMove521), (EN.Certificate.SharedKeys.v40228,
       maskMove1287)]⟩,
     ⟨(blockIndex 73), (blockIndex 290), mark73, mark290, template260, [
       (EN.Certificate.SharedKeys.v39846, maskMove521), (EN.Certificate.SharedKeys.v40235,
       maskMove1287)]⟩,
     ⟨(blockIndex 73), (blockIndex 291), mark73, mark291, template261, [
       (EN.Certificate.SharedKeys.v39869, maskMove525), (EN.Certificate.SharedKeys.v40318,
       maskMove1293)]⟩,
     ⟨(blockIndex 73), (blockIndex 293), mark73, mark293, template261, [
       (EN.Certificate.SharedKeys.v39883, maskMove525), (EN.Certificate.SharedKeys.v40329,
       maskMove1293)]⟩,
     ⟨(blockIndex 73), (blockIndex 294), mark73, mark294, template261, [
       (EN.Certificate.SharedKeys.v39859, maskMove525), (EN.Certificate.SharedKeys.v40273,
       maskMove1293)]⟩,
     ⟨(blockIndex 73), (blockIndex 295), mark73, mark295, template261, [
       (EN.Certificate.SharedKeys.v39886, maskMove525), (EN.Certificate.SharedKeys.v40332,
       maskMove1293)]⟩,
     ⟨(blockIndex 73), (blockIndex 296), mark73, mark296, template261, [
       (EN.Certificate.SharedKeys.v39887, maskMove525), (EN.Certificate.SharedKeys.v40334,
       maskMove1293)]⟩,
     ⟨(blockIndex 73), (blockIndex 297), mark73, mark297, template261, [
       (EN.Certificate.SharedKeys.v39869, maskMove527), (EN.Certificate.SharedKeys.v40285,
       maskMove1293)]⟩] (by checked_rfl)

end Representatives10144

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10176


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 300), mark73, mark300, template261, [
      (EN.Certificate.SharedKeys.v39878, maskMove527), (EN.Certificate.SharedKeys.v40304,
      maskMove1293)]⟩,
     ⟨(blockIndex 73), (blockIndex 301), mark73, mark301, template261, [
       (EN.Certificate.SharedKeys.v39883, maskMove527), (EN.Certificate.SharedKeys.v40311,
       maskMove1293)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), mark74, mark74, template235, [
       (EN.Certificate.SharedKeys.v21024, maskMove125), (EN.Certificate.SharedKeys.v30861,
       maskMove861)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), mark74, mark75, template235, [
       (EN.Certificate.SharedKeys.v21020, maskMove126), (EN.Certificate.SharedKeys.v30856,
       maskMove862)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), mark74, mark76, template235, [
       (EN.Certificate.SharedKeys.v21025, maskMove125), (EN.Certificate.SharedKeys.v30862,
       maskMove861)]⟩,
     ⟨(blockIndex 74), (blockIndex 77), mark74, mark77, template235, [
       (EN.Certificate.SharedKeys.v21023, maskMove127), (EN.Certificate.SharedKeys.v30859,
       maskMove863)]⟩,
     ⟨(blockIndex 74), (blockIndex 78), mark74, mark78, template236, [
       (EN.Certificate.SharedKeys.v08951, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 79), mark74, mark79, template237, [
       (EN.Certificate.SharedKeys.v22582, maskMove155), (EN.Certificate.SharedKeys.v30338,
       maskMove883)]⟩,
     ⟨(blockIndex 74), (blockIndex 80), mark74, mark80, template236, [
       (EN.Certificate.SharedKeys.v08965, maskMove15)]⟩,
     ⟨(blockIndex 74), (blockIndex 81), mark74, mark81, template237, [
       (EN.Certificate.SharedKeys.v22583, maskMove156), (EN.Certificate.SharedKeys.v30339,
       maskMove884)]⟩,
     ⟨(blockIndex 74), (blockIndex 82), mark74, mark82, template236, [
       (EN.Certificate.SharedKeys.v09023, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 83), mark74, mark83, template237, [
       (EN.Certificate.SharedKeys.v22595, maskMove155), (EN.Certificate.SharedKeys.v30345,
       maskMove883)]⟩,
     ⟨(blockIndex 74), (blockIndex 84), mark74, mark84, template236, [
       (EN.Certificate.SharedKeys.v09043, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 85), mark74, mark85, template237, [
       (EN.Certificate.SharedKeys.v22602, maskMove155), (EN.Certificate.SharedKeys.v30362,
       maskMove883)]⟩,
     ⟨(blockIndex 74), (blockIndex 86), mark74, mark86, template236, [
       (EN.Certificate.SharedKeys.v09077, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 87), mark74, mark87, template237, [
       (EN.Certificate.SharedKeys.v22599, maskMove155), (EN.Certificate.SharedKeys.v30359,
       maskMove883)]⟩,
     ⟨(blockIndex 74), (blockIndex 88), mark74, mark88, template236, [
       (EN.Certificate.SharedKeys.v09084, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 89), mark74, mark89, template237, [
       (EN.Certificate.SharedKeys.v22600, maskMove155), (EN.Certificate.SharedKeys.v30360,
       maskMove883)]⟩,
     ⟨(blockIndex 74), (blockIndex 90), mark74, mark90, template237, [
       (EN.Certificate.SharedKeys.v22601, maskMove155), (EN.Certificate.SharedKeys.v30361,
       maskMove883)]⟩,
     ⟨(blockIndex 74), (blockIndex 91), mark74, mark91, template238, [
       (EN.Certificate.SharedKeys.v23081, maskMove159), (EN.Certificate.SharedKeys.v30675,
       maskMove889)]⟩,
     ⟨(blockIndex 74), (blockIndex 92), mark74, mark92, template238, [
       (EN.Certificate.SharedKeys.v23082, maskMove160), (EN.Certificate.SharedKeys.v30676,
       maskMove890)]⟩,
     ⟨(blockIndex 74), (blockIndex 93), mark74, mark93, template238, [
       (EN.Certificate.SharedKeys.v23101, maskMove159), (EN.Certificate.SharedKeys.v30689,
       maskMove889)]⟩,
     ⟨(blockIndex 74), (blockIndex 94), mark74, mark94, template238, [
       (EN.Certificate.SharedKeys.v23096, maskMove159), (EN.Certificate.SharedKeys.v30683,
       maskMove889)]⟩,
     ⟨(blockIndex 74), (blockIndex 95), mark74, mark95, template238, [
       (EN.Certificate.SharedKeys.v23108, maskMove159), (EN.Certificate.SharedKeys.v30706,
       maskMove889)]⟩,
     ⟨(blockIndex 74), (blockIndex 96), mark74, mark96, template238, [
       (EN.Certificate.SharedKeys.v23105, maskMove159), (EN.Certificate.SharedKeys.v30703,
       maskMove889)]⟩,
     ⟨(blockIndex 74), (blockIndex 97), mark74, mark97, template238, [
       (EN.Certificate.SharedKeys.v23106, maskMove159), (EN.Certificate.SharedKeys.v30704,
       maskMove889)]⟩,
     ⟨(blockIndex 74), (blockIndex 98), mark74, mark98, template238, [
       (EN.Certificate.SharedKeys.v23107, maskMove159), (EN.Certificate.SharedKeys.v30705,
       maskMove889)]⟩,
     ⟨(blockIndex 74), (blockIndex 99), mark74, mark99, template239, [
       (EN.Certificate.SharedKeys.v26777, maskMove162), (EN.Certificate.SharedKeys.v36821,
       maskMove894)]⟩,
     ⟨(blockIndex 74), (blockIndex 100), mark74, mark100, template239, [
       (EN.Certificate.SharedKeys.v26787, maskMove162), (EN.Certificate.SharedKeys.v36831,
       maskMove893)]⟩,
     ⟨(blockIndex 74), (blockIndex 101), mark74, mark101, template239, [
       (EN.Certificate.SharedKeys.v26804, maskMove162), (EN.Certificate.SharedKeys.v36838,
       maskMove894)]⟩,
     ⟨(blockIndex 74), (blockIndex 102), mark74, mark102, template239, [
       (EN.Certificate.SharedKeys.v26812, maskMove162), (EN.Certificate.SharedKeys.v36845,
       maskMove893)]⟩,
     ⟨(blockIndex 74), (blockIndex 103), mark74, mark103, template239, [
       (EN.Certificate.SharedKeys.v26811, maskMove162), (EN.Certificate.SharedKeys.v36850,
       maskMove894)]⟩] (by checked_rfl)

end Representatives10176

namespace Representatives10208


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 104), mark74, mark104, template239, [
      (EN.Certificate.SharedKeys.v26814, maskMove162), (EN.Certificate.SharedKeys.v36851,
      maskMove893)]⟩,
     ⟨(blockIndex 74), (blockIndex 105), mark74, mark105, template239, [
       (EN.Certificate.SharedKeys.v26815, maskMove162), (EN.Certificate.SharedKeys.v36854,
       maskMove894)]⟩,
     ⟨(blockIndex 74), (blockIndex 106), mark74, mark106, template239, [
       (EN.Certificate.SharedKeys.v26816, maskMove162), (EN.Certificate.SharedKeys.v36855,
       maskMove894)]⟩,
     ⟨(blockIndex 74), (blockIndex 107), mark74, mark107, template240, [
       (EN.Certificate.SharedKeys.v27124, maskMove164), (EN.Certificate.SharedKeys.v36915,
       maskMove899)]⟩,
     ⟨(blockIndex 74), (blockIndex 108), mark74, mark108, template240, [
       (EN.Certificate.SharedKeys.v27135, maskMove164), (EN.Certificate.SharedKeys.v36925,
       maskMove899)]⟩,
     ⟨(blockIndex 74), (blockIndex 109), mark74, mark109, template240, [
       (EN.Certificate.SharedKeys.v27162, maskMove164), (EN.Certificate.SharedKeys.v36940,
       maskMove899)]⟩,
     ⟨(blockIndex 74), (blockIndex 110), mark74, mark110, template240, [
       (EN.Certificate.SharedKeys.v27145, maskMove164), (EN.Certificate.SharedKeys.v36925,
       maskMove900)]⟩,
     ⟨(blockIndex 74), (blockIndex 111), mark74, mark111, template240, [
       (EN.Certificate.SharedKeys.v27169, maskMove164), (EN.Certificate.SharedKeys.v36946,
       maskMove899)]⟩,
     ⟨(blockIndex 74), (blockIndex 112), mark74, mark112, template240, [
       (EN.Certificate.SharedKeys.v27175, maskMove164), (EN.Certificate.SharedKeys.v36955,
       maskMove899)]⟩,
     ⟨(blockIndex 74), (blockIndex 113), mark74, mark113, template240, [
       (EN.Certificate.SharedKeys.v27176, maskMove164), (EN.Certificate.SharedKeys.v36946,
       maskMove900)]⟩,
     ⟨(blockIndex 74), (blockIndex 114), mark74, mark114, template240, [
       (EN.Certificate.SharedKeys.v27178, maskMove164), (EN.Certificate.SharedKeys.v36957,
       maskMove899)]⟩,
     ⟨(blockIndex 74), (blockIndex 115), mark74, mark115, template240, [
       (EN.Certificate.SharedKeys.v27180, maskMove164), (EN.Certificate.SharedKeys.v36957,
       maskMove900)]⟩,
     ⟨(blockIndex 74), (blockIndex 116), mark74, mark116, template241, [
       (EN.Certificate.SharedKeys.v26791, maskMove195), (EN.Certificate.SharedKeys.v36833,
       maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 117), mark74, mark117, template241, [
       (EN.Certificate.SharedKeys.v26781, maskMove195), (EN.Certificate.SharedKeys.v36823,
       maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 118), mark74, mark118, template241, [
       (EN.Certificate.SharedKeys.v26808, maskMove195), (EN.Certificate.SharedKeys.v36840,
       maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 119), mark74, mark119, template241, [
       (EN.Certificate.SharedKeys.v26821, maskMove195), (EN.Certificate.SharedKeys.v36847,
       maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 120), mark74, mark120, template241, [
       (EN.Certificate.SharedKeys.v26833, maskMove195), (EN.Certificate.SharedKeys.v36859,
       maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 121), mark74, mark121, template241, [
       (EN.Certificate.SharedKeys.v26815, maskMove195), (EN.Certificate.SharedKeys.v36854,
       maskMove922)]⟩,
     ⟨(blockIndex 74), (blockIndex 122), mark74, mark122, template241, [
       (EN.Certificate.SharedKeys.v26830, maskMove195), (EN.Certificate.SharedKeys.v36853,
       maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 123), mark74, mark123, template241, [
       (EN.Certificate.SharedKeys.v26834, maskMove195), (EN.Certificate.SharedKeys.v36861,
       maskMove921)]⟩,
     ⟨(blockIndex 74), (blockIndex 124), mark74, mark124, template242, [
       (EN.Certificate.SharedKeys.v27138, maskMove197), (EN.Certificate.SharedKeys.v36927,
       maskMove927)]⟩,
     ⟨(blockIndex 74), (blockIndex 125), mark74, mark125, template242, [
       (EN.Certificate.SharedKeys.v27127, maskMove197), (EN.Certificate.SharedKeys.v36917,
       maskMove927)]⟩,
     ⟨(blockIndex 74), (blockIndex 126), mark74, mark126, template242, [
       (EN.Certificate.SharedKeys.v27165, maskMove197), (EN.Certificate.SharedKeys.v36942,
       maskMove927)]⟩,
     ⟨(blockIndex 74), (blockIndex 127), mark74, mark127, template242, [
       (EN.Certificate.SharedKeys.v27148, maskMove197), (EN.Certificate.SharedKeys.v36929,
       maskMove928)]⟩,
     ⟨(blockIndex 74), (blockIndex 128), mark74, mark128, template242, [
       (EN.Certificate.SharedKeys.v27172, maskMove197), (EN.Certificate.SharedKeys.v36948,
       maskMove927)]⟩,
     ⟨(blockIndex 74), (blockIndex 129), mark74, mark129, template242, [
       (EN.Certificate.SharedKeys.v27190, maskMove197), (EN.Certificate.SharedKeys.v36962,
       maskMove927)]⟩,
     ⟨(blockIndex 74), (blockIndex 130), mark74, mark130, template242, [
       (EN.Certificate.SharedKeys.v27178, maskMove197), (EN.Certificate.SharedKeys.v36957,
       maskMove927)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), mark74, mark131, template242, [
       (EN.Certificate.SharedKeys.v27183, maskMove197), (EN.Certificate.SharedKeys.v36950,
       maskMove928)]⟩,
     ⟨(blockIndex 74), (blockIndex 132), mark74, mark132, template242, [
       (EN.Certificate.SharedKeys.v27192, maskMove197), (EN.Certificate.SharedKeys.v36963,
       maskMove927)]⟩,
     ⟨(blockIndex 74), (blockIndex 133), mark74, mark133, template243, [
       (EN.Certificate.SharedKeys.v30944, maskMove202), (EN.Certificate.SharedKeys.v37931,
       maskMove933)]⟩,
     ⟨(blockIndex 74), (blockIndex 134), mark74, mark134, template243, [
       (EN.Certificate.SharedKeys.v30946, maskMove204), (EN.Certificate.SharedKeys.v37934,
       maskMove934)]⟩,
     ⟨(blockIndex 74), (blockIndex 135), mark74, mark135, template243, [
       (EN.Certificate.SharedKeys.v30957, maskMove202), (EN.Certificate.SharedKeys.v37949,
       maskMove933)]⟩] (by checked_rfl)

end Representatives10208

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1024


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 69), mark6, mark69, template46, [
      (EN.Certificate.SharedKeys.v08914, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), mark6, mark70, template46, [
       (EN.Certificate.SharedKeys.v08920, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), mark6, mark71, template46, [
       (EN.Certificate.SharedKeys.v08934, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), mark6, mark72, template46, [
       (EN.Certificate.SharedKeys.v08927, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), mark6, mark73, template46, [
       (EN.Certificate.SharedKeys.v08941, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), mark6, mark74, template46, [
       (EN.Certificate.SharedKeys.v08955, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), mark6, mark75, template46, [
       (EN.Certificate.SharedKeys.v08948, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), mark6, mark76, template46, [
       (EN.Certificate.SharedKeys.v08969, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), mark6, mark77, template46, [
       (EN.Certificate.SharedKeys.v08962, maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 78), mark6, mark78, template47, [
       (EN.Certificate.SharedKeys.v02045, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 79), mark6, mark79, template48, [
       (EN.Certificate.SharedKeys.v05827, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 80), mark6, mark80, template47, [
       (EN.Certificate.SharedKeys.v02062, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 81), mark6, mark81, template48, [
       (EN.Certificate.SharedKeys.v05833, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 82), mark6, mark82, template47, [
       (EN.Certificate.SharedKeys.v02082, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 83), mark6, mark83, template48, [
       (EN.Certificate.SharedKeys.v05840, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 84), mark6, mark84, template47, [
       (EN.Certificate.SharedKeys.v02103, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 85), mark6, mark85, template48, [
       (EN.Certificate.SharedKeys.v05863, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 86), mark6, mark86, template47, [
       (EN.Certificate.SharedKeys.v02124, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 87), mark6, mark87, template48, [
       (EN.Certificate.SharedKeys.v05845, maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 88), mark6, mark88, template47, [
       (EN.Certificate.SharedKeys.v02145, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 89), mark6, mark89, template48, [
       (EN.Certificate.SharedKeys.v05849, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 90), mark6, mark90, template48, [
       (EN.Certificate.SharedKeys.v05856, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 91), mark6, mark91, template49, [
       (EN.Certificate.SharedKeys.v06661, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 92), mark6, mark92, template49, [
       (EN.Certificate.SharedKeys.v06667, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 93), mark6, mark93, template49, [
       (EN.Certificate.SharedKeys.v06681, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 94), mark6, mark94, template49, [
       (EN.Certificate.SharedKeys.v06674, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 95), mark6, mark95, template49, [
       (EN.Certificate.SharedKeys.v06709, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 96), mark6, mark96, template49, [
       (EN.Certificate.SharedKeys.v06688, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 97), mark6, mark97, template49, [
       (EN.Certificate.SharedKeys.v06695, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 98), mark6, mark98, template49, [
       (EN.Certificate.SharedKeys.v06702, maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 99), mark6, mark99, template50, [
       (EN.Certificate.SharedKeys.v08662, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 100), mark6, mark100, template50, [
       (EN.Certificate.SharedKeys.v08669, maskMove22)]⟩] (by checked_rfl)

end Representatives1024

namespace Representatives1056


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 101), mark6, mark101, template50, [
      (EN.Certificate.SharedKeys.v08676, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 102), mark6, mark102, template50, [
       (EN.Certificate.SharedKeys.v08690, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 103), mark6, mark103, template50, [
       (EN.Certificate.SharedKeys.v08683, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 104), mark6, mark104, template50, [
       (EN.Certificate.SharedKeys.v08697, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 105), mark6, mark105, template50, [
       (EN.Certificate.SharedKeys.v08704, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 106), mark6, mark106, template50, [
       (EN.Certificate.SharedKeys.v08711, maskMove22)]⟩,
     ⟨(blockIndex 6), (blockIndex 107), mark6, mark107, template51, [
       (EN.Certificate.SharedKeys.v09183, maskMove23)]⟩,
     ⟨(blockIndex 6), (blockIndex 108), mark6, mark108, template51, [
       (EN.Certificate.SharedKeys.v09190, maskMove23)]⟩,
     ⟨(blockIndex 6), (blockIndex 109), mark6, mark109, template51, [
       (EN.Certificate.SharedKeys.v09196, maskMove23)]⟩,
     ⟨(blockIndex 6), (blockIndex 110), mark6, mark110, template51, [
       (EN.Certificate.SharedKeys.v09190, maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 111), mark6, mark111, template51, [
       (EN.Certificate.SharedKeys.v09209, maskMove23)]⟩,
     ⟨(blockIndex 6), (blockIndex 112), mark6, mark112, template51, [
       (EN.Certificate.SharedKeys.v09202, maskMove23)]⟩,
     ⟨(blockIndex 6), (blockIndex 113), mark6, mark113, template51, [
       (EN.Certificate.SharedKeys.v09209, maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 114), mark6, mark114, template51, [
       (EN.Certificate.SharedKeys.v09216, maskMove23)]⟩,
     ⟨(blockIndex 6), (blockIndex 115), mark6, mark115, template51, [
       (EN.Certificate.SharedKeys.v09216, maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), mark6, mark116, template52, [
       (EN.Certificate.SharedKeys.v08718, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), mark6, mark117, template52, [
       (EN.Certificate.SharedKeys.v08669, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 118), mark6, mark118, template52, [
       (EN.Certificate.SharedKeys.v08725, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), mark6, mark119, template52, [
       (EN.Certificate.SharedKeys.v08739, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), mark6, mark120, template52, [
       (EN.Certificate.SharedKeys.v08753, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), mark6, mark121, template52, [
       (EN.Certificate.SharedKeys.v08732, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), mark6, mark122, template52, [
       (EN.Certificate.SharedKeys.v08746, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 123), mark6, mark123, template52, [
       (EN.Certificate.SharedKeys.v08760, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), mark6, mark124, template53, [
       (EN.Certificate.SharedKeys.v09223, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), mark6, mark125, template53, [
       (EN.Certificate.SharedKeys.v09190, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 126), mark6, mark126, template53, [
       (EN.Certificate.SharedKeys.v09236, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), mark6, mark127, template53, [
       (EN.Certificate.SharedKeys.v09229, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), mark6, mark128, template53, [
       (EN.Certificate.SharedKeys.v09250, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 129), mark6, mark129, template53, [
       (EN.Certificate.SharedKeys.v09264, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), mark6, mark130, template53, [
       (EN.Certificate.SharedKeys.v09243, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), mark6, mark131, template53, [
       (EN.Certificate.SharedKeys.v09257, maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 132), mark6, mark132, template53, [
       (EN.Certificate.SharedKeys.v09271, maskMove26)]⟩] (by checked_rfl)

end Representatives1056

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10240


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 136), mark74, mark136, template243, [
      (EN.Certificate.SharedKeys.v30961, maskMove202), (EN.Certificate.SharedKeys.v37955,
      maskMove933)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), mark74, mark137, template243, [
       (EN.Certificate.SharedKeys.v30964, maskMove202), (EN.Certificate.SharedKeys.v37972,
       maskMove933)]⟩,
     ⟨(blockIndex 74), (blockIndex 138), mark74, mark138, template243, [
       (EN.Certificate.SharedKeys.v30965, maskMove202), (EN.Certificate.SharedKeys.v37960,
       maskMove933)]⟩,
     ⟨(blockIndex 74), (blockIndex 139), mark74, mark139, template243, [
       (EN.Certificate.SharedKeys.v30967, maskMove202), (EN.Certificate.SharedKeys.v37973,
       maskMove933)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), mark74, mark140, template243, [
       (EN.Certificate.SharedKeys.v30968, maskMove202), (EN.Certificate.SharedKeys.v37963,
       maskMove934)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), mark74, mark141, template243, [
       (EN.Certificate.SharedKeys.v30970, maskMove202), (EN.Certificate.SharedKeys.v37975,
       maskMove933)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), mark74, mark142, template244, [
       (EN.Certificate.SharedKeys.v31102, maskMove208), (EN.Certificate.SharedKeys.v37985,
       maskMove945)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), mark74, mark143, template244, [
       (EN.Certificate.SharedKeys.v31105, maskMove209), (EN.Certificate.SharedKeys.v37988,
       maskMove947)]⟩,
     ⟨(blockIndex 74), (blockIndex 144), mark74, mark144, template244, [
       (EN.Certificate.SharedKeys.v31126, maskMove208), (EN.Certificate.SharedKeys.v37997,
       maskMove945)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), mark74, mark145, template244, [
       (EN.Certificate.SharedKeys.v31113, maskMove208), (EN.Certificate.SharedKeys.v37988,
       maskMove948)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), mark74, mark146, template244, [
       (EN.Certificate.SharedKeys.v31131, maskMove208), (EN.Certificate.SharedKeys.v38001,
       maskMove945)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), mark74, mark147, template244, [
       (EN.Certificate.SharedKeys.v31141, maskMove208), (EN.Certificate.SharedKeys.v38008,
       maskMove945)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), mark74, mark148, template244, [
       (EN.Certificate.SharedKeys.v31135, maskMove208), (EN.Certificate.SharedKeys.v38001,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 149), mark74, mark149, template244, [
       (EN.Certificate.SharedKeys.v31143, maskMove208), (EN.Certificate.SharedKeys.v38009,
       maskMove945)]⟩,
     ⟨(blockIndex 74), (blockIndex 150), mark74, mark150, template244, [
       (EN.Certificate.SharedKeys.v31138, maskMove209), (EN.Certificate.SharedKeys.v38003,
       maskMove949)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), mark74, mark151, template244, [
       (EN.Certificate.SharedKeys.v31145, maskMove208), (EN.Certificate.SharedKeys.v38009,
       maskMove946)]⟩,
     ⟨(blockIndex 74), (blockIndex 152), mark74, mark152, template245, [
       (EN.Certificate.SharedKeys.v08950, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), mark74, mark153, template246, [
       (EN.Certificate.SharedKeys.v28110, maskMove298), (EN.Certificate.SharedKeys.v37017,
       maskMove1055)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), mark74, mark154, template245, [
       (EN.Certificate.SharedKeys.v08964, maskMove15)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), mark74, mark155, template246, [
       (EN.Certificate.SharedKeys.v28113, maskMove299), (EN.Certificate.SharedKeys.v37020,
       maskMove1056)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), mark74, mark156, template245, [
       (EN.Certificate.SharedKeys.v09022, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 157), mark74, mark157, template246, [
       (EN.Certificate.SharedKeys.v28126, maskMove298), (EN.Certificate.SharedKeys.v37028,
       maskMove1055)]⟩,
     ⟨(blockIndex 74), (blockIndex 158), mark74, mark158, template245, [
       (EN.Certificate.SharedKeys.v09042, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 159), mark74, mark159, template246, [
       (EN.Certificate.SharedKeys.v28104, maskMove298), (EN.Certificate.SharedKeys.v37011,
       maskMove1055)]⟩,
     ⟨(blockIndex 74), (blockIndex 160), mark74, mark160, template245, [
       (EN.Certificate.SharedKeys.v09076, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 161), mark74, mark161, template246, [
       (EN.Certificate.SharedKeys.v28124, maskMove298), (EN.Certificate.SharedKeys.v37025,
       maskMove1055)]⟩,
     ⟨(blockIndex 74), (blockIndex 162), mark74, mark162, template245, [
       (EN.Certificate.SharedKeys.v09083, maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 163), mark74, mark163, template246, [
       (EN.Certificate.SharedKeys.v28125, maskMove298), (EN.Certificate.SharedKeys.v37026,
       maskMove1055)]⟩,
     ⟨(blockIndex 74), (blockIndex 164), mark74, mark164, template246, [
       (EN.Certificate.SharedKeys.v28127, maskMove298), (EN.Certificate.SharedKeys.v37029,
       maskMove1055)]⟩,
     ⟨(blockIndex 74), (blockIndex 165), mark74, mark165, template247, [
       (EN.Certificate.SharedKeys.v32561, maskMove306), (EN.Certificate.SharedKeys.v38199,
       maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 166), mark74, mark166, template247, [
       (EN.Certificate.SharedKeys.v32564, maskMove308), (EN.Certificate.SharedKeys.v38201,
       maskMove1061)]⟩,
     ⟨(blockIndex 74), (blockIndex 167), mark74, mark167, template247, [
       (EN.Certificate.SharedKeys.v32577, maskMove306), (EN.Certificate.SharedKeys.v38214,
       maskMove1060)]⟩] (by checked_rfl)

end Representatives10240

namespace Representatives10272


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 168), mark74, mark168, template247, [
      (EN.Certificate.SharedKeys.v32577, maskMove307), (EN.Certificate.SharedKeys.v38190,
      maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 169), mark74, mark169, template247, [
       (EN.Certificate.SharedKeys.v32555, maskMove306), (EN.Certificate.SharedKeys.v38226,
       maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 170), mark74, mark170, template247, [
       (EN.Certificate.SharedKeys.v32575, maskMove306), (EN.Certificate.SharedKeys.v38231,
       maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 171), mark74, mark171, template247, [
       (EN.Certificate.SharedKeys.v32576, maskMove306), (EN.Certificate.SharedKeys.v38232,
       maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 172), mark74, mark172, template247, [
       (EN.Certificate.SharedKeys.v32579, maskMove306), (EN.Certificate.SharedKeys.v38223,
       maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 173), mark74, mark173, template248, [
       (EN.Certificate.SharedKeys.v28723, maskMove311), (EN.Certificate.SharedKeys.v37142,
       maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 174), mark74, mark174, template248, [
       (EN.Certificate.SharedKeys.v28748, maskMove311), (EN.Certificate.SharedKeys.v37170,
       maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 175), mark74, mark175, template248, [
       (EN.Certificate.SharedKeys.v28751, maskMove311), (EN.Certificate.SharedKeys.v37174,
       maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 176), mark74, mark176, template248, [
       (EN.Certificate.SharedKeys.v28713, maskMove311), (EN.Certificate.SharedKeys.v37131,
       maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 177), mark74, mark177, template248, [
       (EN.Certificate.SharedKeys.v28747, maskMove311), (EN.Certificate.SharedKeys.v37169,
       maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 178), mark74, mark178, template248, [
       (EN.Certificate.SharedKeys.v28740, maskMove311), (EN.Certificate.SharedKeys.v37152,
       maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 179), mark74, mark179, template248, [
       (EN.Certificate.SharedKeys.v28750, maskMove311), (EN.Certificate.SharedKeys.v37172,
       maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 180), mark74, mark180, template248, [
       (EN.Certificate.SharedKeys.v28752, maskMove311), (EN.Certificate.SharedKeys.v37176,
       maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 181), mark74, mark181, template249, [
       (EN.Certificate.SharedKeys.v32789, maskMove314), (EN.Certificate.SharedKeys.v38763,
       maskMove1066)]⟩,
     ⟨(blockIndex 74), (blockIndex 182), mark74, mark182, template249, [
       (EN.Certificate.SharedKeys.v32817, maskMove314), (EN.Certificate.SharedKeys.v38773,
       maskMove1065)]⟩,
     ⟨(blockIndex 74), (blockIndex 183), mark74, mark183, template249, [
       (EN.Certificate.SharedKeys.v32821, maskMove314), (EN.Certificate.SharedKeys.v38787,
       maskMove1066)]⟩,
     ⟨(blockIndex 74), (blockIndex 184), mark74, mark184, template249, [
       (EN.Certificate.SharedKeys.v32820, maskMove314), (EN.Certificate.SharedKeys.v38757,
       maskMove1065)]⟩,
     ⟨(blockIndex 74), (blockIndex 185), mark74, mark185, template249, [
       (EN.Certificate.SharedKeys.v32778, maskMove314), (EN.Certificate.SharedKeys.v38751,
       maskMove1066)]⟩,
     ⟨(blockIndex 74), (blockIndex 186), mark74, mark186, template249, [
       (EN.Certificate.SharedKeys.v32816, maskMove314), (EN.Certificate.SharedKeys.v38784,
       maskMove1066)]⟩,
     ⟨(blockIndex 74), (blockIndex 187), mark74, mark187, template249, [
       (EN.Certificate.SharedKeys.v32799, maskMove314), (EN.Certificate.SharedKeys.v38768,
       maskMove1066)]⟩,
     ⟨(blockIndex 74), (blockIndex 188), mark74, mark188, template249, [
       (EN.Certificate.SharedKeys.v32819, maskMove314), (EN.Certificate.SharedKeys.v38786,
       maskMove1066)]⟩,
     ⟨(blockIndex 74), (blockIndex 189), mark74, mark189, template249, [
       (EN.Certificate.SharedKeys.v32823, maskMove314), (EN.Certificate.SharedKeys.v38789,
       maskMove1066)]⟩,
     ⟨(blockIndex 74), (blockIndex 190), mark74, mark190, template250, [
       (EN.Certificate.SharedKeys.v28756, maskMove335), (EN.Certificate.SharedKeys.v37179,
       maskMove1094)]⟩,
     ⟨(blockIndex 74), (blockIndex 191), mark74, mark191, template250, [
       (EN.Certificate.SharedKeys.v28726, maskMove335), (EN.Certificate.SharedKeys.v37145,
       maskMove1094)]⟩,
     ⟨(blockIndex 74), (blockIndex 192), mark74, mark192, template250, [
       (EN.Certificate.SharedKeys.v28766, maskMove335), (EN.Certificate.SharedKeys.v37192,
       maskMove1094)]⟩,
     ⟨(blockIndex 74), (blockIndex 193), mark74, mark193, template250, [
       (EN.Certificate.SharedKeys.v28716, maskMove335), (EN.Certificate.SharedKeys.v37134,
       maskMove1094)]⟩,
     ⟨(blockIndex 74), (blockIndex 194), mark74, mark194, template250, [
       (EN.Certificate.SharedKeys.v28765, maskMove335), (EN.Certificate.SharedKeys.v37190,
       maskMove1094)]⟩,
     ⟨(blockIndex 74), (blockIndex 195), mark74, mark195, template250, [
       (EN.Certificate.SharedKeys.v28750, maskMove335), (EN.Certificate.SharedKeys.v37172,
       maskMove1094)]⟩,
     ⟨(blockIndex 74), (blockIndex 196), mark74, mark196, template250, [
       (EN.Certificate.SharedKeys.v28743, maskMove335), (EN.Certificate.SharedKeys.v37155,
       maskMove1094)]⟩,
     ⟨(blockIndex 74), (blockIndex 197), mark74, mark197, template250, [
       (EN.Certificate.SharedKeys.v28767, maskMove335), (EN.Certificate.SharedKeys.v37194,
       maskMove1094)]⟩,
     ⟨(blockIndex 74), (blockIndex 198), mark74, mark198, template251, [
       (EN.Certificate.SharedKeys.v32826, maskMove338), (EN.Certificate.SharedKeys.v38775,
       maskMove1096)]⟩,
     ⟨(blockIndex 74), (blockIndex 199), mark74, mark199, template251, [
       (EN.Certificate.SharedKeys.v32792, maskMove338), (EN.Certificate.SharedKeys.v38765,
       maskMove1097)]⟩] (by checked_rfl)

end Representatives10272

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10304


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 200), mark74, mark200, template251, [
      (EN.Certificate.SharedKeys.v32839, maskMove338), (EN.Certificate.SharedKeys.v38789,
      maskMove1096)]⟩,
     ⟨(blockIndex 74), (blockIndex 201), mark74, mark201, template251, [
       (EN.Certificate.SharedKeys.v32838, maskMove338), (EN.Certificate.SharedKeys.v38759,
       maskMove1096)]⟩,
     ⟨(blockIndex 74), (blockIndex 202), mark74, mark202, template251, [
       (EN.Certificate.SharedKeys.v32781, maskMove338), (EN.Certificate.SharedKeys.v38754,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 203), mark74, mark203, template251, [
       (EN.Certificate.SharedKeys.v32837, maskMove338), (EN.Certificate.SharedKeys.v38794,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 204), mark74, mark204, template251, [
       (EN.Certificate.SharedKeys.v32819, maskMove338), (EN.Certificate.SharedKeys.v38786,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 205), mark74, mark205, template251, [
       (EN.Certificate.SharedKeys.v32802, maskMove338), (EN.Certificate.SharedKeys.v38771,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 206), mark74, mark206, template251, [
       (EN.Certificate.SharedKeys.v32841, maskMove338), (EN.Certificate.SharedKeys.v38795,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 207), mark74, mark207, template252, [
       (EN.Certificate.SharedKeys.v29953, maskMove347), (EN.Certificate.SharedKeys.v37520,
       maskMove1100)]⟩,
     ⟨(blockIndex 74), (blockIndex 208), mark74, mark208, template252, [
       (EN.Certificate.SharedKeys.v29957, maskMove348), (EN.Certificate.SharedKeys.v37524,
       maskMove1101)]⟩,
     ⟨(blockIndex 74), (blockIndex 209), mark74, mark209, template252, [
       (EN.Certificate.SharedKeys.v29979, maskMove347), (EN.Certificate.SharedKeys.v37538,
       maskMove1100)]⟩,
     ⟨(blockIndex 74), (blockIndex 210), mark74, mark210, template252, [
       (EN.Certificate.SharedKeys.v29946, maskMove347), (EN.Certificate.SharedKeys.v37514,
       maskMove1100)]⟩,
     ⟨(blockIndex 74), (blockIndex 211), mark74, mark211, template252, [
       (EN.Certificate.SharedKeys.v29977, maskMove347), (EN.Certificate.SharedKeys.v37535,
       maskMove1100)]⟩,
     ⟨(blockIndex 74), (blockIndex 212), mark74, mark212, template252, [
       (EN.Certificate.SharedKeys.v29963, maskMove347), (EN.Certificate.SharedKeys.v37520,
       maskMove1102)]⟩,
     ⟨(blockIndex 74), (blockIndex 213), mark74, mark213, template252, [
       (EN.Certificate.SharedKeys.v29978, maskMove347), (EN.Certificate.SharedKeys.v37536,
       maskMove1100)]⟩,
     ⟨(blockIndex 74), (blockIndex 214), mark74, mark214, template252, [
       (EN.Certificate.SharedKeys.v29966, maskMove348), (EN.Certificate.SharedKeys.v37524,
       maskMove1103)]⟩,
     ⟨(blockIndex 74), (blockIndex 215), mark74, mark215, template252, [
       (EN.Certificate.SharedKeys.v29981, maskMove347), (EN.Certificate.SharedKeys.v37538,
       maskMove1102)]⟩,
     ⟨(blockIndex 74), (blockIndex 216), mark74, mark216, template253, [
       (EN.Certificate.SharedKeys.v33889, maskMove357), (EN.Certificate.SharedKeys.v39811,
       maskMove1108)]⟩,
     ⟨(blockIndex 74), (blockIndex 217), mark74, mark217, template253, [
       (EN.Certificate.SharedKeys.v33893, maskMove358), (EN.Certificate.SharedKeys.v39814,
       maskMove1109)]⟩,
     ⟨(blockIndex 74), (blockIndex 218), mark74, mark218, template253, [
       (EN.Certificate.SharedKeys.v33919, maskMove357), (EN.Certificate.SharedKeys.v39823,
       maskMove1108)]⟩,
     ⟨(blockIndex 74), (blockIndex 219), mark74, mark219, template253, [
       (EN.Certificate.SharedKeys.v33918, maskMove357), (EN.Certificate.SharedKeys.v39807,
       maskMove1106)]⟩,
     ⟨(blockIndex 74), (blockIndex 220), mark74, mark220, template253, [
       (EN.Certificate.SharedKeys.v33881, maskMove357), (EN.Certificate.SharedKeys.v39804,
       maskMove1108)]⟩,
     ⟨(blockIndex 74), (blockIndex 221), mark74, mark221, template253, [
       (EN.Certificate.SharedKeys.v33916, maskMove357), (EN.Certificate.SharedKeys.v39821,
       maskMove1108)]⟩,
     ⟨(blockIndex 74), (blockIndex 222), mark74, mark222, template253, [
       (EN.Certificate.SharedKeys.v33900, maskMove357), (EN.Certificate.SharedKeys.v39811,
       maskMove1110)]⟩,
     ⟨(blockIndex 74), (blockIndex 223), mark74, mark223, template253, [
       (EN.Certificate.SharedKeys.v33917, maskMove357), (EN.Certificate.SharedKeys.v39822,
       maskMove1108)]⟩,
     ⟨(blockIndex 74), (blockIndex 224), mark74, mark224, template253, [
       (EN.Certificate.SharedKeys.v33903, maskMove358), (EN.Certificate.SharedKeys.v39814,
       maskMove1111)]⟩,
     ⟨(blockIndex 74), (blockIndex 225), mark74, mark225, template253, [
       (EN.Certificate.SharedKeys.v33921, maskMove357), (EN.Certificate.SharedKeys.v39823,
       maskMove1110)]⟩,
     ⟨(blockIndex 74), (blockIndex 226), mark74, mark226, template254, [
       (EN.Certificate.SharedKeys.v38360, maskMove487), (EN.Certificate.SharedKeys.v39922,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 227), mark74, mark227, template254, [
       (EN.Certificate.SharedKeys.v38362, maskMove488), (EN.Certificate.SharedKeys.v39924,
       maskMove1246)]⟩,
     ⟨(blockIndex 74), (blockIndex 228), mark74, mark228, template254, [
       (EN.Certificate.SharedKeys.v38375, maskMove487), (EN.Certificate.SharedKeys.v39933,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 229), mark74, mark229, template254, [
       (EN.Certificate.SharedKeys.v38387, maskMove487), (EN.Certificate.SharedKeys.v39936,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 230), mark74, mark230, template254, [
       (EN.Certificate.SharedKeys.v38389, maskMove487), (EN.Certificate.SharedKeys.v39941,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 231), mark74, mark231, template254, [
       (EN.Certificate.SharedKeys.v38391, maskMove487), (EN.Certificate.SharedKeys.v39942,
       maskMove1245)]⟩] (by checked_rfl)

end Representatives10304

namespace Representatives10336


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 232), mark74, mark232, template254, [
      (EN.Certificate.SharedKeys.v38380, maskMove487), (EN.Certificate.SharedKeys.v39908,
      maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 233), mark74, mark233, template254, [
       (EN.Certificate.SharedKeys.v38384, maskMove487), (EN.Certificate.SharedKeys.v39915,
       maskMove1245)]⟩,
     ⟨(blockIndex 74), (blockIndex 234), mark74, mark234, template255, [
       (EN.Certificate.SharedKeys.v38411, maskMove491), (EN.Certificate.SharedKeys.v39983,
       maskMove1251)]⟩,
     ⟨(blockIndex 74), (blockIndex 235), mark74, mark235, template255, [
       (EN.Certificate.SharedKeys.v38413, maskMove492), (EN.Certificate.SharedKeys.v39985,
       maskMove1252)]⟩,
     ⟨(blockIndex 74), (blockIndex 236), mark74, mark236, template255, [
       (EN.Certificate.SharedKeys.v38426, maskMove491), (EN.Certificate.SharedKeys.v39994,
       maskMove1251)]⟩,
     ⟨(blockIndex 74), (blockIndex 237), mark74, mark237, template255, [
       (EN.Certificate.SharedKeys.v38402, maskMove491), (EN.Certificate.SharedKeys.v39952,
       maskMove1251)]⟩,
     ⟨(blockIndex 74), (blockIndex 238), mark74, mark238, template255, [
       (EN.Certificate.SharedKeys.v38438, maskMove491), (EN.Certificate.SharedKeys.v39997,
       maskMove1251)]⟩,
     ⟨(blockIndex 74), (blockIndex 239), mark74, mark239, template255, [
       (EN.Certificate.SharedKeys.v38440, maskMove491), (EN.Certificate.SharedKeys.v40002,
       maskMove1251)]⟩,
     ⟨(blockIndex 74), (blockIndex 240), mark74, mark240, template255, [
       (EN.Certificate.SharedKeys.v38442, maskMove491), (EN.Certificate.SharedKeys.v40003,
       maskMove1251)]⟩,
     ⟨(blockIndex 74), (blockIndex 241), mark74, mark241, template255, [
       (EN.Certificate.SharedKeys.v38431, maskMove491), (EN.Certificate.SharedKeys.v39969,
       maskMove1251)]⟩,
     ⟨(blockIndex 74), (blockIndex 242), mark74, mark242, template255, [
       (EN.Certificate.SharedKeys.v38435, maskMove491), (EN.Certificate.SharedKeys.v39976,
       maskMove1251)]⟩,
     ⟨(blockIndex 74), (blockIndex 243), mark74, mark243, template256, [
       (EN.Certificate.SharedKeys.v38962, maskMove494), (EN.Certificate.SharedKeys.v40056,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 244), mark74, mark244, template256, [
       (EN.Certificate.SharedKeys.v38973, maskMove494), (EN.Certificate.SharedKeys.v40064,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 245), mark74, mark245, template256, [
       (EN.Certificate.SharedKeys.v38992, maskMove494), (EN.Certificate.SharedKeys.v40077,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 246), mark74, mark246, template256, [
       (EN.Certificate.SharedKeys.v39018, maskMove494), (EN.Certificate.SharedKeys.v40082,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 247), mark74, mark247, template256, [
       (EN.Certificate.SharedKeys.v39022, maskMove494), (EN.Certificate.SharedKeys.v40089,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 248), mark74, mark248, template256, [
       (EN.Certificate.SharedKeys.v39000, maskMove494), (EN.Certificate.SharedKeys.v40014,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 249), mark74, mark249, template256, [
       (EN.Certificate.SharedKeys.v39024, maskMove494), (EN.Certificate.SharedKeys.v40091,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 250), mark74, mark250, template256, [
       (EN.Certificate.SharedKeys.v39007, maskMove494), (EN.Certificate.SharedKeys.v40037,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 251), mark74, mark251, template256, [
       (EN.Certificate.SharedKeys.v39013, maskMove494), (EN.Certificate.SharedKeys.v40047,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 252), mark74, mark252, template257, [
       (EN.Certificate.SharedKeys.v39053, maskMove496), (EN.Certificate.SharedKeys.v40161,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 253), mark74, mark253, template257, [
       (EN.Certificate.SharedKeys.v39064, maskMove496), (EN.Certificate.SharedKeys.v40169,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 254), mark74, mark254, template257, [
       (EN.Certificate.SharedKeys.v39083, maskMove496), (EN.Certificate.SharedKeys.v40182,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 255), mark74, mark255, template257, [
       (EN.Certificate.SharedKeys.v39041, maskMove496), (EN.Certificate.SharedKeys.v40106,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 256), mark74, mark256, template257, [
       (EN.Certificate.SharedKeys.v39109, maskMove496), (EN.Certificate.SharedKeys.v40187,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 257), mark74, mark257, template257, [
       (EN.Certificate.SharedKeys.v39113, maskMove496), (EN.Certificate.SharedKeys.v40194,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 258), mark74, mark258, template257, [
       (EN.Certificate.SharedKeys.v39091, maskMove496), (EN.Certificate.SharedKeys.v40119,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 259), mark74, mark259, template257, [
       (EN.Certificate.SharedKeys.v39115, maskMove496), (EN.Certificate.SharedKeys.v40196,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 260), mark74, mark260, template257, [
       (EN.Certificate.SharedKeys.v39098, maskMove496), (EN.Certificate.SharedKeys.v40142,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 261), mark74, mark261, template257, [
       (EN.Certificate.SharedKeys.v39104, maskMove496), (EN.Certificate.SharedKeys.v40152,
       maskMove1258)]⟩,
     ⟨(blockIndex 74), (blockIndex 262), mark74, mark262, template258, [
       (EN.Certificate.SharedKeys.v38975, maskMove514), (EN.Certificate.SharedKeys.v40066,
       maskMove1279)]⟩,
     ⟨(blockIndex 74), (blockIndex 263), mark74, mark263, template258, [
       (EN.Certificate.SharedKeys.v38964, maskMove514), (EN.Certificate.SharedKeys.v40058,
       maskMove1279)]⟩] (by checked_rfl)

end Representatives10336

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10368


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 264), mark74, mark264, template258, [
      (EN.Certificate.SharedKeys.v38994, maskMove514), (EN.Certificate.SharedKeys.v40079,
      maskMove1279)]⟩,
     ⟨(blockIndex 74), (blockIndex 265), mark74, mark265, template258, [
       (EN.Certificate.SharedKeys.v39020, maskMove514), (EN.Certificate.SharedKeys.v40084,
       maskMove1279)]⟩,
     ⟨(blockIndex 74), (blockIndex 266), mark74, mark266, template258, [
       (EN.Certificate.SharedKeys.v39029, maskMove514), (EN.Certificate.SharedKeys.v40094,
       maskMove1279)]⟩,
     ⟨(blockIndex 74), (blockIndex 267), mark74, mark267, template258, [
       (EN.Certificate.SharedKeys.v39024, maskMove514), (EN.Certificate.SharedKeys.v40091,
       maskMove1279)]⟩,
     ⟨(blockIndex 74), (blockIndex 268), mark74, mark268, template258, [
       (EN.Certificate.SharedKeys.v39002, maskMove514), (EN.Certificate.SharedKeys.v40016,
       maskMove1279)]⟩,
     ⟨(blockIndex 74), (blockIndex 269), mark74, mark269, template258, [
       (EN.Certificate.SharedKeys.v39009, maskMove514), (EN.Certificate.SharedKeys.v40039,
       maskMove1279)]⟩,
     ⟨(blockIndex 74), (blockIndex 270), mark74, mark270, template258, [
       (EN.Certificate.SharedKeys.v39015, maskMove514), (EN.Certificate.SharedKeys.v40049,
       maskMove1279)]⟩,
     ⟨(blockIndex 74), (blockIndex 271), mark74, mark271, template259, [
       (EN.Certificate.SharedKeys.v39066, maskMove516), (EN.Certificate.SharedKeys.v40171,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 272), mark74, mark272, template259, [
       (EN.Certificate.SharedKeys.v39055, maskMove516), (EN.Certificate.SharedKeys.v40163,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 273), mark74, mark273, template259, [
       (EN.Certificate.SharedKeys.v39085, maskMove516), (EN.Certificate.SharedKeys.v40184,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 274), mark74, mark274, template259, [
       (EN.Certificate.SharedKeys.v39043, maskMove516), (EN.Certificate.SharedKeys.v40108,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 275), mark74, mark275, template259, [
       (EN.Certificate.SharedKeys.v39111, maskMove516), (EN.Certificate.SharedKeys.v40189,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 276), mark74, mark276, template259, [
       (EN.Certificate.SharedKeys.v39120, maskMove516), (EN.Certificate.SharedKeys.v40199,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 277), mark74, mark277, template259, [
       (EN.Certificate.SharedKeys.v39115, maskMove516), (EN.Certificate.SharedKeys.v40196,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 278), mark74, mark278, template259, [
       (EN.Certificate.SharedKeys.v39093, maskMove516), (EN.Certificate.SharedKeys.v40121,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 279), mark74, mark279, template259, [
       (EN.Certificate.SharedKeys.v39100, maskMove516), (EN.Certificate.SharedKeys.v40144,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 280), mark74, mark280, template259, [
       (EN.Certificate.SharedKeys.v39106, maskMove516), (EN.Certificate.SharedKeys.v40154,
       maskMove1282)]⟩,
     ⟨(blockIndex 74), (blockIndex 281), mark74, mark281, template260, [
       (EN.Certificate.SharedKeys.v39833, maskMove519), (EN.Certificate.SharedKeys.v40244,
       maskMove1287)]⟩,
     ⟨(blockIndex 74), (blockIndex 282), mark74, mark282, template260, [
       (EN.Certificate.SharedKeys.v39835, maskMove520), (EN.Certificate.SharedKeys.v40246,
       maskMove1288)]⟩,
     ⟨(blockIndex 74), (blockIndex 283), mark74, mark283, template260, [
       (EN.Certificate.SharedKeys.v39847, maskMove519), (EN.Certificate.SharedKeys.v40255,
       maskMove1287)]⟩,
     ⟨(blockIndex 74), (blockIndex 284), mark74, mark284, template260, [
       (EN.Certificate.SharedKeys.v39850, maskMove519), (EN.Certificate.SharedKeys.v40258,
       maskMove1287)]⟩,
     ⟨(blockIndex 74), (blockIndex 285), mark74, mark285, template260, [
       (EN.Certificate.SharedKeys.v39851, maskMove519), (EN.Certificate.SharedKeys.v40263,
       maskMove1287)]⟩,
     ⟨(blockIndex 74), (blockIndex 286), mark74, mark286, template260, [
       (EN.Certificate.SharedKeys.v39834, maskMove521), (EN.Certificate.SharedKeys.v40211,
       maskMove1287)]⟩,
     ⟨(blockIndex 74), (blockIndex 287), mark74, mark287, template260, [
       (EN.Certificate.SharedKeys.v39853, maskMove519), (EN.Certificate.SharedKeys.v40264,
       maskMove1287)]⟩,
     ⟨(blockIndex 74), (blockIndex 288), mark74, mark288, template260, [
       (EN.Certificate.SharedKeys.v39836, maskMove522), (EN.Certificate.SharedKeys.v40213,
       maskMove1288)]⟩,
     ⟨(blockIndex 74), (blockIndex 289), mark74, mark289, template260, [
       (EN.Certificate.SharedKeys.v39843, maskMove521), (EN.Certificate.SharedKeys.v40230,
       maskMove1287)]⟩,
     ⟨(blockIndex 74), (blockIndex 290), mark74, mark290, template260, [
       (EN.Certificate.SharedKeys.v39848, maskMove521), (EN.Certificate.SharedKeys.v40237,
       maskMove1287)]⟩,
     ⟨(blockIndex 74), (blockIndex 291), mark74, mark291, template261, [
       (EN.Certificate.SharedKeys.v39870, maskMove525), (EN.Certificate.SharedKeys.v40320,
       maskMove1293)]⟩,
     ⟨(blockIndex 74), (blockIndex 292), mark74, mark292, template261, [
       (EN.Certificate.SharedKeys.v39872, maskMove526), (EN.Certificate.SharedKeys.v40322,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 293), mark74, mark293, template261, [
       (EN.Certificate.SharedKeys.v39884, maskMove525), (EN.Certificate.SharedKeys.v40331,
       maskMove1293)]⟩,
     ⟨(blockIndex 74), (blockIndex 294), mark74, mark294, template261, [
       (EN.Certificate.SharedKeys.v39860, maskMove525), (EN.Certificate.SharedKeys.v40275,
       maskMove1293)]⟩,
     ⟨(blockIndex 74), (blockIndex 295), mark74, mark295, template261, [
       (EN.Certificate.SharedKeys.v39887, maskMove525), (EN.Certificate.SharedKeys.v40334,
       maskMove1293)]⟩] (by checked_rfl)

end Representatives10368

namespace Representatives10400


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 296), mark74, mark296, template261, [
      (EN.Certificate.SharedKeys.v39888, maskMove525), (EN.Certificate.SharedKeys.v40339,
      maskMove1293)]⟩,
     ⟨(blockIndex 74), (blockIndex 297), mark74, mark297, template261, [
       (EN.Certificate.SharedKeys.v39871, maskMove527), (EN.Certificate.SharedKeys.v40287,
       maskMove1293)]⟩,
     ⟨(blockIndex 74), (blockIndex 298), mark74, mark298, template261, [
       (EN.Certificate.SharedKeys.v39890, maskMove525), (EN.Certificate.SharedKeys.v40340,
       maskMove1293)]⟩,
     ⟨(blockIndex 74), (blockIndex 299), mark74, mark299, template261, [
       (EN.Certificate.SharedKeys.v39873, maskMove528), (EN.Certificate.SharedKeys.v40289,
       maskMove1294)]⟩,
     ⟨(blockIndex 74), (blockIndex 300), mark74, mark300, template261, [
       (EN.Certificate.SharedKeys.v39880, maskMove527), (EN.Certificate.SharedKeys.v40306,
       maskMove1293)]⟩,
     ⟨(blockIndex 74), (blockIndex 301), mark74, mark301, template261, [
       (EN.Certificate.SharedKeys.v39885, maskMove527), (EN.Certificate.SharedKeys.v40313,
       maskMove1293)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), mark75, mark75, template235, [
       (EN.Certificate.SharedKeys.v21019, maskMove125), (EN.Certificate.SharedKeys.v30855,
       maskMove861)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), mark75, mark77, template235, [
       (EN.Certificate.SharedKeys.v21022, maskMove125), (EN.Certificate.SharedKeys.v30858,
       maskMove861)]⟩,
     ⟨(blockIndex 75), (blockIndex 78), mark75, mark78, template236, [
       (EN.Certificate.SharedKeys.v08944, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 79), mark75, mark79, template237, [
       (EN.Certificate.SharedKeys.v22586, maskMove155), (EN.Certificate.SharedKeys.v30335,
       maskMove883)]⟩,
     ⟨(blockIndex 75), (blockIndex 80), mark75, mark80, template236, [
       (EN.Certificate.SharedKeys.v08958, maskMove15)]⟩,
     ⟨(blockIndex 75), (blockIndex 81), mark75, mark81, template237, [
       (EN.Certificate.SharedKeys.v22587, maskMove156), (EN.Certificate.SharedKeys.v30336,
       maskMove884)]⟩,
     ⟨(blockIndex 75), (blockIndex 82), mark75, mark82, template236, [
       (EN.Certificate.SharedKeys.v09016, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 83), mark75, mark83, template237, [
       (EN.Certificate.SharedKeys.v22598, maskMove155), (EN.Certificate.SharedKeys.v30343,
       maskMove883)]⟩,
     ⟨(blockIndex 75), (blockIndex 84), mark75, mark84, template236, [
       (EN.Certificate.SharedKeys.v09036, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 85), mark75, mark85, template237, [
       (EN.Certificate.SharedKeys.v22609, maskMove155), (EN.Certificate.SharedKeys.v30354,
       maskMove883)]⟩,
     ⟨(blockIndex 75), (blockIndex 86), mark75, mark86, template236, [
       (EN.Certificate.SharedKeys.v09057, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 87), mark75, mark87, template237, [
       (EN.Certificate.SharedKeys.v22603, maskMove155), (EN.Certificate.SharedKeys.v30351,
       maskMove883)]⟩,
     ⟨(blockIndex 75), (blockIndex 88), mark75, mark88, template236, [
       (EN.Certificate.SharedKeys.v09070, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 89), mark75, mark89, template237, [
       (EN.Certificate.SharedKeys.v22604, maskMove156), (EN.Certificate.SharedKeys.v30352,
       maskMove883)]⟩,
     ⟨(blockIndex 75), (blockIndex 90), mark75, mark90, template237, [
       (EN.Certificate.SharedKeys.v22607, maskMove155), (EN.Certificate.SharedKeys.v30353,
       maskMove883)]⟩,
     ⟨(blockIndex 75), (blockIndex 91), mark75, mark91, template238, [
       (EN.Certificate.SharedKeys.v23085, maskMove159), (EN.Certificate.SharedKeys.v30672,
       maskMove889)]⟩,
     ⟨(blockIndex 75), (blockIndex 92), mark75, mark92, template238, [
       (EN.Certificate.SharedKeys.v23086, maskMove160), (EN.Certificate.SharedKeys.v30673,
       maskMove890)]⟩,
     ⟨(blockIndex 75), (blockIndex 93), mark75, mark93, template238, [
       (EN.Certificate.SharedKeys.v23104, maskMove159), (EN.Certificate.SharedKeys.v30687,
       maskMove889)]⟩,
     ⟨(blockIndex 75), (blockIndex 94), mark75, mark94, template238, [
       (EN.Certificate.SharedKeys.v23099, maskMove159), (EN.Certificate.SharedKeys.v30681,
       maskMove889)]⟩,
     ⟨(blockIndex 75), (blockIndex 95), mark75, mark95, template238, [
       (EN.Certificate.SharedKeys.v23115, maskMove159), (EN.Certificate.SharedKeys.v30698,
       maskMove889)]⟩,
     ⟨(blockIndex 75), (blockIndex 96), mark75, mark96, template238, [
       (EN.Certificate.SharedKeys.v23109, maskMove159), (EN.Certificate.SharedKeys.v30695,
       maskMove889)]⟩,
     ⟨(blockIndex 75), (blockIndex 97), mark75, mark97, template238, [
       (EN.Certificate.SharedKeys.v23110, maskMove160), (EN.Certificate.SharedKeys.v30696,
       maskMove889)]⟩,
     ⟨(blockIndex 75), (blockIndex 98), mark75, mark98, template238, [
       (EN.Certificate.SharedKeys.v23113, maskMove159), (EN.Certificate.SharedKeys.v30697,
       maskMove889)]⟩,
     ⟨(blockIndex 75), (blockIndex 99), mark75, mark99, template239, [
       (EN.Certificate.SharedKeys.v26779, maskMove162), (EN.Certificate.SharedKeys.v36820,
       maskMove894)]⟩,
     ⟨(blockIndex 75), (blockIndex 100), mark75, mark100, template239, [
       (EN.Certificate.SharedKeys.v26789, maskMove162), (EN.Certificate.SharedKeys.v36830,
       maskMove893)]⟩,
     ⟨(blockIndex 75), (blockIndex 101), mark75, mark101, template239, [
       (EN.Certificate.SharedKeys.v26806, maskMove162), (EN.Certificate.SharedKeys.v36837,
       maskMove894)]⟩] (by checked_rfl)

end Representatives10400

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10432


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 102), mark75, mark102, template239, [
      (EN.Certificate.SharedKeys.v26819, maskMove162), (EN.Certificate.SharedKeys.v36844,
      maskMove893)]⟩,
     ⟨(blockIndex 75), (blockIndex 103), mark75, mark103, template239, [
       (EN.Certificate.SharedKeys.v26813, maskMove162), (EN.Certificate.SharedKeys.v36843,
       maskMove894)]⟩,
     ⟨(blockIndex 75), (blockIndex 104), mark75, mark104, template239, [
       (EN.Certificate.SharedKeys.v26825, maskMove162), (EN.Certificate.SharedKeys.v36845,
       maskMove894)]⟩,
     ⟨(blockIndex 75), (blockIndex 105), mark75, mark105, template239, [
       (EN.Certificate.SharedKeys.v26826, maskMove162), (EN.Certificate.SharedKeys.v36848,
       maskMove894)]⟩,
     ⟨(blockIndex 75), (blockIndex 106), mark75, mark106, template239, [
       (EN.Certificate.SharedKeys.v26827, maskMove162), (EN.Certificate.SharedKeys.v36849,
       maskMove894)]⟩,
     ⟨(blockIndex 75), (blockIndex 107), mark75, mark107, template240, [
       (EN.Certificate.SharedKeys.v27126, maskMove164), (EN.Certificate.SharedKeys.v36914,
       maskMove899)]⟩,
     ⟨(blockIndex 75), (blockIndex 108), mark75, mark108, template240, [
       (EN.Certificate.SharedKeys.v27137, maskMove164), (EN.Certificate.SharedKeys.v36924,
       maskMove899)]⟩,
     ⟨(blockIndex 75), (blockIndex 109), mark75, mark109, template240, [
       (EN.Certificate.SharedKeys.v27164, maskMove164), (EN.Certificate.SharedKeys.v36939,
       maskMove899)]⟩,
     ⟨(blockIndex 75), (blockIndex 110), mark75, mark110, template240, [
       (EN.Certificate.SharedKeys.v27147, maskMove164), (EN.Certificate.SharedKeys.v36924,
       maskMove900)]⟩,
     ⟨(blockIndex 75), (blockIndex 111), mark75, mark111, template240, [
       (EN.Certificate.SharedKeys.v27171, maskMove164), (EN.Certificate.SharedKeys.v36945,
       maskMove899)]⟩,
     ⟨(blockIndex 75), (blockIndex 112), mark75, mark112, template240, [
       (EN.Certificate.SharedKeys.v27177, maskMove164), (EN.Certificate.SharedKeys.v36952,
       maskMove899)]⟩,
     ⟨(blockIndex 75), (blockIndex 113), mark75, mark113, template240, [
       (EN.Certificate.SharedKeys.v27182, maskMove164), (EN.Certificate.SharedKeys.v36945,
       maskMove900)]⟩,
     ⟨(blockIndex 75), (blockIndex 114), mark75, mark114, template240, [
       (EN.Certificate.SharedKeys.v27187, maskMove164), (EN.Certificate.SharedKeys.v36954,
       maskMove899)]⟩,
     ⟨(blockIndex 75), (blockIndex 115), mark75, mark115, template240, [
       (EN.Certificate.SharedKeys.v27189, maskMove164), (EN.Certificate.SharedKeys.v36954,
       maskMove900)]⟩,
     ⟨(blockIndex 75), (blockIndex 116), mark75, mark116, template241, [
       (EN.Certificate.SharedKeys.v26793, maskMove195), (EN.Certificate.SharedKeys.v36832,
       maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 117), mark75, mark117, template241, [
       (EN.Certificate.SharedKeys.v26783, maskMove195), (EN.Certificate.SharedKeys.v36822,
       maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 118), mark75, mark118, template241, [
       (EN.Certificate.SharedKeys.v26810, maskMove195), (EN.Certificate.SharedKeys.v36839,
       maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 119), mark75, mark119, template241, [
       (EN.Certificate.SharedKeys.v26823, maskMove195), (EN.Certificate.SharedKeys.v36846,
       maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 120), mark75, mark120, template241, [
       (EN.Certificate.SharedKeys.v26835, maskMove195), (EN.Certificate.SharedKeys.v36857,
       maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 121), mark75, mark121, template241, [
       (EN.Certificate.SharedKeys.v26817, maskMove195), (EN.Certificate.SharedKeys.v36852,
       maskMove922)]⟩,
     ⟨(blockIndex 75), (blockIndex 122), mark75, mark122, template241, [
       (EN.Certificate.SharedKeys.v26832, maskMove195), (EN.Certificate.SharedKeys.v36852,
       maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 123), mark75, mark123, template241, [
       (EN.Certificate.SharedKeys.v26837, maskMove195), (EN.Certificate.SharedKeys.v36858,
       maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 124), mark75, mark124, template242, [
       (EN.Certificate.SharedKeys.v27139, maskMove197), (EN.Certificate.SharedKeys.v36926,
       maskMove927)]⟩,
     ⟨(blockIndex 75), (blockIndex 125), mark75, mark125, template242, [
       (EN.Certificate.SharedKeys.v27128, maskMove197), (EN.Certificate.SharedKeys.v36916,
       maskMove927)]⟩,
     ⟨(blockIndex 75), (blockIndex 126), mark75, mark126, template242, [
       (EN.Certificate.SharedKeys.v27166, maskMove197), (EN.Certificate.SharedKeys.v36941,
       maskMove927)]⟩,
     ⟨(blockIndex 75), (blockIndex 127), mark75, mark127, template242, [
       (EN.Certificate.SharedKeys.v27149, maskMove197), (EN.Certificate.SharedKeys.v36928,
       maskMove928)]⟩,
     ⟨(blockIndex 75), (blockIndex 128), mark75, mark128, template242, [
       (EN.Certificate.SharedKeys.v27173, maskMove197), (EN.Certificate.SharedKeys.v36947,
       maskMove927)]⟩,
     ⟨(blockIndex 75), (blockIndex 129), mark75, mark129, template242, [
       (EN.Certificate.SharedKeys.v27191, maskMove197), (EN.Certificate.SharedKeys.v36959,
       maskMove927)]⟩,
     ⟨(blockIndex 75), (blockIndex 130), mark75, mark130, template242, [
       (EN.Certificate.SharedKeys.v27179, maskMove197), (EN.Certificate.SharedKeys.v36956,
       maskMove927)]⟩,
     ⟨(blockIndex 75), (blockIndex 131), mark75, mark131, template242, [
       (EN.Certificate.SharedKeys.v27184, maskMove197), (EN.Certificate.SharedKeys.v36949,
       maskMove928)]⟩,
     ⟨(blockIndex 75), (blockIndex 132), mark75, mark132, template242, [
       (EN.Certificate.SharedKeys.v27194, maskMove197), (EN.Certificate.SharedKeys.v36961,
       maskMove927)]⟩,
     ⟨(blockIndex 75), (blockIndex 133), mark75, mark133, template243, [
       (EN.Certificate.SharedKeys.v30945, maskMove202), (EN.Certificate.SharedKeys.v37930,
       maskMove933)]⟩] (by checked_rfl)

end Representatives10432

namespace Representatives10464


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 134), mark75, mark134, template243, [
      (EN.Certificate.SharedKeys.v30947, maskMove204), (EN.Certificate.SharedKeys.v37933,
      maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 135), mark75, mark135, template243, [
       (EN.Certificate.SharedKeys.v30958, maskMove202), (EN.Certificate.SharedKeys.v37948,
       maskMove933)]⟩,
     ⟨(blockIndex 75), (blockIndex 136), mark75, mark136, template243, [
       (EN.Certificate.SharedKeys.v30962, maskMove202), (EN.Certificate.SharedKeys.v37954,
       maskMove933)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), mark75, mark137, template243, [
       (EN.Certificate.SharedKeys.v30966, maskMove202), (EN.Certificate.SharedKeys.v37967,
       maskMove933)]⟩,
     ⟨(blockIndex 75), (blockIndex 138), mark75, mark138, template243, [
       (EN.Certificate.SharedKeys.v30966, maskMove203), (EN.Certificate.SharedKeys.v37959,
       maskMove933)]⟩,
     ⟨(blockIndex 75), (blockIndex 139), mark75, mark139, template243, [
       (EN.Certificate.SharedKeys.v30969, maskMove204), (EN.Certificate.SharedKeys.v37969,
       maskMove933)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), mark75, mark140, template243, [
       (EN.Certificate.SharedKeys.v30969, maskMove205), (EN.Certificate.SharedKeys.v37962,
       maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), mark75, mark141, template243, [
       (EN.Certificate.SharedKeys.v30973, maskMove202), (EN.Certificate.SharedKeys.v37971,
       maskMove933)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), mark75, mark142, template244, [
       (EN.Certificate.SharedKeys.v31103, maskMove208), (EN.Certificate.SharedKeys.v37984,
       maskMove945)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), mark75, mark143, template244, [
       (EN.Certificate.SharedKeys.v31106, maskMove209), (EN.Certificate.SharedKeys.v37987,
       maskMove947)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), mark75, mark144, template244, [
       (EN.Certificate.SharedKeys.v31127, maskMove208), (EN.Certificate.SharedKeys.v37996,
       maskMove945)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), mark75, mark145, template244, [
       (EN.Certificate.SharedKeys.v31114, maskMove208), (EN.Certificate.SharedKeys.v37987,
       maskMove948)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), mark75, mark146, template244, [
       (EN.Certificate.SharedKeys.v31132, maskMove208), (EN.Certificate.SharedKeys.v38000,
       maskMove945)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), mark75, mark147, template244, [
       (EN.Certificate.SharedKeys.v31142, maskMove208), (EN.Certificate.SharedKeys.v38005,
       maskMove945)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), mark75, mark148, template244, [
       (EN.Certificate.SharedKeys.v31136, maskMove208), (EN.Certificate.SharedKeys.v38000,
       maskMove946)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), mark75, mark149, template244, [
       (EN.Certificate.SharedKeys.v31144, maskMove209), (EN.Certificate.SharedKeys.v38007,
       maskMove945)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), mark75, mark150, template244, [
       (EN.Certificate.SharedKeys.v31139, maskMove209), (EN.Certificate.SharedKeys.v38002,
       maskMove949)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), mark75, mark151, template244, [
       (EN.Certificate.SharedKeys.v31148, maskMove208), (EN.Certificate.SharedKeys.v38007,
       maskMove946)]⟩,
     ⟨(blockIndex 75), (blockIndex 152), mark75, mark152, template245, [
       (EN.Certificate.SharedKeys.v08943, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), mark75, mark153, template246, [
       (EN.Certificate.SharedKeys.v28109, maskMove298), (EN.Certificate.SharedKeys.v37016,
       maskMove1055)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), mark75, mark154, template245, [
       (EN.Certificate.SharedKeys.v08957, maskMove15)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), mark75, mark155, template246, [
       (EN.Certificate.SharedKeys.v28112, maskMove299), (EN.Certificate.SharedKeys.v37019,
       maskMove1057)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), mark75, mark156, template245, [
       (EN.Certificate.SharedKeys.v09015, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), mark75, mark157, template246, [
       (EN.Certificate.SharedKeys.v28121, maskMove298), (EN.Certificate.SharedKeys.v37023,
       maskMove1057)]⟩,
     ⟨(blockIndex 75), (blockIndex 158), mark75, mark158, template245, [
       (EN.Certificate.SharedKeys.v09035, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 159), mark75, mark159, template246, [
       (EN.Certificate.SharedKeys.v28103, maskMove298), (EN.Certificate.SharedKeys.v37010,
       maskMove1057)]⟩,
     ⟨(blockIndex 75), (blockIndex 160), mark75, mark160, template245, [
       (EN.Certificate.SharedKeys.v09056, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 161), mark75, mark161, template246, [
       (EN.Certificate.SharedKeys.v28118, maskMove298), (EN.Certificate.SharedKeys.v37017,
       maskMove1057)]⟩,
     ⟨(blockIndex 75), (blockIndex 162), mark75, mark162, template245, [
       (EN.Certificate.SharedKeys.v09069, maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 163), mark75, mark163, template246, [
       (EN.Certificate.SharedKeys.v28120, maskMove298), (EN.Certificate.SharedKeys.v37020,
       maskMove1057)]⟩,
     ⟨(blockIndex 75), (blockIndex 164), mark75, mark164, template246, [
       (EN.Certificate.SharedKeys.v28122, maskMove298), (EN.Certificate.SharedKeys.v37024,
       maskMove1057)]⟩,
     ⟨(blockIndex 75), (blockIndex 165), mark75, mark165, template247, [
       (EN.Certificate.SharedKeys.v32560, maskMove306), (EN.Certificate.SharedKeys.v38198,
       maskMove1060)]⟩] (by checked_rfl)

end Representatives10464

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock339.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10496


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 166), mark75, mark166, template247, [
      (EN.Certificate.SharedKeys.v32563, maskMove308), (EN.Certificate.SharedKeys.v38200,
      maskMove1061)]⟩,
     ⟨(blockIndex 75), (blockIndex 167), mark75, mark167, template247, [
       (EN.Certificate.SharedKeys.v32572, maskMove306), (EN.Certificate.SharedKeys.v38213,
       maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 168), mark75, mark168, template247, [
       (EN.Certificate.SharedKeys.v32572, maskMove307), (EN.Certificate.SharedKeys.v38189,
       maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 169), mark75, mark169, template247, [
       (EN.Certificate.SharedKeys.v32554, maskMove306), (EN.Certificate.SharedKeys.v38225,
       maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 170), mark75, mark170, template247, [
       (EN.Certificate.SharedKeys.v32569, maskMove306), (EN.Certificate.SharedKeys.v38228,
       maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 171), mark75, mark171, template247, [
       (EN.Certificate.SharedKeys.v32571, maskMove306), (EN.Certificate.SharedKeys.v38230,
       maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 172), mark75, mark172, template247, [
       (EN.Certificate.SharedKeys.v32574, maskMove306), (EN.Certificate.SharedKeys.v38222,
       maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 173), mark75, mark173, template248, [
       (EN.Certificate.SharedKeys.v28721, maskMove311), (EN.Certificate.SharedKeys.v37141,
       maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 174), mark75, mark174, template248, [
       (EN.Certificate.SharedKeys.v28733, maskMove311), (EN.Certificate.SharedKeys.v37162,
       maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 175), mark75, mark175, template248, [
       (EN.Certificate.SharedKeys.v28736, maskMove311), (EN.Certificate.SharedKeys.v37166,
       maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 176), mark75, mark176, template248, [
       (EN.Certificate.SharedKeys.v28711, maskMove311), (EN.Certificate.SharedKeys.v37130,
       maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 177), mark75, mark177, template248, [
       (EN.Certificate.SharedKeys.v28732, maskMove311), (EN.Certificate.SharedKeys.v37161,
       maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 178), mark75, mark178, template248, [
       (EN.Certificate.SharedKeys.v28731, maskMove311), (EN.Certificate.SharedKeys.v37151,
       maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 179), mark75, mark179, template248, [
       (EN.Certificate.SharedKeys.v28735, maskMove311), (EN.Certificate.SharedKeys.v37164,
       maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), mark75, mark180, template248, [
       (EN.Certificate.SharedKeys.v28737, maskMove311), (EN.Certificate.SharedKeys.v37168,
       maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 181), mark75, mark181, template249, [
       (EN.Certificate.SharedKeys.v32788, maskMove314), (EN.Certificate.SharedKeys.v38762,
       maskMove1066)]⟩,
     ⟨(blockIndex 75), (blockIndex 182), mark75, mark182, template249, [
       (EN.Certificate.SharedKeys.v32809, maskMove314), (EN.Certificate.SharedKeys.v38772,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 183), mark75, mark183, template249, [
       (EN.Certificate.SharedKeys.v32813, maskMove314), (EN.Certificate.SharedKeys.v38781,
       maskMove1066)]⟩,
     ⟨(blockIndex 75), (blockIndex 184), mark75, mark184, template249, [
       (EN.Certificate.SharedKeys.v32812, maskMove314), (EN.Certificate.SharedKeys.v38756,
       maskMove1065)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), mark75, mark185, template249, [
       (EN.Certificate.SharedKeys.v32777, maskMove314), (EN.Certificate.SharedKeys.v38750,
       maskMove1066)]⟩,
     ⟨(blockIndex 75), (blockIndex 186), mark75, mark186, template249, [
       (EN.Certificate.SharedKeys.v32808, maskMove314), (EN.Certificate.SharedKeys.v38777,
       maskMove1066)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), mark75, mark187, template249, [
       (EN.Certificate.SharedKeys.v32798, maskMove314), (EN.Certificate.SharedKeys.v38767,
       maskMove1066)]⟩,
     ⟨(blockIndex 75), (blockIndex 188), mark75, mark188, template249, [
       (EN.Certificate.SharedKeys.v32811, maskMove314), (EN.Certificate.SharedKeys.v38779,
       maskMove1066)]⟩,
     ⟨(blockIndex 75), (blockIndex 189), mark75, mark189, template249, [
       (EN.Certificate.SharedKeys.v32815, maskMove314), (EN.Certificate.SharedKeys.v38783,
       maskMove1066)]⟩,
     ⟨(blockIndex 75), (blockIndex 190), mark75, mark190, template250, [
       (EN.Certificate.SharedKeys.v28755, maskMove335), (EN.Certificate.SharedKeys.v37178,
       maskMove1094)]⟩,
     ⟨(blockIndex 75), (blockIndex 191), mark75, mark191, template250, [
       (EN.Certificate.SharedKeys.v28725, maskMove335), (EN.Certificate.SharedKeys.v37144,
       maskMove1094)]⟩,
     ⟨(blockIndex 75), (blockIndex 192), mark75, mark192, template250, [
       (EN.Certificate.SharedKeys.v28762, maskMove335), (EN.Certificate.SharedKeys.v37187,
       maskMove1094)]⟩,
     ⟨(blockIndex 75), (blockIndex 193), mark75, mark193, template250, [
       (EN.Certificate.SharedKeys.v28715, maskMove335), (EN.Certificate.SharedKeys.v37133,
       maskMove1094)]⟩,
     ⟨(blockIndex 75), (blockIndex 194), mark75, mark194, template250, [
       (EN.Certificate.SharedKeys.v28761, maskMove335), (EN.Certificate.SharedKeys.v37185,
       maskMove1094)]⟩,
     ⟨(blockIndex 75), (blockIndex 195), mark75, mark195, template250, [
       (EN.Certificate.SharedKeys.v28749, maskMove335), (EN.Certificate.SharedKeys.v37171,
       maskMove1094)]⟩,
     ⟨(blockIndex 75), (blockIndex 196), mark75, mark196, template250, [
       (EN.Certificate.SharedKeys.v28742, maskMove335), (EN.Certificate.SharedKeys.v37154,
       maskMove1094)]⟩,
     ⟨(blockIndex 75), (blockIndex 197), mark75, mark197, template250, [
       (EN.Certificate.SharedKeys.v28763, maskMove335), (EN.Certificate.SharedKeys.v37189,
       maskMove1094)]⟩] (by checked_rfl)

end Representatives10496

namespace Representatives10528


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 198), mark75, mark198, template251, [
      (EN.Certificate.SharedKeys.v32825, maskMove338), (EN.Certificate.SharedKeys.v38774,
      maskMove1096)]⟩,
     ⟨(blockIndex 75), (blockIndex 199), mark75, mark199, template251, [
       (EN.Certificate.SharedKeys.v32791, maskMove338), (EN.Certificate.SharedKeys.v38764,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 200), mark75, mark200, template251, [
       (EN.Certificate.SharedKeys.v32834, maskMove338), (EN.Certificate.SharedKeys.v38788,
       maskMove1096)]⟩,
     ⟨(blockIndex 75), (blockIndex 201), mark75, mark201, template251, [
       (EN.Certificate.SharedKeys.v32833, maskMove338), (EN.Certificate.SharedKeys.v38758,
       maskMove1096)]⟩,
     ⟨(blockIndex 75), (blockIndex 202), mark75, mark202, template251, [
       (EN.Certificate.SharedKeys.v32780, maskMove338), (EN.Certificate.SharedKeys.v38753,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 203), mark75, mark203, template251, [
       (EN.Certificate.SharedKeys.v32832, maskMove338), (EN.Certificate.SharedKeys.v38791,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 204), mark75, mark204, template251, [
       (EN.Certificate.SharedKeys.v32818, maskMove338), (EN.Certificate.SharedKeys.v38785,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 205), mark75, mark205, template251, [
       (EN.Certificate.SharedKeys.v32801, maskMove338), (EN.Certificate.SharedKeys.v38770,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), mark75, mark206, template251, [
       (EN.Certificate.SharedKeys.v32836, maskMove338), (EN.Certificate.SharedKeys.v38793,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), mark75, mark207, template252, [
       (EN.Certificate.SharedKeys.v29952, maskMove347), (EN.Certificate.SharedKeys.v37519,
       maskMove1100)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), mark75, mark208, template252, [
       (EN.Certificate.SharedKeys.v29956, maskMove348), (EN.Certificate.SharedKeys.v37523,
       maskMove1101)]⟩,
     ⟨(blockIndex 75), (blockIndex 209), mark75, mark209, template252, [
       (EN.Certificate.SharedKeys.v29974, maskMove347), (EN.Certificate.SharedKeys.v37534,
       maskMove1100)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), mark75, mark210, template252, [
       (EN.Certificate.SharedKeys.v29945, maskMove347), (EN.Certificate.SharedKeys.v37513,
       maskMove1100)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), mark75, mark211, template252, [
       (EN.Certificate.SharedKeys.v29971, maskMove347), (EN.Certificate.SharedKeys.v37530,
       maskMove1100)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), mark75, mark212, template252, [
       (EN.Certificate.SharedKeys.v29962, maskMove347), (EN.Certificate.SharedKeys.v37519,
       maskMove1102)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), mark75, mark213, template252, [
       (EN.Certificate.SharedKeys.v29973, maskMove347), (EN.Certificate.SharedKeys.v37532,
       maskMove1100)]⟩,
     ⟨(blockIndex 75), (blockIndex 214), mark75, mark214, template252, [
       (EN.Certificate.SharedKeys.v29965, maskMove348), (EN.Certificate.SharedKeys.v37523,
       maskMove1103)]⟩,
     ⟨(blockIndex 75), (blockIndex 215), mark75, mark215, template252, [
       (EN.Certificate.SharedKeys.v29976, maskMove347), (EN.Certificate.SharedKeys.v37534,
       maskMove1102)]⟩,
     ⟨(blockIndex 75), (blockIndex 216), mark75, mark216, template253, [
       (EN.Certificate.SharedKeys.v33888, maskMove357), (EN.Certificate.SharedKeys.v39810,
       maskMove1108)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), mark75, mark217, template253, [
       (EN.Certificate.SharedKeys.v33892, maskMove358), (EN.Certificate.SharedKeys.v39813,
       maskMove1109)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), mark75, mark218, template253, [
       (EN.Certificate.SharedKeys.v33913, maskMove357), (EN.Certificate.SharedKeys.v39820,
       maskMove1108)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), mark75, mark219, template253, [
       (EN.Certificate.SharedKeys.v33912, maskMove357), (EN.Certificate.SharedKeys.v39806,
       maskMove1106)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), mark75, mark220, template253, [
       (EN.Certificate.SharedKeys.v33880, maskMove357), (EN.Certificate.SharedKeys.v39803,
       maskMove1108)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), mark75, mark221, template253, [
       (EN.Certificate.SharedKeys.v33909, maskMove357), (EN.Certificate.SharedKeys.v39816,
       maskMove1108)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), mark75, mark222, template253, [
       (EN.Certificate.SharedKeys.v33899, maskMove357), (EN.Certificate.SharedKeys.v39810,
       maskMove1110)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), mark75, mark223, template253, [
       (EN.Certificate.SharedKeys.v33911, maskMove357), (EN.Certificate.SharedKeys.v39818,
       maskMove1108)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), mark75, mark224, template253, [
       (EN.Certificate.SharedKeys.v33902, maskMove358), (EN.Certificate.SharedKeys.v39813,
       maskMove1111)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), mark75, mark225, template253, [
       (EN.Certificate.SharedKeys.v33915, maskMove357), (EN.Certificate.SharedKeys.v39820,
       maskMove1110)]⟩,
     ⟨(blockIndex 75), (blockIndex 226), mark75, mark226, template254, [
       (EN.Certificate.SharedKeys.v38361, maskMove487), (EN.Certificate.SharedKeys.v39921,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 227), mark75, mark227, template254, [
       (EN.Certificate.SharedKeys.v38363, maskMove488), (EN.Certificate.SharedKeys.v39923,
       maskMove1246)]⟩,
     ⟨(blockIndex 75), (blockIndex 228), mark75, mark228, template254, [
       (EN.Certificate.SharedKeys.v38376, maskMove487), (EN.Certificate.SharedKeys.v39932,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 229), mark75, mark229, template254, [
       (EN.Certificate.SharedKeys.v38388, maskMove487), (EN.Certificate.SharedKeys.v39935,
       maskMove1245)]⟩] (by checked_rfl)

end Representatives10528

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10560


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 230), mark75, mark230, template254, [
      (EN.Certificate.SharedKeys.v38390, maskMove487), (EN.Certificate.SharedKeys.v39938,
      maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 231), mark75, mark231, template254, [
       (EN.Certificate.SharedKeys.v38392, maskMove488), (EN.Certificate.SharedKeys.v39940,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 232), mark75, mark232, template254, [
       (EN.Certificate.SharedKeys.v38381, maskMove487), (EN.Certificate.SharedKeys.v39907,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 233), mark75, mark233, template254, [
       (EN.Certificate.SharedKeys.v38385, maskMove487), (EN.Certificate.SharedKeys.v39914,
       maskMove1245)]⟩,
     ⟨(blockIndex 75), (blockIndex 234), mark75, mark234, template255, [
       (EN.Certificate.SharedKeys.v38412, maskMove491), (EN.Certificate.SharedKeys.v39982,
       maskMove1251)]⟩,
     ⟨(blockIndex 75), (blockIndex 235), mark75, mark235, template255, [
       (EN.Certificate.SharedKeys.v38414, maskMove492), (EN.Certificate.SharedKeys.v39984,
       maskMove1252)]⟩,
     ⟨(blockIndex 75), (blockIndex 236), mark75, mark236, template255, [
       (EN.Certificate.SharedKeys.v38427, maskMove491), (EN.Certificate.SharedKeys.v39993,
       maskMove1251)]⟩,
     ⟨(blockIndex 75), (blockIndex 237), mark75, mark237, template255, [
       (EN.Certificate.SharedKeys.v38403, maskMove491), (EN.Certificate.SharedKeys.v39951,
       maskMove1251)]⟩,
     ⟨(blockIndex 75), (blockIndex 238), mark75, mark238, template255, [
       (EN.Certificate.SharedKeys.v38439, maskMove491), (EN.Certificate.SharedKeys.v39996,
       maskMove1251)]⟩,
     ⟨(blockIndex 75), (blockIndex 239), mark75, mark239, template255, [
       (EN.Certificate.SharedKeys.v38441, maskMove491), (EN.Certificate.SharedKeys.v39999,
       maskMove1251)]⟩,
     ⟨(blockIndex 75), (blockIndex 240), mark75, mark240, template255, [
       (EN.Certificate.SharedKeys.v38443, maskMove492), (EN.Certificate.SharedKeys.v40001,
       maskMove1251)]⟩,
     ⟨(blockIndex 75), (blockIndex 241), mark75, mark241, template255, [
       (EN.Certificate.SharedKeys.v38432, maskMove491), (EN.Certificate.SharedKeys.v39968,
       maskMove1251)]⟩,
     ⟨(blockIndex 75), (blockIndex 242), mark75, mark242, template255, [
       (EN.Certificate.SharedKeys.v38436, maskMove491), (EN.Certificate.SharedKeys.v39975,
       maskMove1251)]⟩,
     ⟨(blockIndex 75), (blockIndex 243), mark75, mark243, template256, [
       (EN.Certificate.SharedKeys.v38963, maskMove494), (EN.Certificate.SharedKeys.v40055,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 244), mark75, mark244, template256, [
       (EN.Certificate.SharedKeys.v38974, maskMove494), (EN.Certificate.SharedKeys.v40063,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 245), mark75, mark245, template256, [
       (EN.Certificate.SharedKeys.v38993, maskMove494), (EN.Certificate.SharedKeys.v40076,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 246), mark75, mark246, template256, [
       (EN.Certificate.SharedKeys.v39019, maskMove494), (EN.Certificate.SharedKeys.v40081,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 247), mark75, mark247, template256, [
       (EN.Certificate.SharedKeys.v39023, maskMove494), (EN.Certificate.SharedKeys.v40086,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 248), mark75, mark248, template256, [
       (EN.Certificate.SharedKeys.v39001, maskMove494), (EN.Certificate.SharedKeys.v40013,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 249), mark75, mark249, template256, [
       (EN.Certificate.SharedKeys.v39027, maskMove494), (EN.Certificate.SharedKeys.v40088,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 250), mark75, mark250, template256, [
       (EN.Certificate.SharedKeys.v39008, maskMove494), (EN.Certificate.SharedKeys.v40036,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 251), mark75, mark251, template256, [
       (EN.Certificate.SharedKeys.v39014, maskMove494), (EN.Certificate.SharedKeys.v40046,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 252), mark75, mark252, template257, [
       (EN.Certificate.SharedKeys.v39054, maskMove496), (EN.Certificate.SharedKeys.v40160,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 253), mark75, mark253, template257, [
       (EN.Certificate.SharedKeys.v39065, maskMove496), (EN.Certificate.SharedKeys.v40168,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 254), mark75, mark254, template257, [
       (EN.Certificate.SharedKeys.v39084, maskMove496), (EN.Certificate.SharedKeys.v40181,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 255), mark75, mark255, template257, [
       (EN.Certificate.SharedKeys.v39042, maskMove496), (EN.Certificate.SharedKeys.v40105,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 256), mark75, mark256, template257, [
       (EN.Certificate.SharedKeys.v39110, maskMove496), (EN.Certificate.SharedKeys.v40186,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 257), mark75, mark257, template257, [
       (EN.Certificate.SharedKeys.v39114, maskMove496), (EN.Certificate.SharedKeys.v40191,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 258), mark75, mark258, template257, [
       (EN.Certificate.SharedKeys.v39092, maskMove496), (EN.Certificate.SharedKeys.v40118,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 259), mark75, mark259, template257, [
       (EN.Certificate.SharedKeys.v39118, maskMove496), (EN.Certificate.SharedKeys.v40193,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 260), mark75, mark260, template257, [
       (EN.Certificate.SharedKeys.v39099, maskMove496), (EN.Certificate.SharedKeys.v40141,
       maskMove1258)]⟩,
     ⟨(blockIndex 75), (blockIndex 261), mark75, mark261, template257, [
       (EN.Certificate.SharedKeys.v39105, maskMove496), (EN.Certificate.SharedKeys.v40151,
       maskMove1258)]⟩] (by checked_rfl)

end Representatives10560

namespace Representatives10592


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 262), mark75, mark262, template258, [
      (EN.Certificate.SharedKeys.v38976, maskMove514), (EN.Certificate.SharedKeys.v40065,
      maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 263), mark75, mark263, template258, [
       (EN.Certificate.SharedKeys.v38965, maskMove514), (EN.Certificate.SharedKeys.v40057,
       maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 264), mark75, mark264, template258, [
       (EN.Certificate.SharedKeys.v38995, maskMove514), (EN.Certificate.SharedKeys.v40078,
       maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 265), mark75, mark265, template258, [
       (EN.Certificate.SharedKeys.v39021, maskMove514), (EN.Certificate.SharedKeys.v40083,
       maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 266), mark75, mark266, template258, [
       (EN.Certificate.SharedKeys.v39030, maskMove514), (EN.Certificate.SharedKeys.v40093,
       maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 267), mark75, mark267, template258, [
       (EN.Certificate.SharedKeys.v39025, maskMove514), (EN.Certificate.SharedKeys.v40090,
       maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 268), mark75, mark268, template258, [
       (EN.Certificate.SharedKeys.v39003, maskMove514), (EN.Certificate.SharedKeys.v40015,
       maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 269), mark75, mark269, template258, [
       (EN.Certificate.SharedKeys.v39010, maskMove514), (EN.Certificate.SharedKeys.v40038,
       maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 270), mark75, mark270, template258, [
       (EN.Certificate.SharedKeys.v39016, maskMove514), (EN.Certificate.SharedKeys.v40048,
       maskMove1279)]⟩,
     ⟨(blockIndex 75), (blockIndex 271), mark75, mark271, template259, [
       (EN.Certificate.SharedKeys.v39067, maskMove516), (EN.Certificate.SharedKeys.v40170,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 272), mark75, mark272, template259, [
       (EN.Certificate.SharedKeys.v39056, maskMove516), (EN.Certificate.SharedKeys.v40162,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 273), mark75, mark273, template259, [
       (EN.Certificate.SharedKeys.v39086, maskMove516), (EN.Certificate.SharedKeys.v40183,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 274), mark75, mark274, template259, [
       (EN.Certificate.SharedKeys.v39044, maskMove516), (EN.Certificate.SharedKeys.v40107,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 275), mark75, mark275, template259, [
       (EN.Certificate.SharedKeys.v39112, maskMove516), (EN.Certificate.SharedKeys.v40188,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 276), mark75, mark276, template259, [
       (EN.Certificate.SharedKeys.v39121, maskMove516), (EN.Certificate.SharedKeys.v40198,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 277), mark75, mark277, template259, [
       (EN.Certificate.SharedKeys.v39116, maskMove516), (EN.Certificate.SharedKeys.v40195,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 278), mark75, mark278, template259, [
       (EN.Certificate.SharedKeys.v39094, maskMove516), (EN.Certificate.SharedKeys.v40120,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 279), mark75, mark279, template259, [
       (EN.Certificate.SharedKeys.v39101, maskMove516), (EN.Certificate.SharedKeys.v40143,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 280), mark75, mark280, template259, [
       (EN.Certificate.SharedKeys.v39107, maskMove516), (EN.Certificate.SharedKeys.v40153,
       maskMove1282)]⟩,
     ⟨(blockIndex 75), (blockIndex 281), mark75, mark281, template260, [
       (EN.Certificate.SharedKeys.v39834, maskMove519), (EN.Certificate.SharedKeys.v40243,
       maskMove1287)]⟩,
     ⟨(blockIndex 75), (blockIndex 282), mark75, mark282, template260, [
       (EN.Certificate.SharedKeys.v39836, maskMove520), (EN.Certificate.SharedKeys.v40245,
       maskMove1288)]⟩,
     ⟨(blockIndex 75), (blockIndex 283), mark75, mark283, template260, [
       (EN.Certificate.SharedKeys.v39848, maskMove519), (EN.Certificate.SharedKeys.v40254,
       maskMove1287)]⟩,
     ⟨(blockIndex 75), (blockIndex 284), mark75, mark284, template260, [
       (EN.Certificate.SharedKeys.v39850, maskMove521), (EN.Certificate.SharedKeys.v40257,
       maskMove1287)]⟩,
     ⟨(blockIndex 75), (blockIndex 285), mark75, mark285, template260, [
       (EN.Certificate.SharedKeys.v39852, maskMove519), (EN.Certificate.SharedKeys.v40260,
       maskMove1287)]⟩,
     ⟨(blockIndex 75), (blockIndex 286), mark75, mark286, template260, [
       (EN.Certificate.SharedKeys.v39833, maskMove521), (EN.Certificate.SharedKeys.v40210,
       maskMove1287)]⟩,
     ⟨(blockIndex 75), (blockIndex 287), mark75, mark287, template260, [
       (EN.Certificate.SharedKeys.v39854, maskMove520), (EN.Certificate.SharedKeys.v40262,
       maskMove1287)]⟩,
     ⟨(blockIndex 75), (blockIndex 288), mark75, mark288, template260, [
       (EN.Certificate.SharedKeys.v39835, maskMove522), (EN.Certificate.SharedKeys.v40212,
       maskMove1288)]⟩,
     ⟨(blockIndex 75), (blockIndex 289), mark75, mark289, template260, [
       (EN.Certificate.SharedKeys.v39842, maskMove521), (EN.Certificate.SharedKeys.v40229,
       maskMove1287)]⟩,
     ⟨(blockIndex 75), (blockIndex 290), mark75, mark290, template260, [
       (EN.Certificate.SharedKeys.v39847, maskMove521), (EN.Certificate.SharedKeys.v40236,
       maskMove1287)]⟩,
     ⟨(blockIndex 75), (blockIndex 291), mark75, mark291, template261, [
       (EN.Certificate.SharedKeys.v39871, maskMove525), (EN.Certificate.SharedKeys.v40319,
       maskMove1293)]⟩,
     ⟨(blockIndex 75), (blockIndex 292), mark75, mark292, template261, [
       (EN.Certificate.SharedKeys.v39873, maskMove526), (EN.Certificate.SharedKeys.v40321,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 293), mark75, mark293, template261, [
       (EN.Certificate.SharedKeys.v39885, maskMove525), (EN.Certificate.SharedKeys.v40330,
       maskMove1293)]⟩] (by checked_rfl)

end Representatives10592

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10624


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 294), mark75, mark294, template261, [
      (EN.Certificate.SharedKeys.v39860, maskMove527), (EN.Certificate.SharedKeys.v40274,
      maskMove1293)]⟩,
     ⟨(blockIndex 75), (blockIndex 295), mark75, mark295, template261, [
       (EN.Certificate.SharedKeys.v39887, maskMove527), (EN.Certificate.SharedKeys.v40333,
       maskMove1293)]⟩,
     ⟨(blockIndex 75), (blockIndex 296), mark75, mark296, template261, [
       (EN.Certificate.SharedKeys.v39889, maskMove525), (EN.Certificate.SharedKeys.v40336,
       maskMove1293)]⟩,
     ⟨(blockIndex 75), (blockIndex 297), mark75, mark297, template261, [
       (EN.Certificate.SharedKeys.v39870, maskMove527), (EN.Certificate.SharedKeys.v40286,
       maskMove1293)]⟩,
     ⟨(blockIndex 75), (blockIndex 298), mark75, mark298, template261, [
       (EN.Certificate.SharedKeys.v39891, maskMove526), (EN.Certificate.SharedKeys.v40338,
       maskMove1293)]⟩,
     ⟨(blockIndex 75), (blockIndex 299), mark75, mark299, template261, [
       (EN.Certificate.SharedKeys.v39872, maskMove528), (EN.Certificate.SharedKeys.v40288,
       maskMove1294)]⟩,
     ⟨(blockIndex 75), (blockIndex 300), mark75, mark300, template261, [
       (EN.Certificate.SharedKeys.v39879, maskMove527), (EN.Certificate.SharedKeys.v40305,
       maskMove1293)]⟩,
     ⟨(blockIndex 75), (blockIndex 301), mark75, mark301, template261, [
       (EN.Certificate.SharedKeys.v39884, maskMove527), (EN.Certificate.SharedKeys.v40312,
       maskMove1293)]⟩,
     ⟨(blockIndex 78), (blockIndex 78), mark78, mark78, template262, [
       (EN.Certificate.SharedKeys.v02033, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 79), mark78, mark79, template263, [
       (EN.Certificate.SharedKeys.v05826, maskMove16)]⟩,
     ⟨(blockIndex 78), (blockIndex 80), mark78, mark80, template262, [
       (EN.Certificate.SharedKeys.v02054, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 81), mark78, mark81, template263, [
       (EN.Certificate.SharedKeys.v05832, maskMove16)]⟩,
     ⟨(blockIndex 78), (blockIndex 82), mark78, mark82, template262, [
       (EN.Certificate.SharedKeys.v02070, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 83), mark78, mark83, template263, [
       (EN.Certificate.SharedKeys.v05839, maskMove16)]⟩,
     ⟨(blockIndex 78), (blockIndex 84), mark78, mark84, template262, [
       (EN.Certificate.SharedKeys.v02091, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 85), mark78, mark85, template263, [
       (EN.Certificate.SharedKeys.v05862, maskMove16)]⟩,
     ⟨(blockIndex 78), (blockIndex 86), mark78, mark86, template262, [
       (EN.Certificate.SharedKeys.v02112, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 87), mark78, mark87, template263, [
       (EN.Certificate.SharedKeys.v05845, maskMove16)]⟩,
     ⟨(blockIndex 78), (blockIndex 88), mark78, mark88, template262, [
       (EN.Certificate.SharedKeys.v02133, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 89), mark78, mark89, template263, [
       (EN.Certificate.SharedKeys.v05849, maskMove16)]⟩,
     ⟨(blockIndex 78), (blockIndex 90), mark78, mark90, template263, [
       (EN.Certificate.SharedKeys.v05855, maskMove16)]⟩,
     ⟨(blockIndex 78), (blockIndex 91), mark78, mark91, template264, [
       (EN.Certificate.SharedKeys.v06660, maskMove20)]⟩,
     ⟨(blockIndex 78), (blockIndex 92), mark78, mark92, template264, [
       (EN.Certificate.SharedKeys.v06666, maskMove20)]⟩,
     ⟨(blockIndex 78), (blockIndex 93), mark78, mark93, template264, [
       (EN.Certificate.SharedKeys.v06680, maskMove20)]⟩,
     ⟨(blockIndex 78), (blockIndex 94), mark78, mark94, template264, [
       (EN.Certificate.SharedKeys.v06673, maskMove20)]⟩,
     ⟨(blockIndex 78), (blockIndex 95), mark78, mark95, template264, [
       (EN.Certificate.SharedKeys.v06708, maskMove20)]⟩,
     ⟨(blockIndex 78), (blockIndex 96), mark78, mark96, template264, [
       (EN.Certificate.SharedKeys.v06687, maskMove20)]⟩,
     ⟨(blockIndex 78), (blockIndex 97), mark78, mark97, template264, [
       (EN.Certificate.SharedKeys.v06694, maskMove20)]⟩,
     ⟨(blockIndex 78), (blockIndex 98), mark78, mark98, template264, [
       (EN.Certificate.SharedKeys.v06701, maskMove20)]⟩,
     ⟨(blockIndex 78), (blockIndex 99), mark78, mark99, template265, [
       (EN.Certificate.SharedKeys.v08660, maskMove22)]⟩,
     ⟨(blockIndex 78), (blockIndex 100), mark78, mark100, template265, [
       (EN.Certificate.SharedKeys.v08667, maskMove22)]⟩,
     ⟨(blockIndex 78), (blockIndex 101), mark78, mark101, template265, [
       (EN.Certificate.SharedKeys.v08674, maskMove22)]⟩] (by checked_rfl)

end Representatives10624

namespace Representatives10656


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 102), mark78, mark102, template265, [
      (EN.Certificate.SharedKeys.v08688, maskMove22)]⟩,
     ⟨(blockIndex 78), (blockIndex 103), mark78, mark103, template265, [
       (EN.Certificate.SharedKeys.v08681, maskMove22)]⟩,
     ⟨(blockIndex 78), (blockIndex 104), mark78, mark104, template265, [
       (EN.Certificate.SharedKeys.v08695, maskMove22)]⟩,
     ⟨(blockIndex 78), (blockIndex 105), mark78, mark105, template265, [
       (EN.Certificate.SharedKeys.v08702, maskMove22)]⟩,
     ⟨(blockIndex 78), (blockIndex 106), mark78, mark106, template265, [
       (EN.Certificate.SharedKeys.v08709, maskMove22)]⟩,
     ⟨(blockIndex 78), (blockIndex 107), mark78, mark107, template266, [
       (EN.Certificate.SharedKeys.v09181, maskMove23)]⟩,
     ⟨(blockIndex 78), (blockIndex 108), mark78, mark108, template266, [
       (EN.Certificate.SharedKeys.v09188, maskMove23)]⟩,
     ⟨(blockIndex 78), (blockIndex 109), mark78, mark109, template266, [
       (EN.Certificate.SharedKeys.v09194, maskMove23)]⟩,
     ⟨(blockIndex 78), (blockIndex 110), mark78, mark110, template266, [
       (EN.Certificate.SharedKeys.v09188, maskMove24)]⟩,
     ⟨(blockIndex 78), (blockIndex 111), mark78, mark111, template266, [
       (EN.Certificate.SharedKeys.v09207, maskMove23)]⟩,
     ⟨(blockIndex 78), (blockIndex 112), mark78, mark112, template266, [
       (EN.Certificate.SharedKeys.v09200, maskMove23)]⟩,
     ⟨(blockIndex 78), (blockIndex 113), mark78, mark113, template266, [
       (EN.Certificate.SharedKeys.v09207, maskMove24)]⟩,
     ⟨(blockIndex 78), (blockIndex 114), mark78, mark114, template266, [
       (EN.Certificate.SharedKeys.v09214, maskMove23)]⟩,
     ⟨(blockIndex 78), (blockIndex 115), mark78, mark115, template266, [
       (EN.Certificate.SharedKeys.v09214, maskMove24)]⟩,
     ⟨(blockIndex 78), (blockIndex 116), mark78, mark116, template267, [
       (EN.Certificate.SharedKeys.v08716, maskMove25)]⟩,
     ⟨(blockIndex 78), (blockIndex 117), mark78, mark117, template267, [
       (EN.Certificate.SharedKeys.v08667, maskMove25)]⟩,
     ⟨(blockIndex 78), (blockIndex 118), mark78, mark118, template267, [
       (EN.Certificate.SharedKeys.v08723, maskMove25)]⟩,
     ⟨(blockIndex 78), (blockIndex 119), mark78, mark119, template267, [
       (EN.Certificate.SharedKeys.v08737, maskMove25)]⟩,
     ⟨(blockIndex 78), (blockIndex 120), mark78, mark120, template267, [
       (EN.Certificate.SharedKeys.v08751, maskMove25)]⟩,
     ⟨(blockIndex 78), (blockIndex 121), mark78, mark121, template267, [
       (EN.Certificate.SharedKeys.v08730, maskMove25)]⟩,
     ⟨(blockIndex 78), (blockIndex 122), mark78, mark122, template267, [
       (EN.Certificate.SharedKeys.v08744, maskMove25)]⟩,
     ⟨(blockIndex 78), (blockIndex 123), mark78, mark123, template267, [
       (EN.Certificate.SharedKeys.v08758, maskMove25)]⟩,
     ⟨(blockIndex 78), (blockIndex 124), mark78, mark124, template268, [
       (EN.Certificate.SharedKeys.v09221, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 125), mark78, mark125, template268, [
       (EN.Certificate.SharedKeys.v09188, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 126), mark78, mark126, template268, [
       (EN.Certificate.SharedKeys.v09234, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 127), mark78, mark127, template268, [
       (EN.Certificate.SharedKeys.v09227, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 128), mark78, mark128, template268, [
       (EN.Certificate.SharedKeys.v09248, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 129), mark78, mark129, template268, [
       (EN.Certificate.SharedKeys.v09262, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 130), mark78, mark130, template268, [
       (EN.Certificate.SharedKeys.v09241, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 131), mark78, mark131, template268, [
       (EN.Certificate.SharedKeys.v09255, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 132), mark78, mark132, template268, [
       (EN.Certificate.SharedKeys.v09269, maskMove26)]⟩,
     ⟨(blockIndex 78), (blockIndex 133), mark78, mark133, template269, [
       (EN.Certificate.SharedKeys.v12021, maskMove29)]⟩] (by checked_rfl)

end Representatives10656

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10688


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 134), mark78, mark134, template269, [
      (EN.Certificate.SharedKeys.v12027, maskMove29)]⟩,
     ⟨(blockIndex 78), (blockIndex 135), mark78, mark135, template269, [
       (EN.Certificate.SharedKeys.v12032, maskMove29)]⟩,
     ⟨(blockIndex 78), (blockIndex 136), mark78, mark136, template269, [
       (EN.Certificate.SharedKeys.v12038, maskMove29)]⟩,
     ⟨(blockIndex 78), (blockIndex 137), mark78, mark137, template269, [
       (EN.Certificate.SharedKeys.v12045, maskMove28)]⟩,
     ⟨(blockIndex 78), (blockIndex 138), mark78, mark138, template269, [
       (EN.Certificate.SharedKeys.v12044, maskMove29)]⟩,
     ⟨(blockIndex 78), (blockIndex 139), mark78, mark139, template269, [
       (EN.Certificate.SharedKeys.v12052, maskMove28)]⟩,
     ⟨(blockIndex 78), (blockIndex 140), mark78, mark140, template269, [
       (EN.Certificate.SharedKeys.v12051, maskMove29)]⟩,
     ⟨(blockIndex 78), (blockIndex 141), mark78, mark141, template269, [
       (EN.Certificate.SharedKeys.v12058, maskMove29)]⟩,
     ⟨(blockIndex 78), (blockIndex 142), mark78, mark142, template270, [
       (EN.Certificate.SharedKeys.v12139, maskMove32)]⟩,
     ⟨(blockIndex 78), (blockIndex 143), mark78, mark143, template270, [
       (EN.Certificate.SharedKeys.v12145, maskMove32)]⟩,
     ⟨(blockIndex 78), (blockIndex 144), mark78, mark144, template270, [
       (EN.Certificate.SharedKeys.v12151, maskMove32)]⟩,
     ⟨(blockIndex 78), (blockIndex 145), mark78, mark145, template270, [
       (EN.Certificate.SharedKeys.v12145, maskMove33)]⟩,
     ⟨(blockIndex 78), (blockIndex 146), mark78, mark146, template270, [
       (EN.Certificate.SharedKeys.v12157, maskMove32)]⟩,
     ⟨(blockIndex 78), (blockIndex 147), mark78, mark147, template270, [
       (EN.Certificate.SharedKeys.v12164, maskMove32)]⟩,
     ⟨(blockIndex 78), (blockIndex 148), mark78, mark148, template270, [
       (EN.Certificate.SharedKeys.v12157, maskMove33)]⟩,
     ⟨(blockIndex 78), (blockIndex 149), mark78, mark149, template270, [
       (EN.Certificate.SharedKeys.v12176, maskMove32)]⟩,
     ⟨(blockIndex 78), (blockIndex 150), mark78, mark150, template270, [
       (EN.Certificate.SharedKeys.v12170, maskMove32)]⟩,
     ⟨(blockIndex 78), (blockIndex 151), mark78, mark151, template270, [
       (EN.Certificate.SharedKeys.v12176, maskMove33)]⟩,
     ⟨(blockIndex 78), (blockIndex 152), mark78, mark152, template271, [
       (EN.Certificate.SharedKeys.v02032, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 153), mark78, mark153, template272, [
       (EN.Certificate.SharedKeys.v08618, maskMove38)]⟩,
     ⟨(blockIndex 78), (blockIndex 154), mark78, mark154, template271, [
       (EN.Certificate.SharedKeys.v02053, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 155), mark78, mark155, template272, [
       (EN.Certificate.SharedKeys.v08632, maskMove38)]⟩,
     ⟨(blockIndex 78), (blockIndex 156), mark78, mark156, template271, [
       (EN.Certificate.SharedKeys.v02069, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 157), mark78, mark157, template272, [
       (EN.Certificate.SharedKeys.v08558, maskMove38)]⟩,
     ⟨(blockIndex 78), (blockIndex 158), mark78, mark158, template271, [
       (EN.Certificate.SharedKeys.v02090, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 159), mark78, mark159, template272, [
       (EN.Certificate.SharedKeys.v08604, maskMove38)]⟩,
     ⟨(blockIndex 78), (blockIndex 160), mark78, mark160, template271, [
       (EN.Certificate.SharedKeys.v02111, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 161), mark78, mark161, template272, [
       (EN.Certificate.SharedKeys.v08625, maskMove38)]⟩,
     ⟨(blockIndex 78), (blockIndex 162), mark78, mark162, template271, [
       (EN.Certificate.SharedKeys.v02132, maskMove0)]⟩,
     ⟨(blockIndex 78), (blockIndex 163), mark78, mark163, template272, [
       (EN.Certificate.SharedKeys.v08638, maskMove38)]⟩,
     ⟨(blockIndex 78), (blockIndex 164), mark78, mark164, template272, [
       (EN.Certificate.SharedKeys.v08584, maskMove38)]⟩,
     ⟨(blockIndex 78), (blockIndex 165), mark78, mark165, template273, [
       (EN.Certificate.SharedKeys.v12374, maskMove40)]⟩] (by checked_rfl)

end Representatives10688

namespace Representatives10720


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 166), mark78, mark166, template273, [
      (EN.Certificate.SharedKeys.v12380, maskMove40)]⟩,
     ⟨(blockIndex 78), (blockIndex 167), mark78, mark167, template273, [
       (EN.Certificate.SharedKeys.v12343, maskMove40)]⟩,
     ⟨(blockIndex 78), (blockIndex 168), mark78, mark168, template273, [
       (EN.Certificate.SharedKeys.v12343, maskMove41)]⟩,
     ⟨(blockIndex 78), (blockIndex 169), mark78, mark169, template273, [
       (EN.Certificate.SharedKeys.v12391, maskMove40)]⟩,
     ⟨(blockIndex 78), (blockIndex 170), mark78, mark170, template273, [
       (EN.Certificate.SharedKeys.v12397, maskMove40)]⟩,
     ⟨(blockIndex 78), (blockIndex 171), mark78, mark171, template273, [
       (EN.Certificate.SharedKeys.v12403, maskMove40)]⟩,
     ⟨(blockIndex 78), (blockIndex 172), mark78, mark172, template273, [
       (EN.Certificate.SharedKeys.v12385, maskMove40)]⟩,
     ⟨(blockIndex 78), (blockIndex 173), mark78, mark173, template274, [
       (EN.Certificate.SharedKeys.v09856, maskMove44)]⟩,
     ⟨(blockIndex 78), (blockIndex 174), mark78, mark174, template274, [
       (EN.Certificate.SharedKeys.v09877, maskMove44)]⟩,
     ⟨(blockIndex 78), (blockIndex 175), mark78, mark175, template274, [
       (EN.Certificate.SharedKeys.v09891, maskMove44)]⟩,
     ⟨(blockIndex 78), (blockIndex 176), mark78, mark176, template274, [
       (EN.Certificate.SharedKeys.v09807, maskMove44)]⟩,
     ⟨(blockIndex 78), (blockIndex 177), mark78, mark177, template274, [
       (EN.Certificate.SharedKeys.v09870, maskMove44)]⟩,
     ⟨(blockIndex 78), (blockIndex 178), mark78, mark178, template274, [
       (EN.Certificate.SharedKeys.v09863, maskMove44)]⟩,
     ⟨(blockIndex 78), (blockIndex 179), mark78, mark179, template274, [
       (EN.Certificate.SharedKeys.v09884, maskMove44)]⟩,
     ⟨(blockIndex 78), (blockIndex 180), mark78, mark180, template274, [
       (EN.Certificate.SharedKeys.v09898, maskMove44)]⟩,
     ⟨(blockIndex 78), (blockIndex 181), mark78, mark181, template275, [
       (EN.Certificate.SharedKeys.v12647, maskMove46)]⟩,
     ⟨(blockIndex 78), (blockIndex 182), mark78, mark182, template275, [
       (EN.Certificate.SharedKeys.v12652, maskMove45)]⟩,
     ⟨(blockIndex 78), (blockIndex 183), mark78, mark183, template275, [
       (EN.Certificate.SharedKeys.v12659, maskMove45)]⟩,
     ⟨(blockIndex 78), (blockIndex 184), mark78, mark184, template275, [
       (EN.Certificate.SharedKeys.v12595, maskMove45)]⟩,
     ⟨(blockIndex 78), (blockIndex 185), mark78, mark185, template275, [
       (EN.Certificate.SharedKeys.v12594, maskMove46)]⟩,
     ⟨(blockIndex 78), (blockIndex 186), mark78, mark186, template275, [
       (EN.Certificate.SharedKeys.v12658, maskMove46)]⟩,
     ⟨(blockIndex 78), (blockIndex 187), mark78, mark187, template275, [
       (EN.Certificate.SharedKeys.v12651, maskMove46)]⟩,
     ⟨(blockIndex 78), (blockIndex 188), mark78, mark188, template275, [
       (EN.Certificate.SharedKeys.v12665, maskMove46)]⟩,
     ⟨(blockIndex 78), (blockIndex 189), mark78, mark189, template275, [
       (EN.Certificate.SharedKeys.v12666, maskMove45)]⟩,
     ⟨(blockIndex 78), (blockIndex 190), mark78, mark190, template276, [
       (EN.Certificate.SharedKeys.v09982, maskMove47)]⟩,
     ⟨(blockIndex 78), (blockIndex 191), mark78, mark191, template276, [
       (EN.Certificate.SharedKeys.v09877, maskMove47)]⟩,
     ⟨(blockIndex 78), (blockIndex 192), mark78, mark192, template276, [
       (EN.Certificate.SharedKeys.v09996, maskMove47)]⟩,
     ⟨(blockIndex 78), (blockIndex 193), mark78, mark193, template276, [
       (EN.Certificate.SharedKeys.v09828, maskMove47)]⟩,
     ⟨(blockIndex 78), (blockIndex 194), mark78, mark194, template276, [
       (EN.Certificate.SharedKeys.v09989, maskMove47)]⟩,
     ⟨(blockIndex 78), (blockIndex 195), mark78, mark195, template276, [
       (EN.Certificate.SharedKeys.v09954, maskMove47)]⟩,
     ⟨(blockIndex 78), (blockIndex 196), mark78, mark196, template276, [
       (EN.Certificate.SharedKeys.v09919, maskMove47)]⟩,
     ⟨(blockIndex 78), (blockIndex 197), mark78, mark197, template276, [
       (EN.Certificate.SharedKeys.v10003, maskMove47)]⟩] (by checked_rfl)

end Representatives10720

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10752


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 198), mark78, mark198, template277, [
      (EN.Certificate.SharedKeys.v12673, maskMove48)]⟩,
     ⟨(blockIndex 78), (blockIndex 199), mark78, mark199, template277, [
       (EN.Certificate.SharedKeys.v12652, maskMove48)]⟩,
     ⟨(blockIndex 78), (blockIndex 200), mark78, mark200, template277, [
       (EN.Certificate.SharedKeys.v12680, maskMove48)]⟩,
     ⟨(blockIndex 78), (blockIndex 201), mark78, mark201, template277, [
       (EN.Certificate.SharedKeys.v12602, maskMove48)]⟩,
     ⟨(blockIndex 78), (blockIndex 202), mark78, mark202, template277, [
       (EN.Certificate.SharedKeys.v12615, maskMove49)]⟩,
     ⟨(blockIndex 78), (blockIndex 203), mark78, mark203, template277, [
       (EN.Certificate.SharedKeys.v12705, maskMove48)]⟩,
     ⟨(blockIndex 78), (blockIndex 204), mark78, mark204, template277, [
       (EN.Certificate.SharedKeys.v12698, maskMove48)]⟩,
     ⟨(blockIndex 78), (blockIndex 205), mark78, mark205, template277, [
       (EN.Certificate.SharedKeys.v12686, maskMove49)]⟩,
     ⟨(blockIndex 78), (blockIndex 206), mark78, mark206, template277, [
       (EN.Certificate.SharedKeys.v12691, maskMove48)]⟩,
     ⟨(blockIndex 78), (blockIndex 207), mark78, mark207, template278, [
       (EN.Certificate.SharedKeys.v10996, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 208), mark78, mark208, template278, [
       (EN.Certificate.SharedKeys.v11016, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 209), mark78, mark209, template278, [
       (EN.Certificate.SharedKeys.v11034, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 210), mark78, mark210, template278, [
       (EN.Certificate.SharedKeys.v10977, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 211), mark78, mark211, template278, [
       (EN.Certificate.SharedKeys.v11009, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 212), mark78, mark212, template278, [
       (EN.Certificate.SharedKeys.v11003, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 213), mark78, mark213, template278, [
       (EN.Certificate.SharedKeys.v11027, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 214), mark78, mark214, template278, [
       (EN.Certificate.SharedKeys.v11022, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 215), mark78, mark215, template278, [
       (EN.Certificate.SharedKeys.v11041, maskMove50)]⟩,
     ⟨(blockIndex 78), (blockIndex 216), mark78, mark216, template279, [
       (EN.Certificate.SharedKeys.v13417, maskMove58)]⟩,
     ⟨(blockIndex 78), (blockIndex 217), mark78, mark217, template279, [
       (EN.Certificate.SharedKeys.v13422, maskMove54)]⟩,
     ⟨(blockIndex 78), (blockIndex 218), mark78, mark218, template279, [
       (EN.Certificate.SharedKeys.v13428, maskMove54)]⟩,
     ⟨(blockIndex 78), (blockIndex 219), mark78, mark219, template279, [
       (EN.Certificate.SharedKeys.v13396, maskMove54)]⟩,
     ⟨(blockIndex 78), (blockIndex 220), mark78, mark220, template279, [
       (EN.Certificate.SharedKeys.v13395, maskMove58)]⟩,
     ⟨(blockIndex 78), (blockIndex 221), mark78, mark221, template279, [
       (EN.Certificate.SharedKeys.v13427, maskMove58)]⟩,
     ⟨(blockIndex 78), (blockIndex 222), mark78, mark222, template279, [
       (EN.Certificate.SharedKeys.v13421, maskMove58)]⟩,
     ⟨(blockIndex 78), (blockIndex 223), mark78, mark223, template279, [
       (EN.Certificate.SharedKeys.v13437, maskMove58)]⟩,
     ⟨(blockIndex 78), (blockIndex 224), mark78, mark224, template279, [
       (EN.Certificate.SharedKeys.v13434, maskMove58)]⟩,
     ⟨(blockIndex 78), (blockIndex 225), mark78, mark225, template279, [
       (EN.Certificate.SharedKeys.v13438, maskMove54)]⟩,
     ⟨(blockIndex 78), (blockIndex 226), mark78, mark226, template280, [
       (EN.Certificate.SharedKeys.v12750, maskMove62)]⟩,
     ⟨(blockIndex 78), (blockIndex 227), mark78, mark227, template280, [
       (EN.Certificate.SharedKeys.v12756, maskMove62)]⟩,
     ⟨(blockIndex 78), (blockIndex 228), mark78, mark228, template280, [
       (EN.Certificate.SharedKeys.v12763, maskMove62)]⟩,
     ⟨(blockIndex 78), (blockIndex 229), mark78, mark229, template280, [
       (EN.Certificate.SharedKeys.v12793, maskMove62)]⟩] (by checked_rfl)

end Representatives10752

namespace Representatives10784


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 230), mark78, mark230, template280, [
      (EN.Certificate.SharedKeys.v12784, maskMove62)]⟩,
     ⟨(blockIndex 78), (blockIndex 231), mark78, mark231, template280, [
       (EN.Certificate.SharedKeys.v12788, maskMove62)]⟩,
     ⟨(blockIndex 78), (blockIndex 232), mark78, mark232, template280, [
       (EN.Certificate.SharedKeys.v12770, maskMove62)]⟩,
     ⟨(blockIndex 78), (blockIndex 233), mark78, mark233, template280, [
       (EN.Certificate.SharedKeys.v12777, maskMove62)]⟩,
     ⟨(blockIndex 78), (blockIndex 234), mark78, mark234, template281, [
       (EN.Certificate.SharedKeys.v12878, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 235), mark78, mark235, template281, [
       (EN.Certificate.SharedKeys.v12884, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 236), mark78, mark236, template281, [
       (EN.Certificate.SharedKeys.v12891, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 237), mark78, mark237, template281, [
       (EN.Certificate.SharedKeys.v12840, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 238), mark78, mark238, template281, [
       (EN.Certificate.SharedKeys.v12926, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 239), mark78, mark239, template281, [
       (EN.Certificate.SharedKeys.v12912, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 240), mark78, mark240, template281, [
       (EN.Certificate.SharedKeys.v12919, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 241), mark78, mark241, template281, [
       (EN.Certificate.SharedKeys.v12898, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 242), mark78, mark242, template281, [
       (EN.Certificate.SharedKeys.v12905, maskMove66)]⟩,
     ⟨(blockIndex 78), (blockIndex 243), mark78, mark243, template282, [
       (EN.Certificate.SharedKeys.v13461, maskMove68)]⟩,
     ⟨(blockIndex 78), (blockIndex 244), mark78, mark244, template282, [
       (EN.Certificate.SharedKeys.v13468, maskMove68)]⟩,
     ⟨(blockIndex 78), (blockIndex 245), mark78, mark245, template282, [
       (EN.Certificate.SharedKeys.v13475, maskMove68)]⟩,
     ⟨(blockIndex 78), (blockIndex 246), mark78, mark246, template282, [
       (EN.Certificate.SharedKeys.v13508, maskMove68)]⟩,
     ⟨(blockIndex 78), (blockIndex 247), mark78, mark247, template282, [
       (EN.Certificate.SharedKeys.v13501, maskMove68)]⟩,
     ⟨(blockIndex 78), (blockIndex 248), mark78, mark248, template282, [
       (EN.Certificate.SharedKeys.v13481, maskMove69)]⟩,
     ⟨(blockIndex 78), (blockIndex 249), mark78, mark249, template282, [
       (EN.Certificate.SharedKeys.v13515, maskMove68)]⟩,
     ⟨(blockIndex 78), (blockIndex 250), mark78, mark250, template282, [
       (EN.Certificate.SharedKeys.v13487, maskMove68)]⟩,
     ⟨(blockIndex 78), (blockIndex 251), mark78, mark251, template282, [
       (EN.Certificate.SharedKeys.v13494, maskMove68)]⟩,
     ⟨(blockIndex 78), (blockIndex 252), mark78, mark252, template283, [
       (EN.Certificate.SharedKeys.v13664, maskMove70)]⟩,
     ⟨(blockIndex 78), (blockIndex 253), mark78, mark253, template283, [
       (EN.Certificate.SharedKeys.v13671, maskMove70)]⟩,
     ⟨(blockIndex 78), (blockIndex 254), mark78, mark254, template283, [
       (EN.Certificate.SharedKeys.v13678, maskMove70)]⟩,
     ⟨(blockIndex 78), (blockIndex 255), mark78, mark255, template283, [
       (EN.Certificate.SharedKeys.v13631, maskMove70)]⟩,
     ⟨(blockIndex 78), (blockIndex 256), mark78, mark256, template283, [
       (EN.Certificate.SharedKeys.v13711, maskMove70)]⟩,
     ⟨(blockIndex 78), (blockIndex 257), mark78, mark257, template283, [
       (EN.Certificate.SharedKeys.v13704, maskMove70)]⟩,
     ⟨(blockIndex 78), (blockIndex 258), mark78, mark258, template283, [
       (EN.Certificate.SharedKeys.v13684, maskMove71)]⟩,
     ⟨(blockIndex 78), (blockIndex 259), mark78, mark259, template283, [
       (EN.Certificate.SharedKeys.v13718, maskMove70)]⟩,
     ⟨(blockIndex 78), (blockIndex 260), mark78, mark260, template283, [
       (EN.Certificate.SharedKeys.v13690, maskMove70)]⟩,
     ⟨(blockIndex 78), (blockIndex 261), mark78, mark261, template283, [
       (EN.Certificate.SharedKeys.v13697, maskMove70)]⟩] (by checked_rfl)

end Representatives10784

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10816


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 262), mark78, mark262, template284, [
      (EN.Certificate.SharedKeys.v13522, maskMove72)]⟩,
     ⟨(blockIndex 78), (blockIndex 263), mark78, mark263, template284, [
       (EN.Certificate.SharedKeys.v13468, maskMove72)]⟩,
     ⟨(blockIndex 78), (blockIndex 264), mark78, mark264, template284, [
       (EN.Certificate.SharedKeys.v13529, maskMove72)]⟩,
     ⟨(blockIndex 78), (blockIndex 265), mark78, mark265, template284, [
       (EN.Certificate.SharedKeys.v13555, maskMove72)]⟩,
     ⟨(blockIndex 78), (blockIndex 266), mark78, mark266, template284, [
       (EN.Certificate.SharedKeys.v13562, maskMove72)]⟩,
     ⟨(blockIndex 78), (blockIndex 267), mark78, mark267, template284, [
       (EN.Certificate.SharedKeys.v13548, maskMove72)]⟩,
     ⟨(blockIndex 78), (blockIndex 268), mark78, mark268, template284, [
       (EN.Certificate.SharedKeys.v13486, maskMove73)]⟩,
     ⟨(blockIndex 78), (blockIndex 269), mark78, mark269, template284, [
       (EN.Certificate.SharedKeys.v13535, maskMove73)]⟩,
     ⟨(blockIndex 78), (blockIndex 270), mark78, mark270, template284, [
       (EN.Certificate.SharedKeys.v13541, maskMove72)]⟩,
     ⟨(blockIndex 78), (blockIndex 271), mark78, mark271, template285, [
       (EN.Certificate.SharedKeys.v13725, maskMove74)]⟩,
     ⟨(blockIndex 78), (blockIndex 272), mark78, mark272, template285, [
       (EN.Certificate.SharedKeys.v13671, maskMove74)]⟩,
     ⟨(blockIndex 78), (blockIndex 273), mark78, mark273, template285, [
       (EN.Certificate.SharedKeys.v13732, maskMove74)]⟩,
     ⟨(blockIndex 78), (blockIndex 274), mark78, mark274, template285, [
       (EN.Certificate.SharedKeys.v13638, maskMove74)]⟩,
     ⟨(blockIndex 78), (blockIndex 275), mark78, mark275, template285, [
       (EN.Certificate.SharedKeys.v13758, maskMove74)]⟩,
     ⟨(blockIndex 78), (blockIndex 276), mark78, mark276, template285, [
       (EN.Certificate.SharedKeys.v13765, maskMove74)]⟩,
     ⟨(blockIndex 78), (blockIndex 277), mark78, mark277, template285, [
       (EN.Certificate.SharedKeys.v13751, maskMove74)]⟩,
     ⟨(blockIndex 78), (blockIndex 278), mark78, mark278, template285, [
       (EN.Certificate.SharedKeys.v13689, maskMove75)]⟩,
     ⟨(blockIndex 78), (blockIndex 279), mark78, mark279, template285, [
       (EN.Certificate.SharedKeys.v13738, maskMove75)]⟩,
     ⟨(blockIndex 78), (blockIndex 280), mark78, mark280, template285, [
       (EN.Certificate.SharedKeys.v13744, maskMove74)]⟩,
     ⟨(blockIndex 78), (blockIndex 281), mark78, mark281, template286, [
       (EN.Certificate.SharedKeys.v13967, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 282), mark78, mark282, template286, [
       (EN.Certificate.SharedKeys.v13974, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 283), mark78, mark283, template286, [
       (EN.Certificate.SharedKeys.v13980, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 284), mark78, mark284, template286, [
       (EN.Certificate.SharedKeys.v13987, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 285), mark78, mark285, template286, [
       (EN.Certificate.SharedKeys.v13994, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 286), mark78, mark286, template286, [
       (EN.Certificate.SharedKeys.v13855, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 287), mark78, mark287, template286, [
       (EN.Certificate.SharedKeys.v14001, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 288), mark78, mark288, template286, [
       (EN.Certificate.SharedKeys.v13862, maskMove77)]⟩,
     ⟨(blockIndex 78), (blockIndex 289), mark78, mark289, template286, [
       (EN.Certificate.SharedKeys.v13909, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 290), mark78, mark290, template286, [
       (EN.Certificate.SharedKeys.v13941, maskMove76)]⟩,
     ⟨(blockIndex 78), (blockIndex 291), mark78, mark291, template287, [
       (EN.Certificate.SharedKeys.v14243, maskMove78)]⟩,
     ⟨(blockIndex 78), (blockIndex 292), mark78, mark292, template287, [
       (EN.Certificate.SharedKeys.v14250, maskMove78)]⟩,
     ⟨(blockIndex 78), (blockIndex 293), mark78, mark293, template287, [
       (EN.Certificate.SharedKeys.v14256, maskMove78)]⟩] (by checked_rfl)

end Representatives10816

namespace Representatives10848


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 294), mark78, mark294, template287, [
      (EN.Certificate.SharedKeys.v14078, maskMove78)]⟩,
     ⟨(blockIndex 78), (blockIndex 295), mark78, mark295, template287, [
       (EN.Certificate.SharedKeys.v14263, maskMove78)]⟩,
     ⟨(blockIndex 78), (blockIndex 296), mark78, mark296, template287, [
       (EN.Certificate.SharedKeys.v14270, maskMove78)]⟩,
     ⟨(blockIndex 78), (blockIndex 297), mark78, mark297, template287, [
       (EN.Certificate.SharedKeys.v14131, maskMove78)]⟩,
     ⟨(blockIndex 78), (blockIndex 298), mark78, mark298, template287, [
       (EN.Certificate.SharedKeys.v14277, maskMove78)]⟩,
     ⟨(blockIndex 78), (blockIndex 299), mark78, mark299, template287, [
       (EN.Certificate.SharedKeys.v14138, maskMove79)]⟩,
     ⟨(blockIndex 78), (blockIndex 300), mark78, mark300, template287, [
       (EN.Certificate.SharedKeys.v14185, maskMove78)]⟩,
     ⟨(blockIndex 78), (blockIndex 301), mark78, mark301, template287, [
       (EN.Certificate.SharedKeys.v14217, maskMove78)]⟩,
     ⟨(blockIndex 79), (blockIndex 79), mark79, mark79, template288, [
       (EN.Certificate.SharedKeys.v16478, maskMove210), (EN.Certificate.SharedKeys.v24268,
       maskMove950)]⟩,
     ⟨(blockIndex 79), (blockIndex 81), mark79, mark81, template288, [
       (EN.Certificate.SharedKeys.v16479, maskMove210), (EN.Certificate.SharedKeys.v24269,
       maskMove950)]⟩,
     ⟨(blockIndex 79), (blockIndex 82), mark79, mark82, template289, [
       (EN.Certificate.SharedKeys.v05839, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 83), mark79, mark83, template288, [
       (EN.Certificate.SharedKeys.v16480, maskMove210), (EN.Certificate.SharedKeys.v24270,
       maskMove950)]⟩,
     ⟨(blockIndex 79), (blockIndex 84), mark79, mark84, template289, [
       (EN.Certificate.SharedKeys.v05862, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 85), mark79, mark85, template288, [
       (EN.Certificate.SharedKeys.v16481, maskMove210), (EN.Certificate.SharedKeys.v24275,
       maskMove950)]⟩,
     ⟨(blockIndex 79), (blockIndex 86), mark79, mark86, template289, [
       (EN.Certificate.SharedKeys.v05845, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 87), mark79, mark87, template288, [
       (EN.Certificate.SharedKeys.v16469, maskMove210), (EN.Certificate.SharedKeys.v24272,
       maskMove950)]⟩,
     ⟨(blockIndex 79), (blockIndex 88), mark79, mark88, template289, [
       (EN.Certificate.SharedKeys.v05849, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 89), mark79, mark89, template288, [
       (EN.Certificate.SharedKeys.v16470, maskMove212), (EN.Certificate.SharedKeys.v24273,
       maskMove950)]⟩,
     ⟨(blockIndex 79), (blockIndex 90), mark79, mark90, template288, [
       (EN.Certificate.SharedKeys.v16475, maskMove211), (EN.Certificate.SharedKeys.v24271,
       maskMove951)]⟩,
     ⟨(blockIndex 79), (blockIndex 91), mark79, mark91, template290, [
       (EN.Certificate.SharedKeys.v17236, maskMove213), (EN.Certificate.SharedKeys.v24333,
       maskMove952)]⟩,
     ⟨(blockIndex 79), (blockIndex 92), mark79, mark92, template290, [
       (EN.Certificate.SharedKeys.v17237, maskMove213), (EN.Certificate.SharedKeys.v24334,
       maskMove952)]⟩,
     ⟨(blockIndex 79), (blockIndex 93), mark79, mark93, template290, [
       (EN.Certificate.SharedKeys.v17239, maskMove213), (EN.Certificate.SharedKeys.v24335,
       maskMove952)]⟩,
     ⟨(blockIndex 79), (blockIndex 94), mark79, mark94, template290, [
       (EN.Certificate.SharedKeys.v17238, maskMove213), (EN.Certificate.SharedKeys.v24326,
       maskMove952)]⟩,
     ⟨(blockIndex 79), (blockIndex 95), mark79, mark95, template290, [
       (EN.Certificate.SharedKeys.v17244, maskMove213), (EN.Certificate.SharedKeys.v24341,
       maskMove952)]⟩,
     ⟨(blockIndex 79), (blockIndex 96), mark79, mark96, template290, [
       (EN.Certificate.SharedKeys.v17240, maskMove213), (EN.Certificate.SharedKeys.v24337,
       maskMove952)]⟩,
     ⟨(blockIndex 79), (blockIndex 97), mark79, mark97, template290, [
       (EN.Certificate.SharedKeys.v17241, maskMove213), (EN.Certificate.SharedKeys.v24338,
       maskMove952)]⟩,
     ⟨(blockIndex 79), (blockIndex 98), mark79, mark98, template290, [
       (EN.Certificate.SharedKeys.v17242, maskMove213), (EN.Certificate.SharedKeys.v24336,
       maskMove952)]⟩,
     ⟨(blockIndex 79), (blockIndex 99), mark79, mark99, template291, [
       (EN.Certificate.SharedKeys.v18542, maskMove218), (EN.Certificate.SharedKeys.v26718,
       maskMove958)]⟩,
     ⟨(blockIndex 79), (blockIndex 100), mark79, mark100, template291, [
       (EN.Certificate.SharedKeys.v18543, maskMove218), (EN.Certificate.SharedKeys.v26719,
       maskMove958)]⟩,
     ⟨(blockIndex 79), (blockIndex 101), mark79, mark101, template291, [
       (EN.Certificate.SharedKeys.v18544, maskMove218), (EN.Certificate.SharedKeys.v26720,
       maskMove958)]⟩,
     ⟨(blockIndex 79), (blockIndex 102), mark79, mark102, template291, [
       (EN.Certificate.SharedKeys.v18545, maskMove218), (EN.Certificate.SharedKeys.v26727,
       maskMove958)]⟩,
     ⟨(blockIndex 79), (blockIndex 103), mark79, mark103, template291, [
       (EN.Certificate.SharedKeys.v18516, maskMove218), (EN.Certificate.SharedKeys.v26722,
       maskMove958)]⟩] (by checked_rfl)

end Representatives10848

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1088


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 133), mark6, mark133, template54, [
      (EN.Certificate.SharedKeys.v12024, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 134), mark6, mark134, template54, [
       (EN.Certificate.SharedKeys.v12029, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 135), mark6, mark135, template54, [
       (EN.Certificate.SharedKeys.v12035, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 136), mark6, mark136, template54, [
       (EN.Certificate.SharedKeys.v12041, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 137), mark6, mark137, template54, [
       (EN.Certificate.SharedKeys.v12048, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 138), mark6, mark138, template54, [
       (EN.Certificate.SharedKeys.v12048, maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 139), mark6, mark139, template54, [
       (EN.Certificate.SharedKeys.v12055, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 140), mark6, mark140, template54, [
       (EN.Certificate.SharedKeys.v12055, maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 141), mark6, mark141, template54, [
       (EN.Certificate.SharedKeys.v12061, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 142), mark6, mark142, template55, [
       (EN.Certificate.SharedKeys.v12142, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 143), mark6, mark143, template55, [
       (EN.Certificate.SharedKeys.v12148, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 144), mark6, mark144, template55, [
       (EN.Certificate.SharedKeys.v12154, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 145), mark6, mark145, template55, [
       (EN.Certificate.SharedKeys.v12148, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 146), mark6, mark146, template55, [
       (EN.Certificate.SharedKeys.v12161, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 147), mark6, mark147, template55, [
       (EN.Certificate.SharedKeys.v12167, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 148), mark6, mark148, template55, [
       (EN.Certificate.SharedKeys.v12161, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 149), mark6, mark149, template55, [
       (EN.Certificate.SharedKeys.v12180, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 150), mark6, mark150, template55, [
       (EN.Certificate.SharedKeys.v12173, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 151), mark6, mark151, template55, [
       (EN.Certificate.SharedKeys.v12180, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 152), mark6, mark152, template56, [
       (EN.Certificate.SharedKeys.v02044, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 153), mark6, mark153, template57, [
       (EN.Certificate.SharedKeys.v08619, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 154), mark6, mark154, template56, [
       (EN.Certificate.SharedKeys.v02061, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 155), mark6, mark155, template57, [
       (EN.Certificate.SharedKeys.v08633, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 156), mark6, mark156, template56, [
       (EN.Certificate.SharedKeys.v02081, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 157), mark6, mark157, template57, [
       (EN.Certificate.SharedKeys.v08559, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 158), mark6, mark158, template56, [
       (EN.Certificate.SharedKeys.v02102, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 159), mark6, mark159, template57, [
       (EN.Certificate.SharedKeys.v08605, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 160), mark6, mark160, template56, [
       (EN.Certificate.SharedKeys.v02123, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 161), mark6, mark161, template57, [
       (EN.Certificate.SharedKeys.v08626, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 162), mark6, mark162, template56, [
       (EN.Certificate.SharedKeys.v02144, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 163), mark6, mark163, template57, [
       (EN.Certificate.SharedKeys.v08639, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 164), mark6, mark164, template57, [
       (EN.Certificate.SharedKeys.v08585, maskMove38)]⟩] (by checked_rfl)

end Representatives1088

namespace Representatives1120


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 165), mark6, mark165, template58, [
      (EN.Certificate.SharedKeys.v12377, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 166), mark6, mark166, template58, [
       (EN.Certificate.SharedKeys.v12382, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 167), mark6, mark167, template58, [
       (EN.Certificate.SharedKeys.v12347, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 168), mark6, mark168, template58, [
       (EN.Certificate.SharedKeys.v12347, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 169), mark6, mark169, template58, [
       (EN.Certificate.SharedKeys.v12394, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 170), mark6, mark170, template58, [
       (EN.Certificate.SharedKeys.v12400, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 171), mark6, mark171, template58, [
       (EN.Certificate.SharedKeys.v12406, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 172), mark6, mark172, template58, [
       (EN.Certificate.SharedKeys.v12388, maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 173), mark6, mark173, template59, [
       (EN.Certificate.SharedKeys.v09858, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 174), mark6, mark174, template59, [
       (EN.Certificate.SharedKeys.v09879, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 175), mark6, mark175, template59, [
       (EN.Certificate.SharedKeys.v09893, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 176), mark6, mark176, template59, [
       (EN.Certificate.SharedKeys.v09809, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 177), mark6, mark177, template59, [
       (EN.Certificate.SharedKeys.v09872, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 178), mark6, mark178, template59, [
       (EN.Certificate.SharedKeys.v09865, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 179), mark6, mark179, template59, [
       (EN.Certificate.SharedKeys.v09886, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 180), mark6, mark180, template59, [
       (EN.Certificate.SharedKeys.v09900, maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 181), mark6, mark181, template60, [
       (EN.Certificate.SharedKeys.v12649, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 182), mark6, mark182, template60, [
       (EN.Certificate.SharedKeys.v12656, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 183), mark6, mark183, template60, [
       (EN.Certificate.SharedKeys.v12663, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 184), mark6, mark184, template60, [
       (EN.Certificate.SharedKeys.v12599, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 185), mark6, mark185, template60, [
       (EN.Certificate.SharedKeys.v12597, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 186), mark6, mark186, template60, [
       (EN.Certificate.SharedKeys.v12661, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 187), mark6, mark187, template60, [
       (EN.Certificate.SharedKeys.v12654, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 188), mark6, mark188, template60, [
       (EN.Certificate.SharedKeys.v12668, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 189), mark6, mark189, template60, [
       (EN.Certificate.SharedKeys.v12670, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 190), mark6, mark190, template61, [
       (EN.Certificate.SharedKeys.v09984, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 191), mark6, mark191, template61, [
       (EN.Certificate.SharedKeys.v09879, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 192), mark6, mark192, template61, [
       (EN.Certificate.SharedKeys.v09998, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 193), mark6, mark193, template61, [
       (EN.Certificate.SharedKeys.v09830, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 194), mark6, mark194, template61, [
       (EN.Certificate.SharedKeys.v09991, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 195), mark6, mark195, template61, [
       (EN.Certificate.SharedKeys.v09956, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 196), mark6, mark196, template61, [
       (EN.Certificate.SharedKeys.v09921, maskMove47)]⟩] (by checked_rfl)

end Representatives1120

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10880


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 104), mark79, mark104, template291, [
      (EN.Certificate.SharedKeys.v18546, maskMove218), (EN.Certificate.SharedKeys.v26725,
      maskMove958)]⟩,
     ⟨(blockIndex 79), (blockIndex 105), mark79, mark105, template291, [
       (EN.Certificate.SharedKeys.v18524, maskMove218), (EN.Certificate.SharedKeys.v26723,
       maskMove958)]⟩,
     ⟨(blockIndex 79), (blockIndex 106), mark79, mark106, template291, [
       (EN.Certificate.SharedKeys.v18531, maskMove218), (EN.Certificate.SharedKeys.v26721,
       maskMove958)]⟩,
     ⟨(blockIndex 79), (blockIndex 107), mark79, mark107, template292, [
       (EN.Certificate.SharedKeys.v19335, maskMove220), (EN.Certificate.SharedKeys.v26850,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 108), mark79, mark108, template292, [
       (EN.Certificate.SharedKeys.v19336, maskMove220), (EN.Certificate.SharedKeys.v26851,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 109), mark79, mark109, template292, [
       (EN.Certificate.SharedKeys.v19337, maskMove220), (EN.Certificate.SharedKeys.v26852,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 110), mark79, mark110, template292, [
       (EN.Certificate.SharedKeys.v19336, maskMove221), (EN.Certificate.SharedKeys.v26840,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 111), mark79, mark111, template292, [
       (EN.Certificate.SharedKeys.v19341, maskMove220), (EN.Certificate.SharedKeys.v26859,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 112), mark79, mark112, template292, [
       (EN.Certificate.SharedKeys.v19338, maskMove220), (EN.Certificate.SharedKeys.v26854,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 113), mark79, mark113, template292, [
       (EN.Certificate.SharedKeys.v19341, maskMove221), (EN.Certificate.SharedKeys.v26857,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 114), mark79, mark114, template292, [
       (EN.Certificate.SharedKeys.v19339, maskMove220), (EN.Certificate.SharedKeys.v26855,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 115), mark79, mark115, template292, [
       (EN.Certificate.SharedKeys.v19339, maskMove221), (EN.Certificate.SharedKeys.v26853,
       maskMove960)]⟩,
     ⟨(blockIndex 79), (blockIndex 116), mark79, mark116, template293, [
       (EN.Certificate.SharedKeys.v18547, maskMove236), (EN.Certificate.SharedKeys.v26728,
       maskMove968)]⟩,
     ⟨(blockIndex 79), (blockIndex 117), mark79, mark117, template293, [
       (EN.Certificate.SharedKeys.v18543, maskMove236), (EN.Certificate.SharedKeys.v26719,
       maskMove968)]⟩,
     ⟨(blockIndex 79), (blockIndex 118), mark79, mark118, template293, [
       (EN.Certificate.SharedKeys.v18548, maskMove236), (EN.Certificate.SharedKeys.v26729,
       maskMove968)]⟩,
     ⟨(blockIndex 79), (blockIndex 119), mark79, mark119, template293, [
       (EN.Certificate.SharedKeys.v18549, maskMove236), (EN.Certificate.SharedKeys.v26736,
       maskMove968)]⟩,
     ⟨(blockIndex 79), (blockIndex 120), mark79, mark120, template293, [
       (EN.Certificate.SharedKeys.v18525, maskMove236), (EN.Certificate.SharedKeys.v26732,
       maskMove968)]⟩,
     ⟨(blockIndex 79), (blockIndex 121), mark79, mark121, template293, [
       (EN.Certificate.SharedKeys.v18517, maskMove236), (EN.Certificate.SharedKeys.v26731,
       maskMove968)]⟩,
     ⟨(blockIndex 79), (blockIndex 122), mark79, mark122, template293, [
       (EN.Certificate.SharedKeys.v18550, maskMove236), (EN.Certificate.SharedKeys.v26734,
       maskMove968)]⟩,
     ⟨(blockIndex 79), (blockIndex 123), mark79, mark123, template293, [
       (EN.Certificate.SharedKeys.v18532, maskMove236), (EN.Certificate.SharedKeys.v26730,
       maskMove968)]⟩,
     ⟨(blockIndex 79), (blockIndex 124), mark79, mark124, template294, [
       (EN.Certificate.SharedKeys.v19342, maskMove238), (EN.Certificate.SharedKeys.v26860,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 125), mark79, mark125, template294, [
       (EN.Certificate.SharedKeys.v19336, maskMove238), (EN.Certificate.SharedKeys.v26851,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 126), mark79, mark126, template294, [
       (EN.Certificate.SharedKeys.v19344, maskMove238), (EN.Certificate.SharedKeys.v26861,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 127), mark79, mark127, template294, [
       (EN.Certificate.SharedKeys.v19343, maskMove238), (EN.Certificate.SharedKeys.v26841,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 128), mark79, mark128, template294, [
       (EN.Certificate.SharedKeys.v19348, maskMove238), (EN.Certificate.SharedKeys.v26868,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 129), mark79, mark129, template294, [
       (EN.Certificate.SharedKeys.v19345, maskMove238), (EN.Certificate.SharedKeys.v26864,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 130), mark79, mark130, template294, [
       (EN.Certificate.SharedKeys.v19339, maskMove240), (EN.Certificate.SharedKeys.v26863,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 131), mark79, mark131, template294, [
       (EN.Certificate.SharedKeys.v19349, maskMove238), (EN.Certificate.SharedKeys.v26866,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 132), mark79, mark132, template294, [
       (EN.Certificate.SharedKeys.v19346, maskMove238), (EN.Certificate.SharedKeys.v26862,
       maskMove970)]⟩,
     ⟨(blockIndex 79), (blockIndex 133), mark79, mark133, template295, [
       (EN.Certificate.SharedKeys.v22599, maskMove248), (EN.Certificate.SharedKeys.v30748,
       maskMove985)]⟩,
     ⟨(blockIndex 79), (blockIndex 134), mark79, mark134, template295, [
       (EN.Certificate.SharedKeys.v22600, maskMove248), (EN.Certificate.SharedKeys.v30749,
       maskMove985)]⟩,
     ⟨(blockIndex 79), (blockIndex 135), mark79, mark135, template295, [
       (EN.Certificate.SharedKeys.v22601, maskMove248), (EN.Certificate.SharedKeys.v30750,
       maskMove985)]⟩] (by checked_rfl)

end Representatives10880

namespace Representatives10912


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 136), mark79, mark136, template295, [
      (EN.Certificate.SharedKeys.v22602, maskMove248), (EN.Certificate.SharedKeys.v30755,
      maskMove985)]⟩,
     ⟨(blockIndex 79), (blockIndex 137), mark79, mark137, template295, [
       (EN.Certificate.SharedKeys.v22582, maskMove248), (EN.Certificate.SharedKeys.v30752,
       maskMove985)]⟩,
     ⟨(blockIndex 79), (blockIndex 138), mark79, mark138, template295, [
       (EN.Certificate.SharedKeys.v22603, maskMove248), (EN.Certificate.SharedKeys.v30752,
       maskMove986)]⟩,
     ⟨(blockIndex 79), (blockIndex 139), mark79, mark139, template295, [
       (EN.Certificate.SharedKeys.v22583, maskMove249), (EN.Certificate.SharedKeys.v30753,
       maskMove985)]⟩,
     ⟨(blockIndex 79), (blockIndex 140), mark79, mark140, template295, [
       (EN.Certificate.SharedKeys.v22604, maskMove248), (EN.Certificate.SharedKeys.v30753,
       maskMove986)]⟩,
     ⟨(blockIndex 79), (blockIndex 141), mark79, mark141, template295, [
       (EN.Certificate.SharedKeys.v22590, maskMove248), (EN.Certificate.SharedKeys.v30751,
       maskMove985)]⟩,
     ⟨(blockIndex 79), (blockIndex 142), mark79, mark142, template296, [
       (EN.Certificate.SharedKeys.v23169, maskMove252), (EN.Certificate.SharedKeys.v30785,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 143), mark79, mark143, template296, [
       (EN.Certificate.SharedKeys.v23170, maskMove252), (EN.Certificate.SharedKeys.v30786,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 144), mark79, mark144, template296, [
       (EN.Certificate.SharedKeys.v23171, maskMove252), (EN.Certificate.SharedKeys.v30787,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 145), mark79, mark145, template296, [
       (EN.Certificate.SharedKeys.v23170, maskMove253), (EN.Certificate.SharedKeys.v30777,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 146), mark79, mark146, template296, [
       (EN.Certificate.SharedKeys.v23175, maskMove252), (EN.Certificate.SharedKeys.v30795,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 147), mark79, mark147, template296, [
       (EN.Certificate.SharedKeys.v23172, maskMove252), (EN.Certificate.SharedKeys.v30792,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 148), mark79, mark148, template296, [
       (EN.Certificate.SharedKeys.v23175, maskMove253), (EN.Certificate.SharedKeys.v30789,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 149), mark79, mark149, template296, [
       (EN.Certificate.SharedKeys.v23173, maskMove252), (EN.Certificate.SharedKeys.v30793,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 150), mark79, mark150, template296, [
       (EN.Certificate.SharedKeys.v23176, maskMove252), (EN.Certificate.SharedKeys.v30790,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 151), mark79, mark151, template296, [
       (EN.Certificate.SharedKeys.v23173, maskMove253), (EN.Certificate.SharedKeys.v30788,
       maskMove991)]⟩,
     ⟨(blockIndex 79), (blockIndex 152), mark79, mark152, template297, [
       (EN.Certificate.SharedKeys.v05822, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 153), mark79, mark153, template298, [
       (EN.Certificate.SharedKeys.v21923, maskMove359), (EN.Certificate.SharedKeys.v31299,
       maskMove1112)]⟩,
     ⟨(blockIndex 79), (blockIndex 154), mark79, mark154, template297, [
       (EN.Certificate.SharedKeys.v05829, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 155), mark79, mark155, template298, [
       (EN.Certificate.SharedKeys.v21924, maskMove359), (EN.Certificate.SharedKeys.v31300,
       maskMove1112)]⟩,
     ⟨(blockIndex 79), (blockIndex 156), mark79, mark156, template297, [
       (EN.Certificate.SharedKeys.v05835, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 157), mark79, mark157, template298, [
       (EN.Certificate.SharedKeys.v21918, maskMove359), (EN.Certificate.SharedKeys.v31301,
       maskMove1112)]⟩,
     ⟨(blockIndex 79), (blockIndex 158), mark79, mark158, template297, [
       (EN.Certificate.SharedKeys.v05858, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 159), mark79, mark159, template298, [
       (EN.Certificate.SharedKeys.v21925, maskMove359), (EN.Certificate.SharedKeys.v31305,
       maskMove1112)]⟩,
     ⟨(blockIndex 79), (blockIndex 160), mark79, mark160, template297, [
       (EN.Certificate.SharedKeys.v05842, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 161), mark79, mark161, template298, [
       (EN.Certificate.SharedKeys.v21908, maskMove359), (EN.Certificate.SharedKeys.v31302,
       maskMove1112)]⟩,
     ⟨(blockIndex 79), (blockIndex 162), mark79, mark162, template297, [
       (EN.Certificate.SharedKeys.v05847, maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 163), mark79, mark163, template298, [
       (EN.Certificate.SharedKeys.v21909, maskMove360), (EN.Certificate.SharedKeys.v31303,
       maskMove1112)]⟩,
     ⟨(blockIndex 79), (blockIndex 164), mark79, mark164, template298, [
       (EN.Certificate.SharedKeys.v21921, maskMove359), (EN.Certificate.SharedKeys.v31296,
       maskMove1114)]⟩,
     ⟨(blockIndex 79), (blockIndex 165), mark79, mark165, template299, [
       (EN.Certificate.SharedKeys.v24286, maskMove363), (EN.Certificate.SharedKeys.v31331,
       maskMove1117)]⟩,
     ⟨(blockIndex 79), (blockIndex 166), mark79, mark166, template299, [
       (EN.Certificate.SharedKeys.v24287, maskMove363), (EN.Certificate.SharedKeys.v31332,
       maskMove1117)]⟩,
     ⟨(blockIndex 79), (blockIndex 167), mark79, mark167, template299, [
       (EN.Certificate.SharedKeys.v24282, maskMove363), (EN.Certificate.SharedKeys.v31333,
       maskMove1117)]⟩] (by checked_rfl)

end Representatives10912

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives10944


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 168), mark79, mark168, template299, [
      (EN.Certificate.SharedKeys.v24282, maskMove364), (EN.Certificate.SharedKeys.v31313,
      maskMove1117)]⟩,
     ⟨(blockIndex 79), (blockIndex 169), mark79, mark169, template299, [
       (EN.Certificate.SharedKeys.v24289, maskMove363), (EN.Certificate.SharedKeys.v31337,
       maskMove1117)]⟩,
     ⟨(blockIndex 79), (blockIndex 170), mark79, mark170, template299, [
       (EN.Certificate.SharedKeys.v24272, maskMove363), (EN.Certificate.SharedKeys.v31334,
       maskMove1117)]⟩,
     ⟨(blockIndex 79), (blockIndex 171), mark79, mark171, template299, [
       (EN.Certificate.SharedKeys.v24273, maskMove365), (EN.Certificate.SharedKeys.v31335,
       maskMove1117)]⟩,
     ⟨(blockIndex 79), (blockIndex 172), mark79, mark172, template299, [
       (EN.Certificate.SharedKeys.v24288, maskMove363), (EN.Certificate.SharedKeys.v31326,
       maskMove1117)]⟩,
     ⟨(blockIndex 79), (blockIndex 173), mark79, mark173, template300, [
       (EN.Certificate.SharedKeys.v26006, maskMove378), (EN.Certificate.SharedKeys.v31391,
       maskMove1127)]⟩,
     ⟨(blockIndex 79), (blockIndex 174), mark79, mark174, template300, [
       (EN.Certificate.SharedKeys.v26010, maskMove378), (EN.Certificate.SharedKeys.v31392,
       maskMove1127)]⟩,
     ⟨(blockIndex 79), (blockIndex 175), mark79, mark175, template300, [
       (EN.Certificate.SharedKeys.v26009, maskMove378), (EN.Certificate.SharedKeys.v31393,
       maskMove1127)]⟩,
     ⟨(blockIndex 79), (blockIndex 176), mark79, mark176, template300, [
       (EN.Certificate.SharedKeys.v26008, maskMove378), (EN.Certificate.SharedKeys.v31397,
       maskMove1127)]⟩,
     ⟨(blockIndex 79), (blockIndex 177), mark79, mark177, template300, [
       (EN.Certificate.SharedKeys.v25985, maskMove378), (EN.Certificate.SharedKeys.v31394,
       maskMove1127)]⟩,
     ⟨(blockIndex 79), (blockIndex 178), mark79, mark178, template300, [
       (EN.Certificate.SharedKeys.v26007, maskMove378), (EN.Certificate.SharedKeys.v31378,
       maskMove1127)]⟩,
     ⟨(blockIndex 79), (blockIndex 179), mark79, mark179, template300, [
       (EN.Certificate.SharedKeys.v25993, maskMove378), (EN.Certificate.SharedKeys.v31395,
       maskMove1127)]⟩,
     ⟨(blockIndex 79), (blockIndex 180), mark79, mark180, template300, [
       (EN.Certificate.SharedKeys.v26011, maskMove378), (EN.Certificate.SharedKeys.v31387,
       maskMove1128)]⟩,
     ⟨(blockIndex 79), (blockIndex 181), mark79, mark181, template301, [
       (EN.Certificate.SharedKeys.v26752, maskMove380), (EN.Certificate.SharedKeys.v31445,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 182), mark79, mark182, template301, [
       (EN.Certificate.SharedKeys.v26753, maskMove380), (EN.Certificate.SharedKeys.v31446,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 183), mark79, mark183, template301, [
       (EN.Certificate.SharedKeys.v26754, maskMove380), (EN.Certificate.SharedKeys.v31447,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 184), mark79, mark184, template301, [
       (EN.Certificate.SharedKeys.v26746, maskMove380), (EN.Certificate.SharedKeys.v31411,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 185), mark79, mark185, template301, [
       (EN.Certificate.SharedKeys.v26757, maskMove380), (EN.Certificate.SharedKeys.v31451,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 186), mark79, mark186, template301, [
       (EN.Certificate.SharedKeys.v26722, maskMove380), (EN.Certificate.SharedKeys.v31448,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 187), mark79, mark187, template301, [
       (EN.Certificate.SharedKeys.v26755, maskMove380), (EN.Certificate.SharedKeys.v31421,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 188), mark79, mark188, template301, [
       (EN.Certificate.SharedKeys.v26731, maskMove380), (EN.Certificate.SharedKeys.v31449,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 189), mark79, mark189, template301, [
       (EN.Certificate.SharedKeys.v26756, maskMove380), (EN.Certificate.SharedKeys.v31438,
       maskMove1130)]⟩,
     ⟨(blockIndex 79), (blockIndex 190), mark79, mark190, template302, [
       (EN.Certificate.SharedKeys.v26024, maskMove416), (EN.Certificate.SharedKeys.v31398,
       maskMove1154)]⟩,
     ⟨(blockIndex 79), (blockIndex 191), mark79, mark191, template302, [
       (EN.Certificate.SharedKeys.v26010, maskMove416), (EN.Certificate.SharedKeys.v31392,
       maskMove1154)]⟩,
     ⟨(blockIndex 79), (blockIndex 192), mark79, mark192, template302, [
       (EN.Certificate.SharedKeys.v26022, maskMove416), (EN.Certificate.SharedKeys.v31399,
       maskMove1154)]⟩,
     ⟨(blockIndex 79), (blockIndex 193), mark79, mark193, template302, [
       (EN.Certificate.SharedKeys.v26019, maskMove416), (EN.Certificate.SharedKeys.v31402,
       maskMove1154)]⟩,
     ⟨(blockIndex 79), (blockIndex 194), mark79, mark194, template302, [
       (EN.Certificate.SharedKeys.v25997, maskMove416), (EN.Certificate.SharedKeys.v31400,
       maskMove1154)]⟩,
     ⟨(blockIndex 79), (blockIndex 195), mark79, mark195, template302, [
       (EN.Certificate.SharedKeys.v25989, maskMove416), (EN.Certificate.SharedKeys.v31395,
       maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 196), mark79, mark196, template302, [
       (EN.Certificate.SharedKeys.v26015, maskMove416), (EN.Certificate.SharedKeys.v31379,
       maskMove1154)]⟩,
     ⟨(blockIndex 79), (blockIndex 197), mark79, mark197, template302, [
       (EN.Certificate.SharedKeys.v26025, maskMove416), (EN.Certificate.SharedKeys.v31388,
       maskMove1155)]⟩,
     ⟨(blockIndex 79), (blockIndex 198), mark79, mark198, template303, [
       (EN.Certificate.SharedKeys.v26758, maskMove418), (EN.Certificate.SharedKeys.v31452,
       maskMove1157)]⟩,
     ⟨(blockIndex 79), (blockIndex 199), mark79, mark199, template303, [
       (EN.Certificate.SharedKeys.v26753, maskMove418), (EN.Certificate.SharedKeys.v31446,
       maskMove1157)]⟩] (by checked_rfl)

end Representatives10944

namespace Representatives10976


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 200), mark79, mark200, template303, [
      (EN.Certificate.SharedKeys.v26759, maskMove418), (EN.Certificate.SharedKeys.v31453,
      maskMove1157)]⟩,
     ⟨(blockIndex 79), (blockIndex 201), mark79, mark201, template303, [
       (EN.Certificate.SharedKeys.v26747, maskMove418), (EN.Certificate.SharedKeys.v31412,
       maskMove1157)]⟩,
     ⟨(blockIndex 79), (blockIndex 202), mark79, mark202, template303, [
       (EN.Certificate.SharedKeys.v26762, maskMove418), (EN.Certificate.SharedKeys.v31457,
       maskMove1157)]⟩,
     ⟨(blockIndex 79), (blockIndex 203), mark79, mark203, template303, [
       (EN.Certificate.SharedKeys.v26732, maskMove418), (EN.Certificate.SharedKeys.v31455,
       maskMove1157)]⟩,
     ⟨(blockIndex 79), (blockIndex 204), mark79, mark204, template303, [
       (EN.Certificate.SharedKeys.v26723, maskMove418), (EN.Certificate.SharedKeys.v31454,
       maskMove1157)]⟩,
     ⟨(blockIndex 79), (blockIndex 205), mark79, mark205, template303, [
       (EN.Certificate.SharedKeys.v26760, maskMove418), (EN.Certificate.SharedKeys.v31422,
       maskMove1157)]⟩,
     ⟨(blockIndex 79), (blockIndex 206), mark79, mark206, template303, [
       (EN.Certificate.SharedKeys.v26761, maskMove418), (EN.Certificate.SharedKeys.v31439,
       maskMove1157)]⟩,
     ⟨(blockIndex 79), (blockIndex 207), mark79, mark207, template304, [
       (EN.Certificate.SharedKeys.v30313, maskMove426), (EN.Certificate.SharedKeys.v31530,
       maskMove1165)]⟩,
     ⟨(blockIndex 79), (blockIndex 208), mark79, mark208, template304, [
       (EN.Certificate.SharedKeys.v30314, maskMove426), (EN.Certificate.SharedKeys.v31531,
       maskMove1165)]⟩,
     ⟨(blockIndex 79), (blockIndex 209), mark79, mark209, template304, [
       (EN.Certificate.SharedKeys.v30315, maskMove426), (EN.Certificate.SharedKeys.v31532,
       maskMove1165)]⟩,
     ⟨(blockIndex 79), (blockIndex 210), mark79, mark210, template304, [
       (EN.Certificate.SharedKeys.v30319, maskMove426), (EN.Certificate.SharedKeys.v31536,
       maskMove1165)]⟩,
     ⟨(blockIndex 79), (blockIndex 211), mark79, mark211, template304, [
       (EN.Certificate.SharedKeys.v30305, maskMove426), (EN.Certificate.SharedKeys.v31533,
       maskMove1165)]⟩,
     ⟨(blockIndex 79), (blockIndex 212), mark79, mark212, template304, [
       (EN.Certificate.SharedKeys.v30316, maskMove426), (EN.Certificate.SharedKeys.v31519,
       maskMove1165)]⟩,
     ⟨(blockIndex 79), (blockIndex 213), mark79, mark213, template304, [
       (EN.Certificate.SharedKeys.v30306, maskMove427), (EN.Certificate.SharedKeys.v31534,
       maskMove1165)]⟩,
     ⟨(blockIndex 79), (blockIndex 214), mark79, mark214, template304, [
       (EN.Certificate.SharedKeys.v30317, maskMove426), (EN.Certificate.SharedKeys.v31520,
       maskMove1166)]⟩,
     ⟨(blockIndex 79), (blockIndex 215), mark79, mark215, template304, [
       (EN.Certificate.SharedKeys.v30318, maskMove426), (EN.Certificate.SharedKeys.v31527,
       maskMove1167)]⟩,
     ⟨(blockIndex 79), (blockIndex 216), mark79, mark216, template305, [
       (EN.Certificate.SharedKeys.v30765, maskMove432), (EN.Certificate.SharedKeys.v31574,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 217), mark79, mark217, template305, [
       (EN.Certificate.SharedKeys.v30766, maskMove432), (EN.Certificate.SharedKeys.v31575,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 218), mark79, mark218, template305, [
       (EN.Certificate.SharedKeys.v30767, maskMove432), (EN.Certificate.SharedKeys.v31576,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 219), mark79, mark219, template305, [
       (EN.Certificate.SharedKeys.v30762, maskMove432), (EN.Certificate.SharedKeys.v31545,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 220), mark79, mark220, template305, [
       (EN.Certificate.SharedKeys.v30771, maskMove432), (EN.Certificate.SharedKeys.v31580,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 221), mark79, mark221, template305, [
       (EN.Certificate.SharedKeys.v30752, maskMove432), (EN.Certificate.SharedKeys.v31577,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 222), mark79, mark222, template305, [
       (EN.Certificate.SharedKeys.v30768, maskMove432), (EN.Certificate.SharedKeys.v31554,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 223), mark79, mark223, template305, [
       (EN.Certificate.SharedKeys.v30753, maskMove433), (EN.Certificate.SharedKeys.v31578,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 224), mark79, mark224, template305, [
       (EN.Certificate.SharedKeys.v30769, maskMove432), (EN.Certificate.SharedKeys.v31555,
       maskMove1174)]⟩,
     ⟨(blockIndex 79), (blockIndex 225), mark79, mark225, template305, [
       (EN.Certificate.SharedKeys.v30770, maskMove432), (EN.Certificate.SharedKeys.v31569,
       maskMove1173)]⟩,
     ⟨(blockIndex 79), (blockIndex 226), mark79, mark226, template306, [
       (EN.Certificate.SharedKeys.v22353, maskMove529), (EN.Certificate.SharedKeys.v31342,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 227), mark79, mark227, template306, [
       (EN.Certificate.SharedKeys.v22354, maskMove529), (EN.Certificate.SharedKeys.v31343,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 228), mark79, mark228, template306, [
       (EN.Certificate.SharedKeys.v22348, maskMove529), (EN.Certificate.SharedKeys.v31344,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 229), mark79, mark229, template306, [
       (EN.Certificate.SharedKeys.v22355, maskMove529), (EN.Certificate.SharedKeys.v31345,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 230), mark79, mark230, template306, [
       (EN.Certificate.SharedKeys.v22332, maskMove529), (EN.Certificate.SharedKeys.v31334,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 231), mark79, mark231, template306, [
       (EN.Certificate.SharedKeys.v22333, maskMove530), (EN.Certificate.SharedKeys.v31335,
       maskMove1296)]⟩] (by checked_rfl)

end Representatives10976

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11008


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 232), mark79, mark232, template306, [
      (EN.Certificate.SharedKeys.v22339, maskMove529), (EN.Certificate.SharedKeys.v31315,
      maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 233), mark79, mark233, template306, [
       (EN.Certificate.SharedKeys.v22351, maskMove529), (EN.Certificate.SharedKeys.v31322,
       maskMove1295)]⟩,
     ⟨(blockIndex 79), (blockIndex 234), mark79, mark234, template307, [
       (EN.Certificate.SharedKeys.v24353, maskMove534), (EN.Certificate.SharedKeys.v31365,
       maskMove1299)]⟩,
     ⟨(blockIndex 79), (blockIndex 235), mark79, mark235, template307, [
       (EN.Certificate.SharedKeys.v24354, maskMove534), (EN.Certificate.SharedKeys.v31366,
       maskMove1299)]⟩,
     ⟨(blockIndex 79), (blockIndex 236), mark79, mark236, template307, [
       (EN.Certificate.SharedKeys.v24355, maskMove534), (EN.Certificate.SharedKeys.v31367,
       maskMove1299)]⟩,
     ⟨(blockIndex 79), (blockIndex 237), mark79, mark237, template307, [
       (EN.Certificate.SharedKeys.v24349, maskMove534), (EN.Certificate.SharedKeys.v31353,
       maskMove1299)]⟩,
     ⟨(blockIndex 79), (blockIndex 238), mark79, mark238, template307, [
       (EN.Certificate.SharedKeys.v24357, maskMove534), (EN.Certificate.SharedKeys.v31371,
       maskMove1299)]⟩,
     ⟨(blockIndex 79), (blockIndex 239), mark79, mark239, template307, [
       (EN.Certificate.SharedKeys.v24337, maskMove534), (EN.Certificate.SharedKeys.v31368,
       maskMove1299)]⟩,
     ⟨(blockIndex 79), (blockIndex 240), mark79, mark240, template307, [
       (EN.Certificate.SharedKeys.v24338, maskMove535), (EN.Certificate.SharedKeys.v31369,
       maskMove1299)]⟩,
     ⟨(blockIndex 79), (blockIndex 241), mark79, mark241, template307, [
       (EN.Certificate.SharedKeys.v24329, maskMove534), (EN.Certificate.SharedKeys.v31355,
       maskMove1301)]⟩,
     ⟨(blockIndex 79), (blockIndex 242), mark79, mark242, template307, [
       (EN.Certificate.SharedKeys.v24356, maskMove534), (EN.Certificate.SharedKeys.v31362,
       maskMove1301)]⟩,
     ⟨(blockIndex 79), (blockIndex 243), mark79, mark243, template308, [
       (EN.Certificate.SharedKeys.v26195, maskMove546), (EN.Certificate.SharedKeys.v31463,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 244), mark79, mark244, template308, [
       (EN.Certificate.SharedKeys.v26197, maskMove546), (EN.Certificate.SharedKeys.v31464,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 245), mark79, mark245, template308, [
       (EN.Certificate.SharedKeys.v26196, maskMove546), (EN.Certificate.SharedKeys.v31465,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 246), mark79, mark246, template308, [
       (EN.Certificate.SharedKeys.v26199, maskMove546), (EN.Certificate.SharedKeys.v31466,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 247), mark79, mark247, template308, [
       (EN.Certificate.SharedKeys.v26165, maskMove546), (EN.Certificate.SharedKeys.v31448,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 248), mark79, mark248, template308, [
       (EN.Certificate.SharedKeys.v26198, maskMove546), (EN.Certificate.SharedKeys.v31424,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 249), mark79, mark249, template308, [
       (EN.Certificate.SharedKeys.v26182, maskMove546), (EN.Certificate.SharedKeys.v31454,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 250), mark79, mark250, template308, [
       (EN.Certificate.SharedKeys.v26174, maskMove546), (EN.Certificate.SharedKeys.v31414,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 251), mark79, mark251, template308, [
       (EN.Certificate.SharedKeys.v26200, maskMove546), (EN.Certificate.SharedKeys.v31433,
       maskMove1310)]⟩,
     ⟨(blockIndex 79), (blockIndex 252), mark79, mark252, template309, [
       (EN.Certificate.SharedKeys.v26884, maskMove548), (EN.Certificate.SharedKeys.v31500,
       maskMove1312)]⟩,
     ⟨(blockIndex 79), (blockIndex 253), mark79, mark253, template309, [
       (EN.Certificate.SharedKeys.v26885, maskMove548), (EN.Certificate.SharedKeys.v31501,
       maskMove1312)]⟩,
     ⟨(blockIndex 79), (blockIndex 254), mark79, mark254, template309, [
       (EN.Certificate.SharedKeys.v26886, maskMove548), (EN.Certificate.SharedKeys.v31502,
       maskMove1312)]⟩,
     ⟨(blockIndex 79), (blockIndex 255), mark79, mark255, template309, [
       (EN.Certificate.SharedKeys.v26878, maskMove548), (EN.Certificate.SharedKeys.v31478,
       maskMove1312)]⟩,
     ⟨(blockIndex 79), (blockIndex 256), mark79, mark256, template309, [
       (EN.Certificate.SharedKeys.v26889, maskMove548), (EN.Certificate.SharedKeys.v31506,
       maskMove1312)]⟩,
     ⟨(blockIndex 79), (blockIndex 257), mark79, mark257, template309, [
       (EN.Certificate.SharedKeys.v26854, maskMove548), (EN.Certificate.SharedKeys.v31503,
       maskMove1312)]⟩,
     ⟨(blockIndex 79), (blockIndex 258), mark79, mark258, template309, [
       (EN.Certificate.SharedKeys.v26887, maskMove548), (EN.Certificate.SharedKeys.v31487,
       maskMove1312)]⟩,
     ⟨(blockIndex 79), (blockIndex 259), mark79, mark259, template309, [
       (EN.Certificate.SharedKeys.v26863, maskMove548), (EN.Certificate.SharedKeys.v31504,
       maskMove1312)]⟩,
     ⟨(blockIndex 79), (blockIndex 260), mark79, mark260, template309, [
       (EN.Certificate.SharedKeys.v26844, maskMove548), (EN.Certificate.SharedKeys.v31481,
       maskMove1313)]⟩,
     ⟨(blockIndex 79), (blockIndex 261), mark79, mark261, template309, [
       (EN.Certificate.SharedKeys.v26888, maskMove548), (EN.Certificate.SharedKeys.v31496,
       maskMove1313)]⟩,
     ⟨(blockIndex 79), (blockIndex 262), mark79, mark262, template310, [
       (EN.Certificate.SharedKeys.v26206, maskMove580), (EN.Certificate.SharedKeys.v31467,
       maskMove1347)]⟩,
     ⟨(blockIndex 79), (blockIndex 263), mark79, mark263, template310, [
       (EN.Certificate.SharedKeys.v26197, maskMove580), (EN.Certificate.SharedKeys.v31464,
       maskMove1347)]⟩] (by checked_rfl)

end Representatives11008

namespace Representatives11040


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 264), mark79, mark264, template310, [
      (EN.Certificate.SharedKeys.v26202, maskMove580), (EN.Certificate.SharedKeys.v31468,
      maskMove1347)]⟩,
     ⟨(blockIndex 79), (blockIndex 265), mark79, mark265, template310, [
       (EN.Certificate.SharedKeys.v26208, maskMove580), (EN.Certificate.SharedKeys.v31469,
       maskMove1347)]⟩,
     ⟨(blockIndex 79), (blockIndex 266), mark79, mark266, template310, [
       (EN.Certificate.SharedKeys.v26184, maskMove580), (EN.Certificate.SharedKeys.v31455,
       maskMove1347)]⟩,
     ⟨(blockIndex 79), (blockIndex 267), mark79, mark267, template310, [
       (EN.Certificate.SharedKeys.v26167, maskMove580), (EN.Certificate.SharedKeys.v31449,
       maskMove1347)]⟩,
     ⟨(blockIndex 79), (blockIndex 268), mark79, mark268, template310, [
       (EN.Certificate.SharedKeys.v26207, maskMove580), (EN.Certificate.SharedKeys.v31425,
       maskMove1347)]⟩,
     ⟨(blockIndex 79), (blockIndex 269), mark79, mark269, template310, [
       (EN.Certificate.SharedKeys.v26176, maskMove580), (EN.Certificate.SharedKeys.v31415,
       maskMove1347)]⟩,
     ⟨(blockIndex 79), (blockIndex 270), mark79, mark270, template310, [
       (EN.Certificate.SharedKeys.v26209, maskMove580), (EN.Certificate.SharedKeys.v31434,
       maskMove1347)]⟩,
     ⟨(blockIndex 79), (blockIndex 271), mark79, mark271, template311, [
       (EN.Certificate.SharedKeys.v26890, maskMove582), (EN.Certificate.SharedKeys.v31507,
       maskMove1349)]⟩,
     ⟨(blockIndex 79), (blockIndex 272), mark79, mark272, template311, [
       (EN.Certificate.SharedKeys.v26885, maskMove582), (EN.Certificate.SharedKeys.v31501,
       maskMove1349)]⟩,
     ⟨(blockIndex 79), (blockIndex 273), mark79, mark273, template311, [
       (EN.Certificate.SharedKeys.v26891, maskMove582), (EN.Certificate.SharedKeys.v31508,
       maskMove1349)]⟩,
     ⟨(blockIndex 79), (blockIndex 274), mark79, mark274, template311, [
       (EN.Certificate.SharedKeys.v26879, maskMove582), (EN.Certificate.SharedKeys.v31479,
       maskMove1349)]⟩,
     ⟨(blockIndex 79), (blockIndex 275), mark79, mark275, template311, [
       (EN.Certificate.SharedKeys.v26894, maskMove582), (EN.Certificate.SharedKeys.v31511,
       maskMove1349)]⟩,
     ⟨(blockIndex 79), (blockIndex 276), mark79, mark276, template311, [
       (EN.Certificate.SharedKeys.v26864, maskMove582), (EN.Certificate.SharedKeys.v31509,
       maskMove1349)]⟩,
     ⟨(blockIndex 79), (blockIndex 277), mark79, mark277, template311, [
       (EN.Certificate.SharedKeys.v26855, maskMove582), (EN.Certificate.SharedKeys.v31504,
       maskMove1350)]⟩,
     ⟨(blockIndex 79), (blockIndex 278), mark79, mark278, template311, [
       (EN.Certificate.SharedKeys.v26892, maskMove582), (EN.Certificate.SharedKeys.v31488,
       maskMove1349)]⟩,
     ⟨(blockIndex 79), (blockIndex 279), mark79, mark279, template311, [
       (EN.Certificate.SharedKeys.v26845, maskMove582), (EN.Certificate.SharedKeys.v31482,
       maskMove1350)]⟩,
     ⟨(blockIndex 79), (blockIndex 280), mark79, mark280, template311, [
       (EN.Certificate.SharedKeys.v26893, maskMove582), (EN.Certificate.SharedKeys.v31497,
       maskMove1350)]⟩,
     ⟨(blockIndex 79), (blockIndex 281), mark79, mark281, template312, [
       (EN.Certificate.SharedKeys.v30359, maskMove592), (EN.Certificate.SharedKeys.v31585,
       maskMove1362)]⟩,
     ⟨(blockIndex 79), (blockIndex 282), mark79, mark282, template312, [
       (EN.Certificate.SharedKeys.v30360, maskMove592), (EN.Certificate.SharedKeys.v31586,
       maskMove1362)]⟩,
     ⟨(blockIndex 79), (blockIndex 283), mark79, mark283, template312, [
       (EN.Certificate.SharedKeys.v30361, maskMove592), (EN.Certificate.SharedKeys.v31587,
       maskMove1362)]⟩,
     ⟨(blockIndex 79), (blockIndex 284), mark79, mark284, template312, [
       (EN.Certificate.SharedKeys.v30362, maskMove592), (EN.Certificate.SharedKeys.v31588,
       maskMove1362)]⟩,
     ⟨(blockIndex 79), (blockIndex 285), mark79, mark285, template312, [
       (EN.Certificate.SharedKeys.v30338, maskMove592), (EN.Certificate.SharedKeys.v31577,
       maskMove1362)]⟩,
     ⟨(blockIndex 79), (blockIndex 286), mark79, mark286, template312, [
       (EN.Certificate.SharedKeys.v30351, maskMove592), (EN.Certificate.SharedKeys.v31557,
       maskMove1362)]⟩,
     ⟨(blockIndex 79), (blockIndex 287), mark79, mark287, template312, [
       (EN.Certificate.SharedKeys.v30339, maskMove593), (EN.Certificate.SharedKeys.v31578,
       maskMove1363)]⟩,
     ⟨(blockIndex 79), (blockIndex 288), mark79, mark288, template312, [
       (EN.Certificate.SharedKeys.v30352, maskMove593), (EN.Certificate.SharedKeys.v31558,
       maskMove1363)]⟩,
     ⟨(blockIndex 79), (blockIndex 289), mark79, mark289, template312, [
       (EN.Certificate.SharedKeys.v30329, maskMove592), (EN.Certificate.SharedKeys.v31547,
       maskMove1362)]⟩,
     ⟨(blockIndex 79), (blockIndex 290), mark79, mark290, template312, [
       (EN.Certificate.SharedKeys.v30356, maskMove592), (EN.Certificate.SharedKeys.v31565,
       maskMove1362)]⟩,
     ⟨(blockIndex 79), (blockIndex 291), mark79, mark291, template313, [
       (EN.Certificate.SharedKeys.v30820, maskMove597), (EN.Certificate.SharedKeys.v31616,
       maskMove1366)]⟩,
     ⟨(blockIndex 79), (blockIndex 292), mark79, mark292, template313, [
       (EN.Certificate.SharedKeys.v30821, maskMove597), (EN.Certificate.SharedKeys.v31617,
       maskMove1366)]⟩,
     ⟨(blockIndex 79), (blockIndex 293), mark79, mark293, template313, [
       (EN.Certificate.SharedKeys.v30822, maskMove597), (EN.Certificate.SharedKeys.v31618,
       maskMove1366)]⟩,
     ⟨(blockIndex 79), (blockIndex 294), mark79, mark294, template313, [
       (EN.Certificate.SharedKeys.v30806, maskMove597), (EN.Certificate.SharedKeys.v31597,
       maskMove1366)]⟩,
     ⟨(blockIndex 79), (blockIndex 295), mark79, mark295, template313, [
       (EN.Certificate.SharedKeys.v30823, maskMove597), (EN.Certificate.SharedKeys.v31622,
       maskMove1366)]⟩] (by checked_rfl)

end Representatives11040

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11072


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 296), mark79, mark296, template313, [
      (EN.Certificate.SharedKeys.v30792, maskMove597), (EN.Certificate.SharedKeys.v31619,
      maskMove1366)]⟩,
     ⟨(blockIndex 79), (blockIndex 297), mark79, mark297, template313, [
       (EN.Certificate.SharedKeys.v30812, maskMove597), (EN.Certificate.SharedKeys.v31605,
       maskMove1366)]⟩,
     ⟨(blockIndex 79), (blockIndex 298), mark79, mark298, template313, [
       (EN.Certificate.SharedKeys.v30793, maskMove598), (EN.Certificate.SharedKeys.v31620,
       maskMove1366)]⟩,
     ⟨(blockIndex 79), (blockIndex 299), mark79, mark299, template313, [
       (EN.Certificate.SharedKeys.v30813, maskMove598), (EN.Certificate.SharedKeys.v31606,
       maskMove1367)]⟩,
     ⟨(blockIndex 79), (blockIndex 300), mark79, mark300, template313, [
       (EN.Certificate.SharedKeys.v30782, maskMove597), (EN.Certificate.SharedKeys.v31599,
       maskMove1368)]⟩,
     ⟨(blockIndex 79), (blockIndex 301), mark79, mark301, template313, [
       (EN.Certificate.SharedKeys.v30817, maskMove597), (EN.Certificate.SharedKeys.v31613,
       maskMove1368)]⟩,
     ⟨(blockIndex 82), (blockIndex 82), mark82, mark82, template262, [
       (EN.Certificate.SharedKeys.v02154, maskMove0)]⟩,
     ⟨(blockIndex 82), (blockIndex 83), mark82, mark83, template263, [
       (EN.Certificate.SharedKeys.v05868, maskMove16)]⟩,
     ⟨(blockIndex 82), (blockIndex 84), mark82, mark84, template262, [
       (EN.Certificate.SharedKeys.v02170, maskMove0)]⟩,
     ⟨(blockIndex 82), (blockIndex 85), mark82, mark85, template263, [
       (EN.Certificate.SharedKeys.v05878, maskMove16)]⟩,
     ⟨(blockIndex 82), (blockIndex 86), mark82, mark86, template262, [
       (EN.Certificate.SharedKeys.v02186, maskMove0)]⟩,
     ⟨(blockIndex 82), (blockIndex 87), mark82, mark87, template263, [
       (EN.Certificate.SharedKeys.v05856, maskMove18)]⟩,
     ⟨(blockIndex 82), (blockIndex 90), mark82, mark90, template263, [
       (EN.Certificate.SharedKeys.v05873, maskMove16)]⟩,
     ⟨(blockIndex 82), (blockIndex 91), mark82, mark91, template264, [
       (EN.Certificate.SharedKeys.v06680, maskMove20)]⟩,
     ⟨(blockIndex 82), (blockIndex 93), mark82, mark93, template264, [
       (EN.Certificate.SharedKeys.v06745, maskMove20)]⟩,
     ⟨(blockIndex 82), (blockIndex 94), mark82, mark94, template264, [
       (EN.Certificate.SharedKeys.v06720, maskMove20)]⟩,
     ⟨(blockIndex 82), (blockIndex 95), mark82, mark95, template264, [
       (EN.Certificate.SharedKeys.v06764, maskMove20)]⟩,
     ⟨(blockIndex 82), (blockIndex 96), mark82, mark96, template264, [
       (EN.Certificate.SharedKeys.v06752, maskMove20)]⟩,
     ⟨(blockIndex 82), (blockIndex 98), mark82, mark98, template264, [
       (EN.Certificate.SharedKeys.v06758, maskMove20)]⟩,
     ⟨(blockIndex 82), (blockIndex 99), mark82, mark99, template265, [
       (EN.Certificate.SharedKeys.v08674, maskMove22)]⟩,
     ⟨(blockIndex 82), (blockIndex 100), mark82, mark100, template265, [
       (EN.Certificate.SharedKeys.v08723, maskMove22)]⟩,
     ⟨(blockIndex 82), (blockIndex 101), mark82, mark101, template265, [
       (EN.Certificate.SharedKeys.v08765, maskMove22)]⟩,
     ⟨(blockIndex 82), (blockIndex 102), mark82, mark102, template265, [
       (EN.Certificate.SharedKeys.v08779, maskMove22)]⟩,
     ⟨(blockIndex 82), (blockIndex 103), mark82, mark103, template265, [
       (EN.Certificate.SharedKeys.v08772, maskMove22)]⟩,
     ⟨(blockIndex 82), (blockIndex 104), mark82, mark104, template265, [
       (EN.Certificate.SharedKeys.v08786, maskMove22)]⟩,
     ⟨(blockIndex 82), (blockIndex 105), mark82, mark105, template265, [
       (EN.Certificate.SharedKeys.v08793, maskMove22)]⟩,
     ⟨(blockIndex 82), (blockIndex 106), mark82, mark106, template265, [
       (EN.Certificate.SharedKeys.v08800, maskMove22)]⟩,
     ⟨(blockIndex 82), (blockIndex 107), mark82, mark107, template266, [
       (EN.Certificate.SharedKeys.v09194, maskMove23)]⟩,
     ⟨(blockIndex 82), (blockIndex 108), mark82, mark108, template266, [
       (EN.Certificate.SharedKeys.v09234, maskMove23)]⟩,
     ⟨(blockIndex 82), (blockIndex 109), mark82, mark109, template266, [
       (EN.Certificate.SharedKeys.v09275, maskMove23)]⟩,
     ⟨(blockIndex 82), (blockIndex 110), mark82, mark110, template266, [
       (EN.Certificate.SharedKeys.v09234, maskMove24)]⟩,
     ⟨(blockIndex 82), (blockIndex 111), mark82, mark111, template266, [
       (EN.Certificate.SharedKeys.v09288, maskMove23)]⟩] (by checked_rfl)

end Representatives11072

namespace Representatives11104


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 112), mark82, mark112, template266, [
      (EN.Certificate.SharedKeys.v09281, maskMove23)]⟩,
     ⟨(blockIndex 82), (blockIndex 113), mark82, mark113, template266, [
       (EN.Certificate.SharedKeys.v09288, maskMove24)]⟩,
     ⟨(blockIndex 82), (blockIndex 114), mark82, mark114, template266, [
       (EN.Certificate.SharedKeys.v09295, maskMove23)]⟩,
     ⟨(blockIndex 82), (blockIndex 115), mark82, mark115, template266, [
       (EN.Certificate.SharedKeys.v09295, maskMove24)]⟩,
     ⟨(blockIndex 82), (blockIndex 133), mark82, mark133, template269, [
       (EN.Certificate.SharedKeys.v12032, maskMove29)]⟩,
     ⟨(blockIndex 82), (blockIndex 135), mark82, mark135, template269, [
       (EN.Certificate.SharedKeys.v12064, maskMove29)]⟩,
     ⟨(blockIndex 82), (blockIndex 136), mark82, mark136, template269, [
       (EN.Certificate.SharedKeys.v12069, maskMove29)]⟩,
     ⟨(blockIndex 82), (blockIndex 137), mark82, mark137, template269, [
       (EN.Certificate.SharedKeys.v12075, maskMove28)]⟩,
     ⟨(blockIndex 82), (blockIndex 138), mark82, mark138, template269, [
       (EN.Certificate.SharedKeys.v12074, maskMove29)]⟩,
     ⟨(blockIndex 82), (blockIndex 141), mark82, mark141, template269, [
       (EN.Certificate.SharedKeys.v12081, maskMove29)]⟩,
     ⟨(blockIndex 82), (blockIndex 142), mark82, mark142, template270, [
       (EN.Certificate.SharedKeys.v12151, maskMove32)]⟩,
     ⟨(blockIndex 82), (blockIndex 144), mark82, mark144, template270, [
       (EN.Certificate.SharedKeys.v12183, maskMove32)]⟩,
     ⟨(blockIndex 82), (blockIndex 145), mark82, mark145, template270, [
       (EN.Certificate.SharedKeys.v12151, maskMove35)]⟩,
     ⟨(blockIndex 82), (blockIndex 146), mark82, mark146, template270, [
       (EN.Certificate.SharedKeys.v12188, maskMove32)]⟩,
     ⟨(blockIndex 82), (blockIndex 147), mark82, mark147, template270, [
       (EN.Certificate.SharedKeys.v12194, maskMove32)]⟩,
     ⟨(blockIndex 82), (blockIndex 148), mark82, mark148, template270, [
       (EN.Certificate.SharedKeys.v12188, maskMove33)]⟩,
     ⟨(blockIndex 82), (blockIndex 151), mark82, mark151, template270, [
       (EN.Certificate.SharedKeys.v12194, maskMove35)]⟩,
     ⟨(blockIndex 82), (blockIndex 152), mark82, mark152, template271, [
       (EN.Certificate.SharedKeys.v02069, maskMove0)]⟩,
     ⟨(blockIndex 82), (blockIndex 153), mark82, mark153, template272, [
       (EN.Certificate.SharedKeys.v08558, maskMove38)]⟩,
     ⟨(blockIndex 82), (blockIndex 156), mark82, mark156, template271, [
       (EN.Certificate.SharedKeys.v02153, maskMove0)]⟩,
     ⟨(blockIndex 82), (blockIndex 157), mark82, mark157, template272, [
       (EN.Certificate.SharedKeys.v08540, maskMove38)]⟩,
     ⟨(blockIndex 82), (blockIndex 158), mark82, mark158, template271, [
       (EN.Certificate.SharedKeys.v02169, maskMove0)]⟩,
     ⟨(blockIndex 82), (blockIndex 159), mark82, mark159, template272, [
       (EN.Certificate.SharedKeys.v08552, maskMove38)]⟩,
     ⟨(blockIndex 82), (blockIndex 160), mark82, mark160, template271, [
       (EN.Certificate.SharedKeys.v02185, maskMove0)]⟩,
     ⟨(blockIndex 82), (blockIndex 161), mark82, mark161, template272, [
       (EN.Certificate.SharedKeys.v08565, maskMove38)]⟩,
     ⟨(blockIndex 82), (blockIndex 164), mark82, mark164, template272, [
       (EN.Certificate.SharedKeys.v08546, maskMove38)]⟩,
     ⟨(blockIndex 82), (blockIndex 165), mark82, mark165, template273, [
       (EN.Certificate.SharedKeys.v12343, maskMove40)]⟩,
     ⟨(blockIndex 82), (blockIndex 167), mark82, mark167, template273, [
       (EN.Certificate.SharedKeys.v12337, maskMove40)]⟩,
     ⟨(blockIndex 82), (blockIndex 168), mark82, mark168, template273, [
       (EN.Certificate.SharedKeys.v12350, maskMove40)]⟩,
     ⟨(blockIndex 82), (blockIndex 169), mark82, mark169, template273, [
       (EN.Certificate.SharedKeys.v12361, maskMove40)]⟩,
     ⟨(blockIndex 82), (blockIndex 170), mark82, mark170, template273, [
       (EN.Certificate.SharedKeys.v12367, maskMove40)]⟩,
     ⟨(blockIndex 82), (blockIndex 172), mark82, mark172, template273, [
       (EN.Certificate.SharedKeys.v12355, maskMove40)]⟩] (by checked_rfl)

end Representatives11104

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11136


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 173), mark82, mark173, template274, [
      (EN.Certificate.SharedKeys.v09891, maskMove44)]⟩,
     ⟨(blockIndex 82), (blockIndex 174), mark82, mark174, template274, [
       (EN.Certificate.SharedKeys.v09996, maskMove44)]⟩,
     ⟨(blockIndex 82), (blockIndex 175), mark82, mark175, template274, [
       (EN.Certificate.SharedKeys.v10031, maskMove44)]⟩,
     ⟨(blockIndex 82), (blockIndex 176), mark82, mark176, template274, [
       (EN.Certificate.SharedKeys.v09842, maskMove44)]⟩,
     ⟨(blockIndex 82), (blockIndex 177), mark82, mark177, template274, [
       (EN.Certificate.SharedKeys.v09968, maskMove44)]⟩,
     ⟨(blockIndex 82), (blockIndex 178), mark82, mark178, template274, [
       (EN.Certificate.SharedKeys.v09933, maskMove44)]⟩,
     ⟨(blockIndex 82), (blockIndex 179), mark82, mark179, template274, [
       (EN.Certificate.SharedKeys.v10017, maskMove44)]⟩,
     ⟨(blockIndex 82), (blockIndex 180), mark82, mark180, template274, [
       (EN.Certificate.SharedKeys.v10038, maskMove44)]⟩,
     ⟨(blockIndex 82), (blockIndex 181), mark82, mark181, template275, [
       (EN.Certificate.SharedKeys.v12659, maskMove45)]⟩,
     ⟨(blockIndex 82), (blockIndex 182), mark82, mark182, template275, [
       (EN.Certificate.SharedKeys.v12680, maskMove45)]⟩,
     ⟨(blockIndex 82), (blockIndex 183), mark82, mark183, template275, [
       (EN.Certificate.SharedKeys.v12712, maskMove45)]⟩,
     ⟨(blockIndex 82), (blockIndex 184), mark82, mark184, template275, [
       (EN.Certificate.SharedKeys.v12609, maskMove45)]⟩,
     ⟨(blockIndex 82), (blockIndex 185), mark82, mark185, template275, [
       (EN.Certificate.SharedKeys.v12633, maskMove46)]⟩,
     ⟨(blockIndex 82), (blockIndex 186), mark82, mark186, template275, [
       (EN.Certificate.SharedKeys.v12725, maskMove46)]⟩,
     ⟨(blockIndex 82), (blockIndex 187), mark82, mark187, template275, [
       (EN.Certificate.SharedKeys.v12697, maskMove46)]⟩,
     ⟨(blockIndex 82), (blockIndex 188), mark82, mark188, template275, [
       (EN.Certificate.SharedKeys.v12730, maskMove45)]⟩,
     ⟨(blockIndex 82), (blockIndex 189), mark82, mark189, template275, [
       (EN.Certificate.SharedKeys.v12719, maskMove45)]⟩,
     ⟨(blockIndex 82), (blockIndex 207), mark82, mark207, template278, [
       (EN.Certificate.SharedKeys.v11034, maskMove50)]⟩,
     ⟨(blockIndex 82), (blockIndex 209), mark82, mark209, template278, [
       (EN.Certificate.SharedKeys.v11066, maskMove50)]⟩,
     ⟨(blockIndex 82), (blockIndex 210), mark82, mark210, template278, [
       (EN.Certificate.SharedKeys.v10990, maskMove50)]⟩,
     ⟨(blockIndex 82), (blockIndex 211), mark82, mark211, template278, [
       (EN.Certificate.SharedKeys.v11059, maskMove50)]⟩,
     ⟨(blockIndex 82), (blockIndex 212), mark82, mark212, template278, [
       (EN.Certificate.SharedKeys.v11041, maskMove52)]⟩,
     ⟨(blockIndex 82), (blockIndex 215), mark82, mark215, template278, [
       (EN.Certificate.SharedKeys.v11072, maskMove50)]⟩,
     ⟨(blockIndex 82), (blockIndex 216), mark82, mark216, template279, [
       (EN.Certificate.SharedKeys.v13428, maskMove54)]⟩,
     ⟨(blockIndex 82), (blockIndex 218), mark82, mark218, template279, [
       (EN.Certificate.SharedKeys.v13445, maskMove54)]⟩,
     ⟨(blockIndex 82), (blockIndex 219), mark82, mark219, template279, [
       (EN.Certificate.SharedKeys.v13403, maskMove54)]⟩,
     ⟨(blockIndex 82), (blockIndex 220), mark82, mark220, template279, [
       (EN.Certificate.SharedKeys.v13411, maskMove58)]⟩,
     ⟨(blockIndex 82), (blockIndex 221), mark82, mark221, template279, [
       (EN.Certificate.SharedKeys.v13455, maskMove58)]⟩,
     ⟨(blockIndex 82), (blockIndex 222), mark82, mark222, template279, [
       (EN.Certificate.SharedKeys.v13438, maskMove56)]⟩,
     ⟨(blockIndex 82), (blockIndex 225), mark82, mark225, template279, [
       (EN.Certificate.SharedKeys.v13451, maskMove54)]⟩,
     ⟨(blockIndex 82), (blockIndex 226), mark82, mark226, template280, [
       (EN.Certificate.SharedKeys.v12763, maskMove62)]⟩,
     ⟨(blockIndex 82), (blockIndex 228), mark82, mark228, template280, [
       (EN.Certificate.SharedKeys.v12799, maskMove62)]⟩] (by checked_rfl)

end Representatives11136

namespace Representatives11168


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 229), mark82, mark229, template280, [
      (EN.Certificate.SharedKeys.v12815, maskMove62)]⟩,
     ⟨(blockIndex 82), (blockIndex 230), mark82, mark230, template280, [
       (EN.Certificate.SharedKeys.v12772, maskMove64)]⟩,
     ⟨(blockIndex 82), (blockIndex 232), mark82, mark232, template280, [
       (EN.Certificate.SharedKeys.v12805, maskMove62)]⟩,
     ⟨(blockIndex 82), (blockIndex 233), mark82, mark233, template280, [
       (EN.Certificate.SharedKeys.v12809, maskMove62)]⟩,
     ⟨(blockIndex 82), (blockIndex 234), mark82, mark234, template281, [
       (EN.Certificate.SharedKeys.v12891, maskMove66)]⟩,
     ⟨(blockIndex 82), (blockIndex 236), mark82, mark236, template281, [
       (EN.Certificate.SharedKeys.v12932, maskMove66)]⟩,
     ⟨(blockIndex 82), (blockIndex 237), mark82, mark237, template281, [
       (EN.Certificate.SharedKeys.v12846, maskMove66)]⟩,
     ⟨(blockIndex 82), (blockIndex 238), mark82, mark238, template281, [
       (EN.Certificate.SharedKeys.v12957, maskMove66)]⟩,
     ⟨(blockIndex 82), (blockIndex 239), mark82, mark239, template281, [
       (EN.Certificate.SharedKeys.v12951, maskMove66)]⟩,
     ⟨(blockIndex 82), (blockIndex 241), mark82, mark241, template281, [
       (EN.Certificate.SharedKeys.v12938, maskMove66)]⟩,
     ⟨(blockIndex 82), (blockIndex 242), mark82, mark242, template281, [
       (EN.Certificate.SharedKeys.v12944, maskMove66)]⟩,
     ⟨(blockIndex 82), (blockIndex 243), mark82, mark243, template282, [
       (EN.Certificate.SharedKeys.v13475, maskMove68)]⟩,
     ⟨(blockIndex 82), (blockIndex 244), mark82, mark244, template282, [
       (EN.Certificate.SharedKeys.v13529, maskMove68)]⟩,
     ⟨(blockIndex 82), (blockIndex 245), mark82, mark245, template282, [
       (EN.Certificate.SharedKeys.v13569, maskMove68)]⟩,
     ⟨(blockIndex 82), (blockIndex 246), mark82, mark246, template282, [
       (EN.Certificate.SharedKeys.v13588, maskMove68)]⟩,
     ⟨(blockIndex 82), (blockIndex 247), mark82, mark247, template282, [
       (EN.Certificate.SharedKeys.v13581, maskMove68)]⟩,
     ⟨(blockIndex 82), (blockIndex 248), mark82, mark248, template282, [
       (EN.Certificate.SharedKeys.v13493, maskMove69)]⟩,
     ⟨(blockIndex 82), (blockIndex 249), mark82, mark249, template282, [
       (EN.Certificate.SharedKeys.v13595, maskMove68)]⟩,
     ⟨(blockIndex 82), (blockIndex 250), mark82, mark250, template282, [
       (EN.Certificate.SharedKeys.v13540, maskMove69)]⟩,
     ⟨(blockIndex 82), (blockIndex 251), mark82, mark251, template282, [
       (EN.Certificate.SharedKeys.v13575, maskMove69)]⟩,
     ⟨(blockIndex 82), (blockIndex 252), mark82, mark252, template283, [
       (EN.Certificate.SharedKeys.v13678, maskMove70)]⟩,
     ⟨(blockIndex 82), (blockIndex 253), mark82, mark253, template283, [
       (EN.Certificate.SharedKeys.v13732, maskMove70)]⟩,
     ⟨(blockIndex 82), (blockIndex 254), mark82, mark254, template283, [
       (EN.Certificate.SharedKeys.v13772, maskMove70)]⟩,
     ⟨(blockIndex 82), (blockIndex 255), mark82, mark255, template283, [
       (EN.Certificate.SharedKeys.v13645, maskMove70)]⟩,
     ⟨(blockIndex 82), (blockIndex 256), mark82, mark256, template283, [
       (EN.Certificate.SharedKeys.v13791, maskMove70)]⟩,
     ⟨(blockIndex 82), (blockIndex 257), mark82, mark257, template283, [
       (EN.Certificate.SharedKeys.v13784, maskMove70)]⟩,
     ⟨(blockIndex 82), (blockIndex 258), mark82, mark258, template283, [
       (EN.Certificate.SharedKeys.v13696, maskMove71)]⟩,
     ⟨(blockIndex 82), (blockIndex 259), mark82, mark259, template283, [
       (EN.Certificate.SharedKeys.v13798, maskMove70)]⟩,
     ⟨(blockIndex 82), (blockIndex 260), mark82, mark260, template283, [
       (EN.Certificate.SharedKeys.v13743, maskMove71)]⟩,
     ⟨(blockIndex 82), (blockIndex 261), mark82, mark261, template283, [
       (EN.Certificate.SharedKeys.v13778, maskMove71)]⟩,
     ⟨(blockIndex 82), (blockIndex 281), mark82, mark281, template286, [
       (EN.Certificate.SharedKeys.v13980, maskMove76)]⟩,
     ⟨(blockIndex 82), (blockIndex 283), mark82, mark283, template286, [
       (EN.Certificate.SharedKeys.v14008, maskMove76)]⟩] (by checked_rfl)

end Representatives11168

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11200


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 82), (blockIndex 284), mark82, mark284, template286, [
      (EN.Certificate.SharedKeys.v14014, maskMove76)]⟩,
     ⟨(blockIndex 82), (blockIndex 285), mark82, mark285, template286, [
       (EN.Certificate.SharedKeys.v14020, maskMove76)]⟩,
     ⟨(blockIndex 82), (blockIndex 286), mark82, mark286, template286, [
       (EN.Certificate.SharedKeys.v13869, maskMove76)]⟩,
     ⟨(blockIndex 82), (blockIndex 289), mark82, mark289, template286, [
       (EN.Certificate.SharedKeys.v13916, maskMove76)]⟩,
     ⟨(blockIndex 82), (blockIndex 290), mark82, mark290, template286, [
       (EN.Certificate.SharedKeys.v13948, maskMove76)]⟩,
     ⟨(blockIndex 82), (blockIndex 291), mark82, mark291, template287, [
       (EN.Certificate.SharedKeys.v14256, maskMove78)]⟩,
     ⟨(blockIndex 82), (blockIndex 293), mark82, mark293, template287, [
       (EN.Certificate.SharedKeys.v14284, maskMove78)]⟩,
     ⟨(blockIndex 82), (blockIndex 294), mark82, mark294, template287, [
       (EN.Certificate.SharedKeys.v14085, maskMove78)]⟩,
     ⟨(blockIndex 82), (blockIndex 295), mark82, mark295, template287, [
       (EN.Certificate.SharedKeys.v14290, maskMove78)]⟩,
     ⟨(blockIndex 82), (blockIndex 296), mark82, mark296, template287, [
       (EN.Certificate.SharedKeys.v14296, maskMove78)]⟩,
     ⟨(blockIndex 82), (blockIndex 297), mark82, mark297, template287, [
       (EN.Certificate.SharedKeys.v14145, maskMove78)]⟩,
     ⟨(blockIndex 82), (blockIndex 300), mark82, mark300, template287, [
       (EN.Certificate.SharedKeys.v14192, maskMove78)]⟩,
     ⟨(blockIndex 82), (blockIndex 301), mark82, mark301, template287, [
       (EN.Certificate.SharedKeys.v14224, maskMove78)]⟩,
     ⟨(blockIndex 83), (blockIndex 83), mark83, mark83, template288, [
       (EN.Certificate.SharedKeys.v16482, maskMove210), (EN.Certificate.SharedKeys.v24276,
       maskMove950)]⟩,
     ⟨(blockIndex 83), (blockIndex 84), mark83, mark84, template289, [
       (EN.Certificate.SharedKeys.v05878, maskMove16)]⟩,
     ⟨(blockIndex 83), (blockIndex 85), mark83, mark85, template288, [
       (EN.Certificate.SharedKeys.v16483, maskMove210), (EN.Certificate.SharedKeys.v24280,
       maskMove950)]⟩,
     ⟨(blockIndex 83), (blockIndex 86), mark83, mark86, template289, [
       (EN.Certificate.SharedKeys.v05856, maskMove18)]⟩,
     ⟨(blockIndex 83), (blockIndex 87), mark83, mark87, template288, [
       (EN.Certificate.SharedKeys.v16471, maskMove210), (EN.Certificate.SharedKeys.v24278,
       maskMove950)]⟩,
     ⟨(blockIndex 83), (blockIndex 90), mark83, mark90, template288, [
       (EN.Certificate.SharedKeys.v16476, maskMove211), (EN.Certificate.SharedKeys.v24277,
       maskMove951)]⟩,
     ⟨(blockIndex 83), (blockIndex 91), mark83, mark91, template290, [
       (EN.Certificate.SharedKeys.v17239, maskMove213), (EN.Certificate.SharedKeys.v24335,
       maskMove952)]⟩,
     ⟨(blockIndex 83), (blockIndex 93), mark83, mark93, template290, [
       (EN.Certificate.SharedKeys.v17250, maskMove213), (EN.Certificate.SharedKeys.v24342,
       maskMove952)]⟩,
     ⟨(blockIndex 83), (blockIndex 94), mark83, mark94, template290, [
       (EN.Certificate.SharedKeys.v17246, maskMove213), (EN.Certificate.SharedKeys.v24327,
       maskMove952)]⟩,
     ⟨(blockIndex 83), (blockIndex 95), mark83, mark95, template290, [
       (EN.Certificate.SharedKeys.v17252, maskMove213), (EN.Certificate.SharedKeys.v24347,
       maskMove952)]⟩,
     ⟨(blockIndex 83), (blockIndex 96), mark83, mark96, template290, [
       (EN.Certificate.SharedKeys.v17243, maskMove215), (EN.Certificate.SharedKeys.v24344,
       maskMove952)]⟩,
     ⟨(blockIndex 83), (blockIndex 98), mark83, mark98, template290, [
       (EN.Certificate.SharedKeys.v17248, maskMove215), (EN.Certificate.SharedKeys.v24343,
       maskMove952)]⟩,
     ⟨(blockIndex 83), (blockIndex 99), mark83, mark99, template291, [
       (EN.Certificate.SharedKeys.v18544, maskMove218), (EN.Certificate.SharedKeys.v26720,
       maskMove958)]⟩,
     ⟨(blockIndex 83), (blockIndex 100), mark83, mark100, template291, [
       (EN.Certificate.SharedKeys.v18548, maskMove218), (EN.Certificate.SharedKeys.v26729,
       maskMove958)]⟩,
     ⟨(blockIndex 83), (blockIndex 101), mark83, mark101, template291, [
       (EN.Certificate.SharedKeys.v18551, maskMove218), (EN.Certificate.SharedKeys.v26737,
       maskMove958)]⟩,
     ⟨(blockIndex 83), (blockIndex 102), mark83, mark102, template291, [
       (EN.Certificate.SharedKeys.v18552, maskMove218), (EN.Certificate.SharedKeys.v26744,
       maskMove958)]⟩,
     ⟨(blockIndex 83), (blockIndex 103), mark83, mark103, template291, [
       (EN.Certificate.SharedKeys.v18518, maskMove218), (EN.Certificate.SharedKeys.v26739,
       maskMove958)]⟩,
     ⟨(blockIndex 83), (blockIndex 104), mark83, mark104, template291, [
       (EN.Certificate.SharedKeys.v18553, maskMove218), (EN.Certificate.SharedKeys.v26742,
       maskMove958)]⟩,
     ⟨(blockIndex 83), (blockIndex 105), mark83, mark105, template291, [
       (EN.Certificate.SharedKeys.v18526, maskMove218), (EN.Certificate.SharedKeys.v26740,
       maskMove958)]⟩] (by checked_rfl)

end Representatives11200

namespace Representatives11232


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 106), mark83, mark106, template291, [
      (EN.Certificate.SharedKeys.v18533, maskMove218), (EN.Certificate.SharedKeys.v26738,
      maskMove958)]⟩,
     ⟨(blockIndex 83), (blockIndex 107), mark83, mark107, template292, [
       (EN.Certificate.SharedKeys.v19337, maskMove220), (EN.Certificate.SharedKeys.v26852,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 108), mark83, mark108, template292, [
       (EN.Certificate.SharedKeys.v19344, maskMove220), (EN.Certificate.SharedKeys.v26861,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 109), mark83, mark109, template292, [
       (EN.Certificate.SharedKeys.v19350, maskMove220), (EN.Certificate.SharedKeys.v26869,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 110), mark83, mark110, template292, [
       (EN.Certificate.SharedKeys.v19344, maskMove221), (EN.Certificate.SharedKeys.v26842,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 111), mark83, mark111, template292, [
       (EN.Certificate.SharedKeys.v19352, maskMove220), (EN.Certificate.SharedKeys.v26876,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 112), mark83, mark112, template292, [
       (EN.Certificate.SharedKeys.v19340, maskMove222), (EN.Certificate.SharedKeys.v26871,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 113), mark83, mark113, template292, [
       (EN.Certificate.SharedKeys.v19352, maskMove221), (EN.Certificate.SharedKeys.v26874,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 114), mark83, mark114, template292, [
       (EN.Certificate.SharedKeys.v19347, maskMove222), (EN.Certificate.SharedKeys.v26872,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 115), mark83, mark115, template292, [
       (EN.Certificate.SharedKeys.v19347, maskMove223), (EN.Certificate.SharedKeys.v26870,
       maskMove960)]⟩,
     ⟨(blockIndex 83), (blockIndex 133), mark83, mark133, template295, [
       (EN.Certificate.SharedKeys.v22601, maskMove248), (EN.Certificate.SharedKeys.v30750,
       maskMove985)]⟩,
     ⟨(blockIndex 83), (blockIndex 135), mark83, mark135, template295, [
       (EN.Certificate.SharedKeys.v22605, maskMove248), (EN.Certificate.SharedKeys.v30756,
       maskMove985)]⟩,
     ⟨(blockIndex 83), (blockIndex 136), mark83, mark136, template295, [
       (EN.Certificate.SharedKeys.v22606, maskMove248), (EN.Certificate.SharedKeys.v30760,
       maskMove985)]⟩,
     ⟨(blockIndex 83), (blockIndex 137), mark83, mark137, template295, [
       (EN.Certificate.SharedKeys.v22584, maskMove248), (EN.Certificate.SharedKeys.v30758,
       maskMove985)]⟩,
     ⟨(blockIndex 83), (blockIndex 138), mark83, mark138, template295, [
       (EN.Certificate.SharedKeys.v22607, maskMove248), (EN.Certificate.SharedKeys.v30758,
       maskMove986)]⟩,
     ⟨(blockIndex 83), (blockIndex 141), mark83, mark141, template295, [
       (EN.Certificate.SharedKeys.v22591, maskMove248), (EN.Certificate.SharedKeys.v30757,
       maskMove985)]⟩,
     ⟨(blockIndex 83), (blockIndex 142), mark83, mark142, template296, [
       (EN.Certificate.SharedKeys.v23171, maskMove252), (EN.Certificate.SharedKeys.v30787,
       maskMove991)]⟩,
     ⟨(blockIndex 83), (blockIndex 144), mark83, mark144, template296, [
       (EN.Certificate.SharedKeys.v23177, maskMove252), (EN.Certificate.SharedKeys.v30796,
       maskMove991)]⟩,
     ⟨(blockIndex 83), (blockIndex 145), mark83, mark145, template296, [
       (EN.Certificate.SharedKeys.v23171, maskMove255), (EN.Certificate.SharedKeys.v30778,
       maskMove991)]⟩,
     ⟨(blockIndex 83), (blockIndex 146), mark83, mark146, template296, [
       (EN.Certificate.SharedKeys.v23179, maskMove252), (EN.Certificate.SharedKeys.v30802,
       maskMove991)]⟩,
     ⟨(blockIndex 83), (blockIndex 147), mark83, mark147, template296, [
       (EN.Certificate.SharedKeys.v23174, maskMove256), (EN.Certificate.SharedKeys.v30800,
       maskMove991)]⟩,
     ⟨(blockIndex 83), (blockIndex 148), mark83, mark148, template296, [
       (EN.Certificate.SharedKeys.v23179, maskMove253), (EN.Certificate.SharedKeys.v30798,
       maskMove991)]⟩,
     ⟨(blockIndex 83), (blockIndex 151), mark83, mark151, template296, [
       (EN.Certificate.SharedKeys.v23174, maskMove258), (EN.Certificate.SharedKeys.v30797,
       maskMove991)]⟩,
     ⟨(blockIndex 83), (blockIndex 152), mark83, mark152, template297, [
       (EN.Certificate.SharedKeys.v05835, maskMove16)]⟩,
     ⟨(blockIndex 83), (blockIndex 153), mark83, mark153, template298, [
       (EN.Certificate.SharedKeys.v21918, maskMove359), (EN.Certificate.SharedKeys.v31301,
       maskMove1112)]⟩,
     ⟨(blockIndex 83), (blockIndex 156), mark83, mark156, template297, [
       (EN.Certificate.SharedKeys.v05865, maskMove16)]⟩,
     ⟨(blockIndex 83), (blockIndex 157), mark83, mark157, template298, [
       (EN.Certificate.SharedKeys.v21916, maskMove359), (EN.Certificate.SharedKeys.v31306,
       maskMove1112)]⟩,
     ⟨(blockIndex 83), (blockIndex 158), mark83, mark158, template297, [
       (EN.Certificate.SharedKeys.v05875, maskMove16)]⟩,
     ⟨(blockIndex 83), (blockIndex 159), mark83, mark159, template298, [
       (EN.Certificate.SharedKeys.v21919, maskMove359), (EN.Certificate.SharedKeys.v31308,
       maskMove1112)]⟩,
     ⟨(blockIndex 83), (blockIndex 160), mark83, mark160, template297, [
       (EN.Certificate.SharedKeys.v05852, maskMove18)]⟩,
     ⟨(blockIndex 83), (blockIndex 161), mark83, mark161, template298, [
       (EN.Certificate.SharedKeys.v21906, maskMove359), (EN.Certificate.SharedKeys.v31304,
       maskMove1114)]⟩,
     ⟨(blockIndex 83), (blockIndex 164), mark83, mark164, template298, [
       (EN.Certificate.SharedKeys.v21917, maskMove359), (EN.Certificate.SharedKeys.v31297,
       maskMove1114)]⟩] (by checked_rfl)

end Representatives11232

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11264


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 165), mark83, mark165, template299, [
      (EN.Certificate.SharedKeys.v24282, maskMove363), (EN.Certificate.SharedKeys.v31333,
      maskMove1117)]⟩,
     ⟨(blockIndex 83), (blockIndex 167), mark83, mark167, template299, [
       (EN.Certificate.SharedKeys.v24281, maskMove363), (EN.Certificate.SharedKeys.v31338,
       maskMove1117)]⟩,
     ⟨(blockIndex 83), (blockIndex 168), mark83, mark168, template299, [
       (EN.Certificate.SharedKeys.v24283, maskMove363), (EN.Certificate.SharedKeys.v31314,
       maskMove1117)]⟩,
     ⟨(blockIndex 83), (blockIndex 169), mark83, mark169, template299, [
       (EN.Certificate.SharedKeys.v24285, maskMove363), (EN.Certificate.SharedKeys.v31341,
       maskMove1117)]⟩,
     ⟨(blockIndex 83), (blockIndex 170), mark83, mark170, template299, [
       (EN.Certificate.SharedKeys.v24271, maskMove363), (EN.Certificate.SharedKeys.v31339,
       maskMove1117)]⟩,
     ⟨(blockIndex 83), (blockIndex 172), mark83, mark172, template299, [
       (EN.Certificate.SharedKeys.v24284, maskMove363), (EN.Certificate.SharedKeys.v31327,
       maskMove1117)]⟩,
     ⟨(blockIndex 83), (blockIndex 173), mark83, mark173, template300, [
       (EN.Certificate.SharedKeys.v26009, maskMove378), (EN.Certificate.SharedKeys.v31393,
       maskMove1127)]⟩,
     ⟨(blockIndex 83), (blockIndex 174), mark83, mark174, template300, [
       (EN.Certificate.SharedKeys.v26022, maskMove378), (EN.Certificate.SharedKeys.v31399,
       maskMove1127)]⟩,
     ⟨(blockIndex 83), (blockIndex 175), mark83, mark175, template300, [
       (EN.Certificate.SharedKeys.v26021, maskMove378), (EN.Certificate.SharedKeys.v31403,
       maskMove1127)]⟩,
     ⟨(blockIndex 83), (blockIndex 176), mark83, mark176, template300, [
       (EN.Certificate.SharedKeys.v26018, maskMove378), (EN.Certificate.SharedKeys.v31405,
       maskMove1127)]⟩,
     ⟨(blockIndex 83), (blockIndex 177), mark83, mark177, template300, [
       (EN.Certificate.SharedKeys.v25988, maskMove378), (EN.Certificate.SharedKeys.v31396,
       maskMove1128)]⟩,
     ⟨(blockIndex 83), (blockIndex 178), mark83, mark178, template300, [
       (EN.Certificate.SharedKeys.v26014, maskMove378), (EN.Certificate.SharedKeys.v31380,
       maskMove1127)]⟩,
     ⟨(blockIndex 83), (blockIndex 179), mark83, mark179, template300, [
       (EN.Certificate.SharedKeys.v25996, maskMove378), (EN.Certificate.SharedKeys.v31401,
       maskMove1128)]⟩,
     ⟨(blockIndex 83), (blockIndex 180), mark83, mark180, template300, [
       (EN.Certificate.SharedKeys.v26023, maskMove378), (EN.Certificate.SharedKeys.v31389,
       maskMove1128)]⟩,
     ⟨(blockIndex 83), (blockIndex 181), mark83, mark181, template301, [
       (EN.Certificate.SharedKeys.v26754, maskMove380), (EN.Certificate.SharedKeys.v31447,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 182), mark83, mark182, template301, [
       (EN.Certificate.SharedKeys.v26759, maskMove380), (EN.Certificate.SharedKeys.v31453,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 183), mark83, mark183, template301, [
       (EN.Certificate.SharedKeys.v26763, maskMove380), (EN.Certificate.SharedKeys.v31458,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 184), mark83, mark184, template301, [
       (EN.Certificate.SharedKeys.v26748, maskMove380), (EN.Certificate.SharedKeys.v31413,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 185), mark83, mark185, template301, [
       (EN.Certificate.SharedKeys.v26766, maskMove380), (EN.Certificate.SharedKeys.v31462,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 186), mark83, mark186, template301, [
       (EN.Certificate.SharedKeys.v26724, maskMove380), (EN.Certificate.SharedKeys.v31459,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 187), mark83, mark187, template301, [
       (EN.Certificate.SharedKeys.v26764, maskMove380), (EN.Certificate.SharedKeys.v31423,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 188), mark83, mark188, template301, [
       (EN.Certificate.SharedKeys.v26733, maskMove380), (EN.Certificate.SharedKeys.v31460,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 189), mark83, mark189, template301, [
       (EN.Certificate.SharedKeys.v26765, maskMove380), (EN.Certificate.SharedKeys.v31440,
       maskMove1130)]⟩,
     ⟨(blockIndex 83), (blockIndex 207), mark83, mark207, template304, [
       (EN.Certificate.SharedKeys.v30315, maskMove426), (EN.Certificate.SharedKeys.v31532,
       maskMove1165)]⟩,
     ⟨(blockIndex 83), (blockIndex 209), mark83, mark209, template304, [
       (EN.Certificate.SharedKeys.v30320, maskMove426), (EN.Certificate.SharedKeys.v31537,
       maskMove1165)]⟩,
     ⟨(blockIndex 83), (blockIndex 210), mark83, mark210, template304, [
       (EN.Certificate.SharedKeys.v30322, maskMove426), (EN.Certificate.SharedKeys.v31539,
       maskMove1165)]⟩,
     ⟨(blockIndex 83), (blockIndex 211), mark83, mark211, template304, [
       (EN.Certificate.SharedKeys.v30307, maskMove426), (EN.Certificate.SharedKeys.v31535,
       maskMove1167)]⟩,
     ⟨(blockIndex 83), (blockIndex 212), mark83, mark212, template304, [
       (EN.Certificate.SharedKeys.v30318, maskMove428), (EN.Certificate.SharedKeys.v31521,
       maskMove1165)]⟩,
     ⟨(blockIndex 83), (blockIndex 215), mark83, mark215, template304, [
       (EN.Certificate.SharedKeys.v30321, maskMove426), (EN.Certificate.SharedKeys.v31528,
       maskMove1167)]⟩,
     ⟨(blockIndex 83), (blockIndex 216), mark83, mark216, template305, [
       (EN.Certificate.SharedKeys.v30767, maskMove432), (EN.Certificate.SharedKeys.v31576,
       maskMove1173)]⟩,
     ⟨(blockIndex 83), (blockIndex 218), mark83, mark218, template305, [
       (EN.Certificate.SharedKeys.v30772, maskMove432), (EN.Certificate.SharedKeys.v31581,
       maskMove1173)]⟩,
     ⟨(blockIndex 83), (blockIndex 219), mark83, mark219, template305, [
       (EN.Certificate.SharedKeys.v30763, maskMove432), (EN.Certificate.SharedKeys.v31546,
       maskMove1173)]⟩] (by checked_rfl)

end Representatives11264

namespace Representatives11296


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 220), mark83, mark220, template305, [
      (EN.Certificate.SharedKeys.v30774, maskMove432), (EN.Certificate.SharedKeys.v31584,
      maskMove1173)]⟩,
     ⟨(blockIndex 83), (blockIndex 221), mark83, mark221, template305, [
       (EN.Certificate.SharedKeys.v30754, maskMove432), (EN.Certificate.SharedKeys.v31582,
       maskMove1173)]⟩,
     ⟨(blockIndex 83), (blockIndex 222), mark83, mark222, template305, [
       (EN.Certificate.SharedKeys.v30770, maskMove434), (EN.Certificate.SharedKeys.v31556,
       maskMove1173)]⟩,
     ⟨(blockIndex 83), (blockIndex 225), mark83, mark225, template305, [
       (EN.Certificate.SharedKeys.v30773, maskMove432), (EN.Certificate.SharedKeys.v31570,
       maskMove1173)]⟩,
     ⟨(blockIndex 83), (blockIndex 226), mark83, mark226, template306, [
       (EN.Certificate.SharedKeys.v22348, maskMove529), (EN.Certificate.SharedKeys.v31344,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 228), mark83, mark228, template306, [
       (EN.Certificate.SharedKeys.v22346, maskMove529), (EN.Certificate.SharedKeys.v31346,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 229), mark83, mark229, template306, [
       (EN.Certificate.SharedKeys.v22349, maskMove529), (EN.Certificate.SharedKeys.v31347,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 230), mark83, mark230, template306, [
       (EN.Certificate.SharedKeys.v22330, maskMove529), (EN.Certificate.SharedKeys.v31336,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 232), mark83, mark232, template306, [
       (EN.Certificate.SharedKeys.v22337, maskMove529), (EN.Certificate.SharedKeys.v31316,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 233), mark83, mark233, template306, [
       (EN.Certificate.SharedKeys.v22347, maskMove529), (EN.Certificate.SharedKeys.v31323,
       maskMove1295)]⟩,
     ⟨(blockIndex 83), (blockIndex 234), mark83, mark234, template307, [
       (EN.Certificate.SharedKeys.v24355, maskMove534), (EN.Certificate.SharedKeys.v31367,
       maskMove1299)]⟩,
     ⟨(blockIndex 83), (blockIndex 236), mark83, mark236, template307, [
       (EN.Certificate.SharedKeys.v24358, maskMove534), (EN.Certificate.SharedKeys.v31372,
       maskMove1299)]⟩,
     ⟨(blockIndex 83), (blockIndex 237), mark83, mark237, template307, [
       (EN.Certificate.SharedKeys.v24350, maskMove534), (EN.Certificate.SharedKeys.v31354,
       maskMove1299)]⟩,
     ⟨(blockIndex 83), (blockIndex 238), mark83, mark238, template307, [
       (EN.Certificate.SharedKeys.v24360, maskMove534), (EN.Certificate.SharedKeys.v31374,
       maskMove1299)]⟩,
     ⟨(blockIndex 83), (blockIndex 239), mark83, mark239, template307, [
       (EN.Certificate.SharedKeys.v24339, maskMove534), (EN.Certificate.SharedKeys.v31370,
       maskMove1301)]⟩,
     ⟨(blockIndex 83), (blockIndex 241), mark83, mark241, template307, [
       (EN.Certificate.SharedKeys.v24330, maskMove534), (EN.Certificate.SharedKeys.v31356,
       maskMove1301)]⟩,
     ⟨(blockIndex 83), (blockIndex 242), mark83, mark242, template307, [
       (EN.Certificate.SharedKeys.v24359, maskMove534), (EN.Certificate.SharedKeys.v31363,
       maskMove1301)]⟩,
     ⟨(blockIndex 83), (blockIndex 243), mark83, mark243, template308, [
       (EN.Certificate.SharedKeys.v26196, maskMove546), (EN.Certificate.SharedKeys.v31465,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 244), mark83, mark244, template308, [
       (EN.Certificate.SharedKeys.v26202, maskMove546), (EN.Certificate.SharedKeys.v31468,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 245), mark83, mark245, template308, [
       (EN.Certificate.SharedKeys.v26201, maskMove546), (EN.Certificate.SharedKeys.v31470,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 246), mark83, mark246, template308, [
       (EN.Certificate.SharedKeys.v26204, maskMove546), (EN.Certificate.SharedKeys.v31471,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 247), mark83, mark247, template308, [
       (EN.Certificate.SharedKeys.v26166, maskMove546), (EN.Certificate.SharedKeys.v31450,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 248), mark83, mark248, template308, [
       (EN.Certificate.SharedKeys.v26203, maskMove546), (EN.Certificate.SharedKeys.v31426,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 249), mark83, mark249, template308, [
       (EN.Certificate.SharedKeys.v26183, maskMove546), (EN.Certificate.SharedKeys.v31456,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 250), mark83, mark250, template308, [
       (EN.Certificate.SharedKeys.v26175, maskMove546), (EN.Certificate.SharedKeys.v31416,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 251), mark83, mark251, template308, [
       (EN.Certificate.SharedKeys.v26205, maskMove546), (EN.Certificate.SharedKeys.v31435,
       maskMove1310)]⟩,
     ⟨(blockIndex 83), (blockIndex 252), mark83, mark252, template309, [
       (EN.Certificate.SharedKeys.v26886, maskMove548), (EN.Certificate.SharedKeys.v31502,
       maskMove1312)]⟩,
     ⟨(blockIndex 83), (blockIndex 253), mark83, mark253, template309, [
       (EN.Certificate.SharedKeys.v26891, maskMove548), (EN.Certificate.SharedKeys.v31508,
       maskMove1312)]⟩,
     ⟨(blockIndex 83), (blockIndex 254), mark83, mark254, template309, [
       (EN.Certificate.SharedKeys.v26895, maskMove548), (EN.Certificate.SharedKeys.v31512,
       maskMove1312)]⟩,
     ⟨(blockIndex 83), (blockIndex 255), mark83, mark255, template309, [
       (EN.Certificate.SharedKeys.v26880, maskMove548), (EN.Certificate.SharedKeys.v31480,
       maskMove1312)]⟩,
     ⟨(blockIndex 83), (blockIndex 256), mark83, mark256, template309, [
       (EN.Certificate.SharedKeys.v26898, maskMove548), (EN.Certificate.SharedKeys.v31514,
       maskMove1312)]⟩,
     ⟨(blockIndex 83), (blockIndex 257), mark83, mark257, template309, [
       (EN.Certificate.SharedKeys.v26856, maskMove548), (EN.Certificate.SharedKeys.v31505,
       maskMove1313)]⟩] (by checked_rfl)

end Representatives11296

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11328


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 258), mark83, mark258, template309, [
      (EN.Certificate.SharedKeys.v26896, maskMove548), (EN.Certificate.SharedKeys.v31489,
      maskMove1312)]⟩,
     ⟨(blockIndex 83), (blockIndex 259), mark83, mark259, template309, [
       (EN.Certificate.SharedKeys.v26865, maskMove548), (EN.Certificate.SharedKeys.v31510,
       maskMove1313)]⟩,
     ⟨(blockIndex 83), (blockIndex 260), mark83, mark260, template309, [
       (EN.Certificate.SharedKeys.v26846, maskMove548), (EN.Certificate.SharedKeys.v31483,
       maskMove1313)]⟩,
     ⟨(blockIndex 83), (blockIndex 261), mark83, mark261, template309, [
       (EN.Certificate.SharedKeys.v26897, maskMove548), (EN.Certificate.SharedKeys.v31498,
       maskMove1313)]⟩,
     ⟨(blockIndex 83), (blockIndex 281), mark83, mark281, template312, [
       (EN.Certificate.SharedKeys.v30361, maskMove592), (EN.Certificate.SharedKeys.v31587,
       maskMove1362)]⟩,
     ⟨(blockIndex 83), (blockIndex 283), mark83, mark283, template312, [
       (EN.Certificate.SharedKeys.v30363, maskMove592), (EN.Certificate.SharedKeys.v31589,
       maskMove1362)]⟩,
     ⟨(blockIndex 83), (blockIndex 284), mark83, mark284, template312, [
       (EN.Certificate.SharedKeys.v30364, maskMove592), (EN.Certificate.SharedKeys.v31590,
       maskMove1362)]⟩,
     ⟨(blockIndex 83), (blockIndex 285), mark83, mark285, template312, [
       (EN.Certificate.SharedKeys.v30340, maskMove592), (EN.Certificate.SharedKeys.v31579,
       maskMove1362)]⟩,
     ⟨(blockIndex 83), (blockIndex 286), mark83, mark286, template312, [
       (EN.Certificate.SharedKeys.v30353, maskMove592), (EN.Certificate.SharedKeys.v31559,
       maskMove1362)]⟩,
     ⟨(blockIndex 83), (blockIndex 289), mark83, mark289, template312, [
       (EN.Certificate.SharedKeys.v30330, maskMove592), (EN.Certificate.SharedKeys.v31548,
       maskMove1362)]⟩,
     ⟨(blockIndex 83), (blockIndex 290), mark83, mark290, template312, [
       (EN.Certificate.SharedKeys.v30357, maskMove592), (EN.Certificate.SharedKeys.v31566,
       maskMove1362)]⟩,
     ⟨(blockIndex 83), (blockIndex 291), mark83, mark291, template313, [
       (EN.Certificate.SharedKeys.v30822, maskMove597), (EN.Certificate.SharedKeys.v31618,
       maskMove1366)]⟩,
     ⟨(blockIndex 83), (blockIndex 293), mark83, mark293, template313, [
       (EN.Certificate.SharedKeys.v30824, maskMove597), (EN.Certificate.SharedKeys.v31623,
       maskMove1366)]⟩,
     ⟨(blockIndex 83), (blockIndex 294), mark83, mark294, template313, [
       (EN.Certificate.SharedKeys.v30807, maskMove597), (EN.Certificate.SharedKeys.v31598,
       maskMove1366)]⟩,
     ⟨(blockIndex 83), (blockIndex 295), mark83, mark295, template313, [
       (EN.Certificate.SharedKeys.v30825, maskMove597), (EN.Certificate.SharedKeys.v31625,
       maskMove1366)]⟩,
     ⟨(blockIndex 83), (blockIndex 296), mark83, mark296, template313, [
       (EN.Certificate.SharedKeys.v30794, maskMove597), (EN.Certificate.SharedKeys.v31621,
       maskMove1368)]⟩,
     ⟨(blockIndex 83), (blockIndex 297), mark83, mark297, template313, [
       (EN.Certificate.SharedKeys.v30814, maskMove597), (EN.Certificate.SharedKeys.v31607,
       maskMove1366)]⟩,
     ⟨(blockIndex 83), (blockIndex 300), mark83, mark300, template313, [
       (EN.Certificate.SharedKeys.v30783, maskMove597), (EN.Certificate.SharedKeys.v31600,
       maskMove1368)]⟩,
     ⟨(blockIndex 83), (blockIndex 301), mark83, mark301, template313, [
       (EN.Certificate.SharedKeys.v30818, maskMove597), (EN.Certificate.SharedKeys.v31614,
       maskMove1368)]⟩,
     ⟨(blockIndex 84), (blockIndex 84), mark84, mark84, template262, [
       (EN.Certificate.SharedKeys.v02207, maskMove0)]⟩,
     ⟨(blockIndex 84), (blockIndex 85), mark84, mark85, template263, [
       (EN.Certificate.SharedKeys.v05883, maskMove16)]⟩,
     ⟨(blockIndex 84), (blockIndex 86), mark84, mark86, template262, [
       (EN.Certificate.SharedKeys.v02223, maskMove0)]⟩,
     ⟨(blockIndex 84), (blockIndex 87), mark84, mark87, template263, [
       (EN.Certificate.SharedKeys.v05863, maskMove18)]⟩,
     ⟨(blockIndex 84), (blockIndex 90), mark84, mark90, template263, [
       (EN.Certificate.SharedKeys.v05879, maskMove18)]⟩,
     ⟨(blockIndex 84), (blockIndex 91), mark84, mark91, template264, [
       (EN.Certificate.SharedKeys.v06708, maskMove20)]⟩,
     ⟨(blockIndex 84), (blockIndex 93), mark84, mark93, template264, [
       (EN.Certificate.SharedKeys.v06764, maskMove20)]⟩,
     ⟨(blockIndex 84), (blockIndex 94), mark84, mark94, template264, [
       (EN.Certificate.SharedKeys.v06739, maskMove20)]⟩,
     ⟨(blockIndex 84), (blockIndex 95), mark84, mark95, template264, [
       (EN.Certificate.SharedKeys.v06809, maskMove20)]⟩,
     ⟨(blockIndex 84), (blockIndex 96), mark84, mark96, template264, [
       (EN.Certificate.SharedKeys.v06791, maskMove20)]⟩,
     ⟨(blockIndex 84), (blockIndex 98), mark84, mark98, template264, [
       (EN.Certificate.SharedKeys.v06803, maskMove20)]⟩,
     ⟨(blockIndex 84), (blockIndex 99), mark84, mark99, template265, [
       (EN.Certificate.SharedKeys.v08688, maskMove22)]⟩,
     ⟨(blockIndex 84), (blockIndex 100), mark84, mark100, template265, [
       (EN.Certificate.SharedKeys.v08737, maskMove22)]⟩] (by checked_rfl)

end Representatives11328

namespace Representatives11360


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 101), mark84, mark101, template265, [
      (EN.Certificate.SharedKeys.v08779, maskMove22)]⟩,
     ⟨(blockIndex 84), (blockIndex 102), mark84, mark102, template265, [
       (EN.Certificate.SharedKeys.v08842, maskMove22)]⟩,
     ⟨(blockIndex 84), (blockIndex 103), mark84, mark103, template265, [
       (EN.Certificate.SharedKeys.v08814, maskMove22)]⟩,
     ⟨(blockIndex 84), (blockIndex 104), mark84, mark104, template265, [
       (EN.Certificate.SharedKeys.v08849, maskMove22)]⟩,
     ⟨(blockIndex 84), (blockIndex 105), mark84, mark105, template265, [
       (EN.Certificate.SharedKeys.v08856, maskMove22)]⟩,
     ⟨(blockIndex 84), (blockIndex 106), mark84, mark106, template265, [
       (EN.Certificate.SharedKeys.v08863, maskMove22)]⟩,
     ⟨(blockIndex 84), (blockIndex 107), mark84, mark107, template266, [
       (EN.Certificate.SharedKeys.v09207, maskMove23)]⟩,
     ⟨(blockIndex 84), (blockIndex 108), mark84, mark108, template266, [
       (EN.Certificate.SharedKeys.v09248, maskMove23)]⟩,
     ⟨(blockIndex 84), (blockIndex 109), mark84, mark109, template266, [
       (EN.Certificate.SharedKeys.v09288, maskMove23)]⟩,
     ⟨(blockIndex 84), (blockIndex 110), mark84, mark110, template266, [
       (EN.Certificate.SharedKeys.v09255, maskMove24)]⟩,
     ⟨(blockIndex 84), (blockIndex 111), mark84, mark111, template266, [
       (EN.Certificate.SharedKeys.v09322, maskMove23)]⟩,
     ⟨(blockIndex 84), (blockIndex 112), mark84, mark112, template266, [
       (EN.Certificate.SharedKeys.v09308, maskMove23)]⟩,
     ⟨(blockIndex 84), (blockIndex 113), mark84, mark113, template266, [
       (EN.Certificate.SharedKeys.v09328, maskMove23)]⟩,
     ⟨(blockIndex 84), (blockIndex 114), mark84, mark114, template266, [
       (EN.Certificate.SharedKeys.v09335, maskMove23)]⟩,
     ⟨(blockIndex 84), (blockIndex 115), mark84, mark115, template266, [
       (EN.Certificate.SharedKeys.v09342, maskMove23)]⟩,
     ⟨(blockIndex 84), (blockIndex 133), mark84, mark133, template269, [
       (EN.Certificate.SharedKeys.v12038, maskMove29)]⟩,
     ⟨(blockIndex 84), (blockIndex 135), mark84, mark135, template269, [
       (EN.Certificate.SharedKeys.v12069, maskMove29)]⟩,
     ⟨(blockIndex 84), (blockIndex 136), mark84, mark136, template269, [
       (EN.Certificate.SharedKeys.v12086, maskMove29)]⟩,
     ⟨(blockIndex 84), (blockIndex 137), mark84, mark137, template269, [
       (EN.Certificate.SharedKeys.v12092, maskMove28)]⟩,
     ⟨(blockIndex 84), (blockIndex 138), mark84, mark138, template269, [
       (EN.Certificate.SharedKeys.v12091, maskMove29)]⟩,
     ⟨(blockIndex 84), (blockIndex 141), mark84, mark141, template269, [
       (EN.Certificate.SharedKeys.v12098, maskMove29)]⟩,
     ⟨(blockIndex 84), (blockIndex 142), mark84, mark142, template270, [
       (EN.Certificate.SharedKeys.v12157, maskMove32)]⟩,
     ⟨(blockIndex 84), (blockIndex 144), mark84, mark144, template270, [
       (EN.Certificate.SharedKeys.v12188, maskMove32)]⟩,
     ⟨(blockIndex 84), (blockIndex 145), mark84, mark145, template270, [
       (EN.Certificate.SharedKeys.v12170, maskMove35)]⟩,
     ⟨(blockIndex 84), (blockIndex 146), mark84, mark146, template270, [
       (EN.Certificate.SharedKeys.v12200, maskMove32)]⟩,
     ⟨(blockIndex 84), (blockIndex 147), mark84, mark147, template270, [
       (EN.Certificate.SharedKeys.v12212, maskMove32)]⟩,
     ⟨(blockIndex 84), (blockIndex 148), mark84, mark148, template270, [
       (EN.Certificate.SharedKeys.v12206, maskMove32)]⟩,
     ⟨(blockIndex 84), (blockIndex 151), mark84, mark151, template270, [
       (EN.Certificate.SharedKeys.v12219, maskMove32)]⟩,
     ⟨(blockIndex 84), (blockIndex 152), mark84, mark152, template271, [
       (EN.Certificate.SharedKeys.v02090, maskMove0)]⟩,
     ⟨(blockIndex 84), (blockIndex 153), mark84, mark153, template272, [
       (EN.Certificate.SharedKeys.v08604, maskMove38)]⟩,
     ⟨(blockIndex 84), (blockIndex 156), mark84, mark156, template271, [
       (EN.Certificate.SharedKeys.v02169, maskMove0)]⟩,
     ⟨(blockIndex 84), (blockIndex 157), mark84, mark157, template272, [
       (EN.Certificate.SharedKeys.v08552, maskMove38)]⟩] (by checked_rfl)

end Representatives11360

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11392


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 158), mark84, mark158, template271, [
      (EN.Certificate.SharedKeys.v02206, maskMove0)]⟩,
     ⟨(blockIndex 84), (blockIndex 159), mark84, mark159, template272, [
       (EN.Certificate.SharedKeys.v08598, maskMove38)]⟩,
     ⟨(blockIndex 84), (blockIndex 160), mark84, mark160, template271, [
       (EN.Certificate.SharedKeys.v02222, maskMove0)]⟩,
     ⟨(blockIndex 84), (blockIndex 161), mark84, mark161, template272, [
       (EN.Certificate.SharedKeys.v08611, maskMove38)]⟩,
     ⟨(blockIndex 84), (blockIndex 164), mark84, mark164, template272, [
       (EN.Certificate.SharedKeys.v08578, maskMove38)]⟩,
     ⟨(blockIndex 84), (blockIndex 165), mark84, mark165, template273, [
       (EN.Certificate.SharedKeys.v12391, maskMove40)]⟩,
     ⟨(blockIndex 84), (blockIndex 167), mark84, mark167, template273, [
       (EN.Certificate.SharedKeys.v12361, maskMove40)]⟩,
     ⟨(blockIndex 84), (blockIndex 168), mark84, mark168, template273, [
       (EN.Certificate.SharedKeys.v12361, maskMove41)]⟩,
     ⟨(blockIndex 84), (blockIndex 169), mark84, mark169, template273, [
       (EN.Certificate.SharedKeys.v12425, maskMove40)]⟩,
     ⟨(blockIndex 84), (blockIndex 170), mark84, mark170, template273, [
       (EN.Certificate.SharedKeys.v12430, maskMove40)]⟩,
     ⟨(blockIndex 84), (blockIndex 172), mark84, mark172, template273, [
       (EN.Certificate.SharedKeys.v12414, maskMove40)]⟩,
     ⟨(blockIndex 84), (blockIndex 173), mark84, mark173, template274, [
       (EN.Certificate.SharedKeys.v09807, maskMove44)]⟩,
     ⟨(blockIndex 84), (blockIndex 174), mark84, mark174, template274, [
       (EN.Certificate.SharedKeys.v09828, maskMove44)]⟩,
     ⟨(blockIndex 84), (blockIndex 175), mark84, mark175, template274, [
       (EN.Certificate.SharedKeys.v09842, maskMove44)]⟩,
     ⟨(blockIndex 84), (blockIndex 176), mark84, mark176, template274, [
       (EN.Certificate.SharedKeys.v09800, maskMove44)]⟩,
     ⟨(blockIndex 84), (blockIndex 177), mark84, mark177, template274, [
       (EN.Certificate.SharedKeys.v09821, maskMove44)]⟩,
     ⟨(blockIndex 84), (blockIndex 178), mark84, mark178, template274, [
       (EN.Certificate.SharedKeys.v09814, maskMove44)]⟩,
     ⟨(blockIndex 84), (blockIndex 179), mark84, mark179, template274, [
       (EN.Certificate.SharedKeys.v09835, maskMove44)]⟩,
     ⟨(blockIndex 84), (blockIndex 180), mark84, mark180, template274, [
       (EN.Certificate.SharedKeys.v09849, maskMove44)]⟩,
     ⟨(blockIndex 84), (blockIndex 181), mark84, mark181, template275, [
       (EN.Certificate.SharedKeys.v12594, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 182), mark84, mark182, template275, [
       (EN.Certificate.SharedKeys.v12615, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 183), mark84, mark183, template275, [
       (EN.Certificate.SharedKeys.v12633, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 184), mark84, mark184, template275, [
       (EN.Certificate.SharedKeys.v12629, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 185), mark84, mark185, template275, [
       (EN.Certificate.SharedKeys.v12587, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 186), mark84, mark186, template275, [
       (EN.Certificate.SharedKeys.v12608, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 187), mark84, mark187, template275, [
       (EN.Certificate.SharedKeys.v12601, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 188), mark84, mark188, template275, [
       (EN.Certificate.SharedKeys.v12622, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 189), mark84, mark189, template275, [
       (EN.Certificate.SharedKeys.v12640, maskMove46)]⟩,
     ⟨(blockIndex 84), (blockIndex 207), mark84, mark207, template278, [
       (EN.Certificate.SharedKeys.v10977, maskMove50)]⟩,
     ⟨(blockIndex 84), (blockIndex 209), mark84, mark209, template278, [
       (EN.Certificate.SharedKeys.v10990, maskMove50)]⟩,
     ⟨(blockIndex 84), (blockIndex 210), mark84, mark210, template278, [
       (EN.Certificate.SharedKeys.v10972, maskMove50)]⟩,
     ⟨(blockIndex 84), (blockIndex 211), mark84, mark211, template278, [
       (EN.Certificate.SharedKeys.v10984, maskMove50)]⟩] (by checked_rfl)

end Representatives11392

namespace Representatives11424


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 212), mark84, mark212, template278, [
      (EN.Certificate.SharedKeys.v10977, maskMove52)]⟩,
     ⟨(blockIndex 84), (blockIndex 215), mark84, mark215, template278, [
       (EN.Certificate.SharedKeys.v10990, maskMove52)]⟩,
     ⟨(blockIndex 84), (blockIndex 216), mark84, mark216, template279, [
       (EN.Certificate.SharedKeys.v13395, maskMove58)]⟩,
     ⟨(blockIndex 84), (blockIndex 218), mark84, mark218, template279, [
       (EN.Certificate.SharedKeys.v13411, maskMove58)]⟩,
     ⟨(blockIndex 84), (blockIndex 219), mark84, mark219, template279, [
       (EN.Certificate.SharedKeys.v13408, maskMove58)]⟩,
     ⟨(blockIndex 84), (blockIndex 220), mark84, mark220, template279, [
       (EN.Certificate.SharedKeys.v13390, maskMove58)]⟩,
     ⟨(blockIndex 84), (blockIndex 221), mark84, mark221, template279, [
       (EN.Certificate.SharedKeys.v13402, maskMove58)]⟩,
     ⟨(blockIndex 84), (blockIndex 222), mark84, mark222, template279, [
       (EN.Certificate.SharedKeys.v13395, maskMove60)]⟩,
     ⟨(blockIndex 84), (blockIndex 225), mark84, mark225, template279, [
       (EN.Certificate.SharedKeys.v13411, maskMove60)]⟩,
     ⟨(blockIndex 84), (blockIndex 226), mark84, mark226, template280, [
       (EN.Certificate.SharedKeys.v12793, maskMove62)]⟩,
     ⟨(blockIndex 84), (blockIndex 228), mark84, mark228, template280, [
       (EN.Certificate.SharedKeys.v12815, maskMove62)]⟩,
     ⟨(blockIndex 84), (blockIndex 229), mark84, mark229, template280, [
       (EN.Certificate.SharedKeys.v12829, maskMove62)]⟩,
     ⟨(blockIndex 84), (blockIndex 230), mark84, mark230, template280, [
       (EN.Certificate.SharedKeys.v12795, maskMove64)]⟩,
     ⟨(blockIndex 84), (blockIndex 232), mark84, mark232, template280, [
       (EN.Certificate.SharedKeys.v12817, maskMove64)]⟩,
     ⟨(blockIndex 84), (blockIndex 233), mark84, mark233, template280, [
       (EN.Certificate.SharedKeys.v12825, maskMove62)]⟩,
     ⟨(blockIndex 84), (blockIndex 234), mark84, mark234, template281, [
       (EN.Certificate.SharedKeys.v12926, maskMove66)]⟩,
     ⟨(blockIndex 84), (blockIndex 236), mark84, mark236, template281, [
       (EN.Certificate.SharedKeys.v12957, maskMove66)]⟩,
     ⟨(blockIndex 84), (blockIndex 237), mark84, mark237, template281, [
       (EN.Certificate.SharedKeys.v12871, maskMove66)]⟩,
     ⟨(blockIndex 84), (blockIndex 238), mark84, mark238, template281, [
       (EN.Certificate.SharedKeys.v13027, maskMove66)]⟩,
     ⟨(blockIndex 84), (blockIndex 239), mark84, mark239, template281, [
       (EN.Certificate.SharedKeys.v13021, maskMove66)]⟩,
     ⟨(blockIndex 84), (blockIndex 241), mark84, mark241, template281, [
       (EN.Certificate.SharedKeys.v12982, maskMove66)]⟩,
     ⟨(blockIndex 84), (blockIndex 242), mark84, mark242, template281, [
       (EN.Certificate.SharedKeys.v13001, maskMove66)]⟩,
     ⟨(blockIndex 84), (blockIndex 243), mark84, mark243, template282, [
       (EN.Certificate.SharedKeys.v13508, maskMove68)]⟩,
     ⟨(blockIndex 84), (blockIndex 244), mark84, mark244, template282, [
       (EN.Certificate.SharedKeys.v13555, maskMove68)]⟩,
     ⟨(blockIndex 84), (blockIndex 245), mark84, mark245, template282, [
       (EN.Certificate.SharedKeys.v13588, maskMove68)]⟩,
     ⟨(blockIndex 84), (blockIndex 246), mark84, mark246, template282, [
       (EN.Certificate.SharedKeys.v13601, maskMove69)]⟩,
     ⟨(blockIndex 84), (blockIndex 247), mark84, mark247, template282, [
       (EN.Certificate.SharedKeys.v13608, maskMove69)]⟩,
     ⟨(blockIndex 84), (blockIndex 248), mark84, mark248, template282, [
       (EN.Certificate.SharedKeys.v13500, maskMove69)]⟩,
     ⟨(blockIndex 84), (blockIndex 249), mark84, mark249, template282, [
       (EN.Certificate.SharedKeys.v13613, maskMove69)]⟩,
     ⟨(blockIndex 84), (blockIndex 250), mark84, mark250, template282, [
       (EN.Certificate.SharedKeys.v13547, maskMove69)]⟩,
     ⟨(blockIndex 84), (blockIndex 251), mark84, mark251, template282, [
       (EN.Certificate.SharedKeys.v13580, maskMove69)]⟩,
     ⟨(blockIndex 84), (blockIndex 252), mark84, mark252, template283, [
       (EN.Certificate.SharedKeys.v13711, maskMove70)]⟩] (by checked_rfl)

end Representatives11424

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11456


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 84), (blockIndex 253), mark84, mark253, template283, [
      (EN.Certificate.SharedKeys.v13758, maskMove70)]⟩,
     ⟨(blockIndex 84), (blockIndex 254), mark84, mark254, template283, [
       (EN.Certificate.SharedKeys.v13791, maskMove70)]⟩,
     ⟨(blockIndex 84), (blockIndex 255), mark84, mark255, template283, [
       (EN.Certificate.SharedKeys.v13651, maskMove71)]⟩,
     ⟨(blockIndex 84), (blockIndex 256), mark84, mark256, template283, [
       (EN.Certificate.SharedKeys.v13804, maskMove71)]⟩,
     ⟨(blockIndex 84), (blockIndex 257), mark84, mark257, template283, [
       (EN.Certificate.SharedKeys.v13811, maskMove71)]⟩,
     ⟨(blockIndex 84), (blockIndex 258), mark84, mark258, template283, [
       (EN.Certificate.SharedKeys.v13703, maskMove71)]⟩,
     ⟨(blockIndex 84), (blockIndex 259), mark84, mark259, template283, [
       (EN.Certificate.SharedKeys.v13816, maskMove71)]⟩,
     ⟨(blockIndex 84), (blockIndex 260), mark84, mark260, template283, [
       (EN.Certificate.SharedKeys.v13750, maskMove71)]⟩,
     ⟨(blockIndex 84), (blockIndex 261), mark84, mark261, template283, [
       (EN.Certificate.SharedKeys.v13783, maskMove71)]⟩,
     ⟨(blockIndex 84), (blockIndex 281), mark84, mark281, template286, [
       (EN.Certificate.SharedKeys.v13987, maskMove76)]⟩,
     ⟨(blockIndex 84), (blockIndex 283), mark84, mark283, template286, [
       (EN.Certificate.SharedKeys.v14014, maskMove76)]⟩,
     ⟨(blockIndex 84), (blockIndex 284), mark84, mark284, template286, [
       (EN.Certificate.SharedKeys.v14027, maskMove76)]⟩,
     ⟨(blockIndex 84), (blockIndex 285), mark84, mark285, template286, [
       (EN.Certificate.SharedKeys.v14033, maskMove76)]⟩,
     ⟨(blockIndex 84), (blockIndex 286), mark84, mark286, template286, [
       (EN.Certificate.SharedKeys.v13876, maskMove76)]⟩,
     ⟨(blockIndex 84), (blockIndex 289), mark84, mark289, template286, [
       (EN.Certificate.SharedKeys.v13922, maskMove76)]⟩,
     ⟨(blockIndex 84), (blockIndex 290), mark84, mark290, template286, [
       (EN.Certificate.SharedKeys.v13954, maskMove76)]⟩,
     ⟨(blockIndex 84), (blockIndex 291), mark84, mark291, template287, [
       (EN.Certificate.SharedKeys.v14263, maskMove78)]⟩,
     ⟨(blockIndex 84), (blockIndex 293), mark84, mark293, template287, [
       (EN.Certificate.SharedKeys.v14290, maskMove78)]⟩,
     ⟨(blockIndex 84), (blockIndex 294), mark84, mark294, template287, [
       (EN.Certificate.SharedKeys.v14091, maskMove78)]⟩,
     ⟨(blockIndex 84), (blockIndex 295), mark84, mark295, template287, [
       (EN.Certificate.SharedKeys.v14303, maskMove78)]⟩,
     ⟨(blockIndex 84), (blockIndex 296), mark84, mark296, template287, [
       (EN.Certificate.SharedKeys.v14309, maskMove78)]⟩,
     ⟨(blockIndex 84), (blockIndex 297), mark84, mark297, template287, [
       (EN.Certificate.SharedKeys.v14152, maskMove78)]⟩,
     ⟨(blockIndex 84), (blockIndex 300), mark84, mark300, template287, [
       (EN.Certificate.SharedKeys.v14198, maskMove78)]⟩,
     ⟨(blockIndex 84), (blockIndex 301), mark84, mark301, template287, [
       (EN.Certificate.SharedKeys.v14230, maskMove78)]⟩,
     ⟨(blockIndex 85), (blockIndex 85), mark85, mark85, template288, [
       (EN.Certificate.SharedKeys.v16484, maskMove210), (EN.Certificate.SharedKeys.v24292,
       maskMove950)]⟩,
     ⟨(blockIndex 85), (blockIndex 86), mark85, mark86, template289, [
       (EN.Certificate.SharedKeys.v05863, maskMove18)]⟩,
     ⟨(blockIndex 85), (blockIndex 87), mark85, mark87, template288, [
       (EN.Certificate.SharedKeys.v16472, maskMove210), (EN.Certificate.SharedKeys.v24289,
       maskMove950)]⟩,
     ⟨(blockIndex 85), (blockIndex 90), mark85, mark90, template288, [
       (EN.Certificate.SharedKeys.v16477, maskMove211), (EN.Certificate.SharedKeys.v24285,
       maskMove951)]⟩,
     ⟨(blockIndex 85), (blockIndex 91), mark85, mark91, template290, [
       (EN.Certificate.SharedKeys.v17244, maskMove213), (EN.Certificate.SharedKeys.v24341,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 93), mark85, mark93, template290, [
       (EN.Certificate.SharedKeys.v17252, maskMove213), (EN.Certificate.SharedKeys.v24347,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 94), mark85, mark94, template290, [
       (EN.Certificate.SharedKeys.v17249, maskMove213), (EN.Certificate.SharedKeys.v24332,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 95), mark85, mark95, template290, [
       (EN.Certificate.SharedKeys.v17253, maskMove213), (EN.Certificate.SharedKeys.v24363,
       maskMove952)]⟩] (by checked_rfl)

end Representatives11456

namespace Representatives11488


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 96), mark85, mark96, template290, [
      (EN.Certificate.SharedKeys.v17244, maskMove215), (EN.Certificate.SharedKeys.v24357,
      maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 98), mark85, mark98, template290, [
       (EN.Certificate.SharedKeys.v17249, maskMove215), (EN.Certificate.SharedKeys.v24352,
       maskMove952)]⟩,
     ⟨(blockIndex 85), (blockIndex 99), mark85, mark99, template291, [
       (EN.Certificate.SharedKeys.v18545, maskMove218), (EN.Certificate.SharedKeys.v26727,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 100), mark85, mark100, template291, [
       (EN.Certificate.SharedKeys.v18549, maskMove218), (EN.Certificate.SharedKeys.v26736,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 101), mark85, mark101, template291, [
       (EN.Certificate.SharedKeys.v18552, maskMove218), (EN.Certificate.SharedKeys.v26744,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 102), mark85, mark102, template291, [
       (EN.Certificate.SharedKeys.v18554, maskMove218), (EN.Certificate.SharedKeys.v26772,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 103), mark85, mark103, template291, [
       (EN.Certificate.SharedKeys.v18519, maskMove218), (EN.Certificate.SharedKeys.v26757,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 104), mark85, mark104, template291, [
       (EN.Certificate.SharedKeys.v18555, maskMove218), (EN.Certificate.SharedKeys.v26769,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 105), mark85, mark105, template291, [
       (EN.Certificate.SharedKeys.v18527, maskMove218), (EN.Certificate.SharedKeys.v26762,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 106), mark85, mark106, template291, [
       (EN.Certificate.SharedKeys.v18534, maskMove218), (EN.Certificate.SharedKeys.v26751,
       maskMove958)]⟩,
     ⟨(blockIndex 85), (blockIndex 107), mark85, mark107, template292, [
       (EN.Certificate.SharedKeys.v19341, maskMove220), (EN.Certificate.SharedKeys.v26859,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 108), mark85, mark108, template292, [
       (EN.Certificate.SharedKeys.v19348, maskMove220), (EN.Certificate.SharedKeys.v26868,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 109), mark85, mark109, template292, [
       (EN.Certificate.SharedKeys.v19352, maskMove220), (EN.Certificate.SharedKeys.v26876,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 110), mark85, mark110, template292, [
       (EN.Certificate.SharedKeys.v19349, maskMove221), (EN.Certificate.SharedKeys.v26849,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 111), mark85, mark111, template292, [
       (EN.Certificate.SharedKeys.v19353, maskMove220), (EN.Certificate.SharedKeys.v26904,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 112), mark85, mark112, template292, [
       (EN.Certificate.SharedKeys.v19341, maskMove222), (EN.Certificate.SharedKeys.v26889,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 113), mark85, mark113, template292, [
       (EN.Certificate.SharedKeys.v19354, maskMove220), (EN.Certificate.SharedKeys.v26901,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 114), mark85, mark114, template292, [
       (EN.Certificate.SharedKeys.v19348, maskMove222), (EN.Certificate.SharedKeys.v26894,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 115), mark85, mark115, template292, [
       (EN.Certificate.SharedKeys.v19349, maskMove223), (EN.Certificate.SharedKeys.v26883,
       maskMove960)]⟩,
     ⟨(blockIndex 85), (blockIndex 133), mark85, mark133, template295, [
       (EN.Certificate.SharedKeys.v22602, maskMove248), (EN.Certificate.SharedKeys.v30755,
       maskMove985)]⟩,
     ⟨(blockIndex 85), (blockIndex 135), mark85, mark135, template295, [
       (EN.Certificate.SharedKeys.v22606, maskMove248), (EN.Certificate.SharedKeys.v30760,
       maskMove985)]⟩,
     ⟨(blockIndex 85), (blockIndex 136), mark85, mark136, template295, [
       (EN.Certificate.SharedKeys.v22608, maskMove248), (EN.Certificate.SharedKeys.v30775,
       maskMove985)]⟩,
     ⟨(blockIndex 85), (blockIndex 137), mark85, mark137, template295, [
       (EN.Certificate.SharedKeys.v22585, maskMove248), (EN.Certificate.SharedKeys.v30771,
       maskMove985)]⟩,
     ⟨(blockIndex 85), (blockIndex 138), mark85, mark138, template295, [
       (EN.Certificate.SharedKeys.v22609, maskMove248), (EN.Certificate.SharedKeys.v30771,
       maskMove986)]⟩,
     ⟨(blockIndex 85), (blockIndex 141), mark85, mark141, template295, [
       (EN.Certificate.SharedKeys.v22592, maskMove248), (EN.Certificate.SharedKeys.v30764,
       maskMove985)]⟩,
     ⟨(blockIndex 85), (blockIndex 142), mark85, mark142, template296, [
       (EN.Certificate.SharedKeys.v23175, maskMove252), (EN.Certificate.SharedKeys.v30795,
       maskMove991)]⟩,
     ⟨(blockIndex 85), (blockIndex 144), mark85, mark144, template296, [
       (EN.Certificate.SharedKeys.v23179, maskMove252), (EN.Certificate.SharedKeys.v30802,
       maskMove991)]⟩,
     ⟨(blockIndex 85), (blockIndex 145), mark85, mark145, template296, [
       (EN.Certificate.SharedKeys.v23176, maskMove255), (EN.Certificate.SharedKeys.v30784,
       maskMove991)]⟩,
     ⟨(blockIndex 85), (blockIndex 146), mark85, mark146, template296, [
       (EN.Certificate.SharedKeys.v23180, maskMove252), (EN.Certificate.SharedKeys.v30826,
       maskMove991)]⟩,
     ⟨(blockIndex 85), (blockIndex 147), mark85, mark147, template296, [
       (EN.Certificate.SharedKeys.v23175, maskMove256), (EN.Certificate.SharedKeys.v30823,
       maskMove991)]⟩,
     ⟨(blockIndex 85), (blockIndex 148), mark85, mark148, template296, [
       (EN.Certificate.SharedKeys.v23181, maskMove252), (EN.Certificate.SharedKeys.v30815,
       maskMove991)]⟩,
     ⟨(blockIndex 85), (blockIndex 151), mark85, mark151, template296, [
       (EN.Certificate.SharedKeys.v23176, maskMove258), (EN.Certificate.SharedKeys.v30808,
       maskMove991)]⟩] (by checked_rfl)

end Representatives11488

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1152


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 197), mark6, mark197, template61, [
      (EN.Certificate.SharedKeys.v10005, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 198), mark6, mark198, template62, [
       (EN.Certificate.SharedKeys.v12677, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 199), mark6, mark199, template62, [
       (EN.Certificate.SharedKeys.v12656, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 200), mark6, mark200, template62, [
       (EN.Certificate.SharedKeys.v12684, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 201), mark6, mark201, template62, [
       (EN.Certificate.SharedKeys.v12606, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 202), mark6, mark202, template62, [
       (EN.Certificate.SharedKeys.v12618, maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 203), mark6, mark203, template62, [
       (EN.Certificate.SharedKeys.v12709, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 204), mark6, mark204, template62, [
       (EN.Certificate.SharedKeys.v12702, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 205), mark6, mark205, template62, [
       (EN.Certificate.SharedKeys.v12688, maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 206), mark6, mark206, template62, [
       (EN.Certificate.SharedKeys.v12695, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 207), mark6, mark207, template63, [
       (EN.Certificate.SharedKeys.v10998, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 208), mark6, mark208, template63, [
       (EN.Certificate.SharedKeys.v11018, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 209), mark6, mark209, template63, [
       (EN.Certificate.SharedKeys.v11036, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 210), mark6, mark210, template63, [
       (EN.Certificate.SharedKeys.v10979, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 211), mark6, mark211, template63, [
       (EN.Certificate.SharedKeys.v11011, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 212), mark6, mark212, template63, [
       (EN.Certificate.SharedKeys.v11004, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 213), mark6, mark213, template63, [
       (EN.Certificate.SharedKeys.v11029, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 214), mark6, mark214, template63, [
       (EN.Certificate.SharedKeys.v11023, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 215), mark6, mark215, template63, [
       (EN.Certificate.SharedKeys.v11043, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 216), mark6, mark216, template64, [
       (EN.Certificate.SharedKeys.v13419, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 217), mark6, mark217, template64, [
       (EN.Certificate.SharedKeys.v13425, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 218), mark6, mark218, template64, [
       (EN.Certificate.SharedKeys.v13432, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 219), mark6, mark219, template64, [
       (EN.Certificate.SharedKeys.v13400, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 220), mark6, mark220, template64, [
       (EN.Certificate.SharedKeys.v13398, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 221), mark6, mark221, template64, [
       (EN.Certificate.SharedKeys.v13430, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 222), mark6, mark222, template64, [
       (EN.Certificate.SharedKeys.v13423, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 223), mark6, mark223, template64, [
       (EN.Certificate.SharedKeys.v13440, maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 224), mark6, mark224, template64, [
       (EN.Certificate.SharedKeys.v13435, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 225), mark6, mark225, template64, [
       (EN.Certificate.SharedKeys.v13442, maskMove54)]⟩,
     ⟨(blockIndex 6), (blockIndex 226), mark6, mark226, template65, [
       (EN.Certificate.SharedKeys.v12752, maskMove62)]⟩,
     ⟨(blockIndex 6), (blockIndex 227), mark6, mark227, template65, [
       (EN.Certificate.SharedKeys.v12758, maskMove62)]⟩,
     ⟨(blockIndex 6), (blockIndex 228), mark6, mark228, template65, [
       (EN.Certificate.SharedKeys.v12765, maskMove62)]⟩] (by checked_rfl)

end Representatives1152

namespace Representatives1184


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 229), mark6, mark229, template65, [
      (EN.Certificate.SharedKeys.v12795, maskMove62)]⟩,
     ⟨(blockIndex 6), (blockIndex 230), mark6, mark230, template65, [
       (EN.Certificate.SharedKeys.v12784, maskMove64)]⟩,
     ⟨(blockIndex 6), (blockIndex 231), mark6, mark231, template65, [
       (EN.Certificate.SharedKeys.v12788, maskMove65)]⟩,
     ⟨(blockIndex 6), (blockIndex 232), mark6, mark232, template65, [
       (EN.Certificate.SharedKeys.v12772, maskMove62)]⟩,
     ⟨(blockIndex 6), (blockIndex 233), mark6, mark233, template65, [
       (EN.Certificate.SharedKeys.v12779, maskMove62)]⟩,
     ⟨(blockIndex 6), (blockIndex 234), mark6, mark234, template66, [
       (EN.Certificate.SharedKeys.v12880, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 235), mark6, mark235, template66, [
       (EN.Certificate.SharedKeys.v12886, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 236), mark6, mark236, template66, [
       (EN.Certificate.SharedKeys.v12893, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 237), mark6, mark237, template66, [
       (EN.Certificate.SharedKeys.v12842, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 238), mark6, mark238, template66, [
       (EN.Certificate.SharedKeys.v12928, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 239), mark6, mark239, template66, [
       (EN.Certificate.SharedKeys.v12914, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 240), mark6, mark240, template66, [
       (EN.Certificate.SharedKeys.v12921, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 241), mark6, mark241, template66, [
       (EN.Certificate.SharedKeys.v12900, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 242), mark6, mark242, template66, [
       (EN.Certificate.SharedKeys.v12907, maskMove66)]⟩,
     ⟨(blockIndex 6), (blockIndex 243), mark6, mark243, template67, [
       (EN.Certificate.SharedKeys.v13464, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 244), mark6, mark244, template67, [
       (EN.Certificate.SharedKeys.v13471, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 245), mark6, mark245, template67, [
       (EN.Certificate.SharedKeys.v13478, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 246), mark6, mark246, template67, [
       (EN.Certificate.SharedKeys.v13511, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 247), mark6, mark247, template67, [
       (EN.Certificate.SharedKeys.v13504, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 248), mark6, mark248, template67, [
       (EN.Certificate.SharedKeys.v13483, maskMove69)]⟩,
     ⟨(blockIndex 6), (blockIndex 249), mark6, mark249, template67, [
       (EN.Certificate.SharedKeys.v13518, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 250), mark6, mark250, template67, [
       (EN.Certificate.SharedKeys.v13490, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 251), mark6, mark251, template67, [
       (EN.Certificate.SharedKeys.v13497, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 252), mark6, mark252, template68, [
       (EN.Certificate.SharedKeys.v13667, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 253), mark6, mark253, template68, [
       (EN.Certificate.SharedKeys.v13674, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 254), mark6, mark254, template68, [
       (EN.Certificate.SharedKeys.v13681, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 255), mark6, mark255, template68, [
       (EN.Certificate.SharedKeys.v13634, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 256), mark6, mark256, template68, [
       (EN.Certificate.SharedKeys.v13714, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 257), mark6, mark257, template68, [
       (EN.Certificate.SharedKeys.v13707, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 258), mark6, mark258, template68, [
       (EN.Certificate.SharedKeys.v13686, maskMove71)]⟩,
     ⟨(blockIndex 6), (blockIndex 259), mark6, mark259, template68, [
       (EN.Certificate.SharedKeys.v13721, maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 260), mark6, mark260, template68, [
       (EN.Certificate.SharedKeys.v13693, maskMove70)]⟩] (by checked_rfl)

end Representatives1184

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11520


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 152), mark85, mark152, template297, [
      (EN.Certificate.SharedKeys.v05858, maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 153), mark85, mark153, template298, [
       (EN.Certificate.SharedKeys.v21925, maskMove359), (EN.Certificate.SharedKeys.v31305,
       maskMove1112)]⟩,
     ⟨(blockIndex 85), (blockIndex 156), mark85, mark156, template297, [
       (EN.Certificate.SharedKeys.v05875, maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 157), mark85, mark157, template298, [
       (EN.Certificate.SharedKeys.v21919, maskMove359), (EN.Certificate.SharedKeys.v31308,
       maskMove1112)]⟩,
     ⟨(blockIndex 85), (blockIndex 158), mark85, mark158, template297, [
       (EN.Certificate.SharedKeys.v05881, maskMove16)]⟩,
     ⟨(blockIndex 85), (blockIndex 159), mark85, mark159, template298, [
       (EN.Certificate.SharedKeys.v21926, maskMove359), (EN.Certificate.SharedKeys.v31309,
       maskMove1112)]⟩,
     ⟨(blockIndex 85), (blockIndex 160), mark85, mark160, template297, [
       (EN.Certificate.SharedKeys.v05859, maskMove18)]⟩,
     ⟨(blockIndex 85), (blockIndex 161), mark85, mark161, template298, [
       (EN.Certificate.SharedKeys.v21910, maskMove359), (EN.Certificate.SharedKeys.v31305,
       maskMove1114)]⟩,
     ⟨(blockIndex 85), (blockIndex 164), mark85, mark164, template298, [
       (EN.Certificate.SharedKeys.v21922, maskMove359), (EN.Certificate.SharedKeys.v31298,
       maskMove1114)]⟩,
     ⟨(blockIndex 85), (blockIndex 165), mark85, mark165, template299, [
       (EN.Certificate.SharedKeys.v24289, maskMove363), (EN.Certificate.SharedKeys.v31337,
       maskMove1117)]⟩,
     ⟨(blockIndex 85), (blockIndex 167), mark85, mark167, template299, [
       (EN.Certificate.SharedKeys.v24285, maskMove363), (EN.Certificate.SharedKeys.v31341,
       maskMove1117)]⟩,
     ⟨(blockIndex 85), (blockIndex 168), mark85, mark168, template299, [
       (EN.Certificate.SharedKeys.v24285, maskMove364), (EN.Certificate.SharedKeys.v31317,
       maskMove1117)]⟩,
     ⟨(blockIndex 85), (blockIndex 169), mark85, mark169, template299, [
       (EN.Certificate.SharedKeys.v24292, maskMove363), (EN.Certificate.SharedKeys.v31348,
       maskMove1117)]⟩,
     ⟨(blockIndex 85), (blockIndex 170), mark85, mark170, template299, [
       (EN.Certificate.SharedKeys.v24275, maskMove363), (EN.Certificate.SharedKeys.v31345,
       maskMove1117)]⟩,
     ⟨(blockIndex 85), (blockIndex 172), mark85, mark172, template299, [
       (EN.Certificate.SharedKeys.v24291, maskMove363), (EN.Certificate.SharedKeys.v31330,
       maskMove1117)]⟩,
     ⟨(blockIndex 85), (blockIndex 173), mark85, mark173, template300, [
       (EN.Certificate.SharedKeys.v26008, maskMove378), (EN.Certificate.SharedKeys.v31397,
       maskMove1127)]⟩,
     ⟨(blockIndex 85), (blockIndex 174), mark85, mark174, template300, [
       (EN.Certificate.SharedKeys.v26019, maskMove378), (EN.Certificate.SharedKeys.v31402,
       maskMove1127)]⟩,
     ⟨(blockIndex 85), (blockIndex 175), mark85, mark175, template300, [
       (EN.Certificate.SharedKeys.v26018, maskMove378), (EN.Certificate.SharedKeys.v31405,
       maskMove1127)]⟩,
     ⟨(blockIndex 85), (blockIndex 176), mark85, mark176, template300, [
       (EN.Certificate.SharedKeys.v26017, maskMove378), (EN.Certificate.SharedKeys.v31406,
       maskMove1127)]⟩,
     ⟨(blockIndex 85), (blockIndex 177), mark85, mark177, template300, [
       (EN.Certificate.SharedKeys.v25987, maskMove378), (EN.Certificate.SharedKeys.v31397,
       maskMove1128)]⟩,
     ⟨(blockIndex 85), (blockIndex 178), mark85, mark178, template300, [
       (EN.Certificate.SharedKeys.v26013, maskMove378), (EN.Certificate.SharedKeys.v31381,
       maskMove1127)]⟩,
     ⟨(blockIndex 85), (blockIndex 179), mark85, mark179, template300, [
       (EN.Certificate.SharedKeys.v25995, maskMove378), (EN.Certificate.SharedKeys.v31402,
       maskMove1128)]⟩,
     ⟨(blockIndex 85), (blockIndex 180), mark85, mark180, template300, [
       (EN.Certificate.SharedKeys.v26020, maskMove378), (EN.Certificate.SharedKeys.v31390,
       maskMove1128)]⟩,
     ⟨(blockIndex 85), (blockIndex 181), mark85, mark181, template301, [
       (EN.Certificate.SharedKeys.v26757, maskMove380), (EN.Certificate.SharedKeys.v31451,
       maskMove1130)]⟩,
     ⟨(blockIndex 85), (blockIndex 182), mark85, mark182, template301, [
       (EN.Certificate.SharedKeys.v26762, maskMove380), (EN.Certificate.SharedKeys.v31457,
       maskMove1130)]⟩,
     ⟨(blockIndex 85), (blockIndex 183), mark85, mark183, template301, [
       (EN.Certificate.SharedKeys.v26766, maskMove380), (EN.Certificate.SharedKeys.v31462,
       maskMove1130)]⟩,
     ⟨(blockIndex 85), (blockIndex 184), mark85, mark184, template301, [
       (EN.Certificate.SharedKeys.v26751, maskMove380), (EN.Certificate.SharedKeys.v31417,
       maskMove1130)]⟩,
     ⟨(blockIndex 85), (blockIndex 185), mark85, mark185, template301, [
       (EN.Certificate.SharedKeys.v26772, maskMove380), (EN.Certificate.SharedKeys.v31472,
       maskMove1130)]⟩,
     ⟨(blockIndex 85), (blockIndex 186), mark85, mark186, template301, [
       (EN.Certificate.SharedKeys.v26727, maskMove380), (EN.Certificate.SharedKeys.v31466,
       maskMove1130)]⟩,
     ⟨(blockIndex 85), (blockIndex 187), mark85, mark187, template301, [
       (EN.Certificate.SharedKeys.v26769, maskMove380), (EN.Certificate.SharedKeys.v31427,
       maskMove1130)]⟩,
     ⟨(blockIndex 85), (blockIndex 188), mark85, mark188, template301, [
       (EN.Certificate.SharedKeys.v26736, maskMove380), (EN.Certificate.SharedKeys.v31469,
       maskMove1130)]⟩,
     ⟨(blockIndex 85), (blockIndex 189), mark85, mark189, template301, [
       (EN.Certificate.SharedKeys.v26771, maskMove380), (EN.Certificate.SharedKeys.v31444,
       maskMove1130)]⟩] (by checked_rfl)

end Representatives11520

namespace Representatives11552


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 207), mark85, mark207, template304, [
      (EN.Certificate.SharedKeys.v30319, maskMove426), (EN.Certificate.SharedKeys.v31536,
      maskMove1165)]⟩,
     ⟨(blockIndex 85), (blockIndex 209), mark85, mark209, template304, [
       (EN.Certificate.SharedKeys.v30322, maskMove426), (EN.Certificate.SharedKeys.v31539,
       maskMove1165)]⟩,
     ⟨(blockIndex 85), (blockIndex 210), mark85, mark210, template304, [
       (EN.Certificate.SharedKeys.v30323, maskMove426), (EN.Certificate.SharedKeys.v31540,
       maskMove1165)]⟩,
     ⟨(blockIndex 85), (blockIndex 211), mark85, mark211, template304, [
       (EN.Certificate.SharedKeys.v30308, maskMove426), (EN.Certificate.SharedKeys.v31536,
       maskMove1167)]⟩,
     ⟨(blockIndex 85), (blockIndex 212), mark85, mark212, template304, [
       (EN.Certificate.SharedKeys.v30319, maskMove428), (EN.Certificate.SharedKeys.v31522,
       maskMove1165)]⟩,
     ⟨(blockIndex 85), (blockIndex 215), mark85, mark215, template304, [
       (EN.Certificate.SharedKeys.v30322, maskMove428), (EN.Certificate.SharedKeys.v31529,
       maskMove1167)]⟩,
     ⟨(blockIndex 85), (blockIndex 216), mark85, mark216, template305, [
       (EN.Certificate.SharedKeys.v30771, maskMove432), (EN.Certificate.SharedKeys.v31580,
       maskMove1173)]⟩,
     ⟨(blockIndex 85), (blockIndex 218), mark85, mark218, template305, [
       (EN.Certificate.SharedKeys.v30774, maskMove432), (EN.Certificate.SharedKeys.v31584,
       maskMove1173)]⟩,
     ⟨(blockIndex 85), (blockIndex 219), mark85, mark219, template305, [
       (EN.Certificate.SharedKeys.v30764, maskMove432), (EN.Certificate.SharedKeys.v31549,
       maskMove1173)]⟩,
     ⟨(blockIndex 85), (blockIndex 220), mark85, mark220, template305, [
       (EN.Certificate.SharedKeys.v30775, maskMove432), (EN.Certificate.SharedKeys.v31591,
       maskMove1173)]⟩,
     ⟨(blockIndex 85), (blockIndex 221), mark85, mark221, template305, [
       (EN.Certificate.SharedKeys.v30755, maskMove432), (EN.Certificate.SharedKeys.v31588,
       maskMove1173)]⟩,
     ⟨(blockIndex 85), (blockIndex 222), mark85, mark222, template305, [
       (EN.Certificate.SharedKeys.v30771, maskMove434), (EN.Certificate.SharedKeys.v31560,
       maskMove1173)]⟩,
     ⟨(blockIndex 85), (blockIndex 225), mark85, mark225, template305, [
       (EN.Certificate.SharedKeys.v30774, maskMove434), (EN.Certificate.SharedKeys.v31573,
       maskMove1173)]⟩,
     ⟨(blockIndex 85), (blockIndex 226), mark85, mark226, template306, [
       (EN.Certificate.SharedKeys.v22355, maskMove529), (EN.Certificate.SharedKeys.v31345,
       maskMove1295)]⟩,
     ⟨(blockIndex 85), (blockIndex 228), mark85, mark228, template306, [
       (EN.Certificate.SharedKeys.v22349, maskMove529), (EN.Certificate.SharedKeys.v31347,
       maskMove1295)]⟩,
     ⟨(blockIndex 85), (blockIndex 229), mark85, mark229, template306, [
       (EN.Certificate.SharedKeys.v22356, maskMove529), (EN.Certificate.SharedKeys.v31348,
       maskMove1295)]⟩,
     ⟨(blockIndex 85), (blockIndex 230), mark85, mark230, template306, [
       (EN.Certificate.SharedKeys.v22334, maskMove529), (EN.Certificate.SharedKeys.v31337,
       maskMove1295)]⟩,
     ⟨(blockIndex 85), (blockIndex 232), mark85, mark232, template306, [
       (EN.Certificate.SharedKeys.v22340, maskMove529), (EN.Certificate.SharedKeys.v31317,
       maskMove1295)]⟩,
     ⟨(blockIndex 85), (blockIndex 233), mark85, mark233, template306, [
       (EN.Certificate.SharedKeys.v22352, maskMove529), (EN.Certificate.SharedKeys.v31324,
       maskMove1295)]⟩,
     ⟨(blockIndex 85), (blockIndex 234), mark85, mark234, template307, [
       (EN.Certificate.SharedKeys.v24357, maskMove534), (EN.Certificate.SharedKeys.v31371,
       maskMove1299)]⟩,
     ⟨(blockIndex 85), (blockIndex 236), mark85, mark236, template307, [
       (EN.Certificate.SharedKeys.v24360, maskMove534), (EN.Certificate.SharedKeys.v31374,
       maskMove1299)]⟩,
     ⟨(blockIndex 85), (blockIndex 237), mark85, mark237, template307, [
       (EN.Certificate.SharedKeys.v24352, maskMove534), (EN.Certificate.SharedKeys.v31357,
       maskMove1299)]⟩,
     ⟨(blockIndex 85), (blockIndex 238), mark85, mark238, template307, [
       (EN.Certificate.SharedKeys.v24363, maskMove534), (EN.Certificate.SharedKeys.v31375,
       maskMove1299)]⟩,
     ⟨(blockIndex 85), (blockIndex 239), mark85, mark239, template307, [
       (EN.Certificate.SharedKeys.v24341, maskMove534), (EN.Certificate.SharedKeys.v31371,
       maskMove1301)]⟩,
     ⟨(blockIndex 85), (blockIndex 241), mark85, mark241, template307, [
       (EN.Certificate.SharedKeys.v24332, maskMove534), (EN.Certificate.SharedKeys.v31357,
       maskMove1301)]⟩,
     ⟨(blockIndex 85), (blockIndex 242), mark85, mark242, template307, [
       (EN.Certificate.SharedKeys.v24362, maskMove534), (EN.Certificate.SharedKeys.v31364,
       maskMove1301)]⟩,
     ⟨(blockIndex 85), (blockIndex 243), mark85, mark243, template308, [
       (EN.Certificate.SharedKeys.v26199, maskMove546), (EN.Certificate.SharedKeys.v31466,
       maskMove1310)]⟩,
     ⟨(blockIndex 85), (blockIndex 244), mark85, mark244, template308, [
       (EN.Certificate.SharedKeys.v26208, maskMove546), (EN.Certificate.SharedKeys.v31469,
       maskMove1310)]⟩,
     ⟨(blockIndex 85), (blockIndex 245), mark85, mark245, template308, [
       (EN.Certificate.SharedKeys.v26204, maskMove546), (EN.Certificate.SharedKeys.v31471,
       maskMove1310)]⟩,
     ⟨(blockIndex 85), (blockIndex 246), mark85, mark246, template308, [
       (EN.Certificate.SharedKeys.v26213, maskMove546), (EN.Certificate.SharedKeys.v31472,
       maskMove1310)]⟩,
     ⟨(blockIndex 85), (blockIndex 247), mark85, mark247, template308, [
       (EN.Certificate.SharedKeys.v26169, maskMove546), (EN.Certificate.SharedKeys.v31451,
       maskMove1310)]⟩,
     ⟨(blockIndex 85), (blockIndex 248), mark85, mark248, template308, [
       (EN.Certificate.SharedKeys.v26211, maskMove546), (EN.Certificate.SharedKeys.v31427,
       maskMove1310)]⟩] (by checked_rfl)

end Representatives11552

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11584


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 249), mark85, mark249, template308, [
      (EN.Certificate.SharedKeys.v26186, maskMove546), (EN.Certificate.SharedKeys.v31457,
      maskMove1310)]⟩,
     ⟨(blockIndex 85), (blockIndex 250), mark85, mark250, template308, [
       (EN.Certificate.SharedKeys.v26178, maskMove546), (EN.Certificate.SharedKeys.v31417,
       maskMove1310)]⟩,
     ⟨(blockIndex 85), (blockIndex 251), mark85, mark251, template308, [
       (EN.Certificate.SharedKeys.v26214, maskMove546), (EN.Certificate.SharedKeys.v31436,
       maskMove1310)]⟩,
     ⟨(blockIndex 85), (blockIndex 252), mark85, mark252, template309, [
       (EN.Certificate.SharedKeys.v26889, maskMove548), (EN.Certificate.SharedKeys.v31506,
       maskMove1312)]⟩,
     ⟨(blockIndex 85), (blockIndex 253), mark85, mark253, template309, [
       (EN.Certificate.SharedKeys.v26894, maskMove548), (EN.Certificate.SharedKeys.v31511,
       maskMove1312)]⟩,
     ⟨(blockIndex 85), (blockIndex 254), mark85, mark254, template309, [
       (EN.Certificate.SharedKeys.v26898, maskMove548), (EN.Certificate.SharedKeys.v31514,
       maskMove1312)]⟩,
     ⟨(blockIndex 85), (blockIndex 255), mark85, mark255, template309, [
       (EN.Certificate.SharedKeys.v26883, maskMove548), (EN.Certificate.SharedKeys.v31484,
       maskMove1312)]⟩,
     ⟨(blockIndex 85), (blockIndex 256), mark85, mark256, template309, [
       (EN.Certificate.SharedKeys.v26904, maskMove548), (EN.Certificate.SharedKeys.v31515,
       maskMove1312)]⟩,
     ⟨(blockIndex 85), (blockIndex 257), mark85, mark257, template309, [
       (EN.Certificate.SharedKeys.v26859, maskMove548), (EN.Certificate.SharedKeys.v31506,
       maskMove1313)]⟩,
     ⟨(blockIndex 85), (blockIndex 258), mark85, mark258, template309, [
       (EN.Certificate.SharedKeys.v26901, maskMove548), (EN.Certificate.SharedKeys.v31490,
       maskMove1312)]⟩,
     ⟨(blockIndex 85), (blockIndex 259), mark85, mark259, template309, [
       (EN.Certificate.SharedKeys.v26868, maskMove548), (EN.Certificate.SharedKeys.v31511,
       maskMove1313)]⟩,
     ⟨(blockIndex 85), (blockIndex 260), mark85, mark260, template309, [
       (EN.Certificate.SharedKeys.v26849, maskMove548), (EN.Certificate.SharedKeys.v31484,
       maskMove1313)]⟩,
     ⟨(blockIndex 85), (blockIndex 261), mark85, mark261, template309, [
       (EN.Certificate.SharedKeys.v26903, maskMove548), (EN.Certificate.SharedKeys.v31499,
       maskMove1313)]⟩,
     ⟨(blockIndex 85), (blockIndex 281), mark85, mark281, template312, [
       (EN.Certificate.SharedKeys.v30362, maskMove592), (EN.Certificate.SharedKeys.v31588,
       maskMove1362)]⟩,
     ⟨(blockIndex 85), (blockIndex 283), mark85, mark283, template312, [
       (EN.Certificate.SharedKeys.v30364, maskMove592), (EN.Certificate.SharedKeys.v31590,
       maskMove1362)]⟩,
     ⟨(blockIndex 85), (blockIndex 284), mark85, mark284, template312, [
       (EN.Certificate.SharedKeys.v30365, maskMove592), (EN.Certificate.SharedKeys.v31591,
       maskMove1362)]⟩,
     ⟨(blockIndex 85), (blockIndex 285), mark85, mark285, template312, [
       (EN.Certificate.SharedKeys.v30341, maskMove592), (EN.Certificate.SharedKeys.v31580,
       maskMove1362)]⟩,
     ⟨(blockIndex 85), (blockIndex 286), mark85, mark286, template312, [
       (EN.Certificate.SharedKeys.v30354, maskMove592), (EN.Certificate.SharedKeys.v31560,
       maskMove1362)]⟩,
     ⟨(blockIndex 85), (blockIndex 289), mark85, mark289, template312, [
       (EN.Certificate.SharedKeys.v30331, maskMove592), (EN.Certificate.SharedKeys.v31549,
       maskMove1362)]⟩,
     ⟨(blockIndex 85), (blockIndex 290), mark85, mark290, template312, [
       (EN.Certificate.SharedKeys.v30358, maskMove592), (EN.Certificate.SharedKeys.v31567,
       maskMove1362)]⟩,
     ⟨(blockIndex 85), (blockIndex 291), mark85, mark291, template313, [
       (EN.Certificate.SharedKeys.v30823, maskMove597), (EN.Certificate.SharedKeys.v31622,
       maskMove1366)]⟩,
     ⟨(blockIndex 85), (blockIndex 293), mark85, mark293, template313, [
       (EN.Certificate.SharedKeys.v30825, maskMove597), (EN.Certificate.SharedKeys.v31625,
       maskMove1366)]⟩,
     ⟨(blockIndex 85), (blockIndex 294), mark85, mark294, template313, [
       (EN.Certificate.SharedKeys.v30808, maskMove597), (EN.Certificate.SharedKeys.v31601,
       maskMove1366)]⟩,
     ⟨(blockIndex 85), (blockIndex 295), mark85, mark295, template313, [
       (EN.Certificate.SharedKeys.v30826, maskMove597), (EN.Certificate.SharedKeys.v31626,
       maskMove1366)]⟩,
     ⟨(blockIndex 85), (blockIndex 296), mark85, mark296, template313, [
       (EN.Certificate.SharedKeys.v30795, maskMove597), (EN.Certificate.SharedKeys.v31622,
       maskMove1368)]⟩,
     ⟨(blockIndex 85), (blockIndex 297), mark85, mark297, template313, [
       (EN.Certificate.SharedKeys.v30815, maskMove597), (EN.Certificate.SharedKeys.v31608,
       maskMove1366)]⟩,
     ⟨(blockIndex 85), (blockIndex 300), mark85, mark300, template313, [
       (EN.Certificate.SharedKeys.v30784, maskMove597), (EN.Certificate.SharedKeys.v31601,
       maskMove1368)]⟩,
     ⟨(blockIndex 85), (blockIndex 301), mark85, mark301, template313, [
       (EN.Certificate.SharedKeys.v30819, maskMove597), (EN.Certificate.SharedKeys.v31615,
       maskMove1368)]⟩,
     ⟨(blockIndex 86), (blockIndex 86), mark86, mark86, template262, [
       (EN.Certificate.SharedKeys.v02244, maskMove0)]⟩,
     ⟨(blockIndex 86), (blockIndex 87), mark86, mark87, template263, [
       (EN.Certificate.SharedKeys.v05827, maskMove18)]⟩,
     ⟨(blockIndex 86), (blockIndex 88), mark86, mark88, template262, [
       (EN.Certificate.SharedKeys.v02265, maskMove0)]⟩,
     ⟨(blockIndex 86), (blockIndex 89), mark86, mark89, template263, [
       (EN.Certificate.SharedKeys.v05833, maskMove18)]⟩] (by checked_rfl)

end Representatives11584

namespace Representatives11616


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 90), mark86, mark90, template263, [
      (EN.Certificate.SharedKeys.v05840, maskMove18)]⟩,
     ⟨(blockIndex 86), (blockIndex 91), mark86, mark91, template264, [
       (EN.Certificate.SharedKeys.v06687, maskMove20)]⟩,
     ⟨(blockIndex 86), (blockIndex 92), mark86, mark92, template264, [
       (EN.Certificate.SharedKeys.v06694, maskMove21)]⟩,
     ⟨(blockIndex 86), (blockIndex 93), mark86, mark93, template264, [
       (EN.Certificate.SharedKeys.v06752, maskMove20)]⟩,
     ⟨(blockIndex 86), (blockIndex 94), mark86, mark94, template264, [
       (EN.Certificate.SharedKeys.v06727, maskMove20)]⟩,
     ⟨(blockIndex 86), (blockIndex 95), mark86, mark95, template264, [
       (EN.Certificate.SharedKeys.v06791, maskMove20)]⟩,
     ⟨(blockIndex 86), (blockIndex 96), mark86, mark96, template264, [
       (EN.Certificate.SharedKeys.v06771, maskMove20)]⟩,
     ⟨(blockIndex 86), (blockIndex 97), mark86, mark97, template264, [
       (EN.Certificate.SharedKeys.v06777, maskMove20)]⟩,
     ⟨(blockIndex 86), (blockIndex 98), mark86, mark98, template264, [
       (EN.Certificate.SharedKeys.v06784, maskMove20)]⟩,
     ⟨(blockIndex 86), (blockIndex 99), mark86, mark99, template265, [
       (EN.Certificate.SharedKeys.v08681, maskMove22)]⟩,
     ⟨(blockIndex 86), (blockIndex 100), mark86, mark100, template265, [
       (EN.Certificate.SharedKeys.v08730, maskMove22)]⟩,
     ⟨(blockIndex 86), (blockIndex 101), mark86, mark101, template265, [
       (EN.Certificate.SharedKeys.v08772, maskMove22)]⟩,
     ⟨(blockIndex 86), (blockIndex 102), mark86, mark102, template265, [
       (EN.Certificate.SharedKeys.v08814, maskMove22)]⟩,
     ⟨(blockIndex 86), (blockIndex 103), mark86, mark103, template265, [
       (EN.Certificate.SharedKeys.v08807, maskMove22)]⟩,
     ⟨(blockIndex 86), (blockIndex 104), mark86, mark104, template265, [
       (EN.Certificate.SharedKeys.v08821, maskMove22)]⟩,
     ⟨(blockIndex 86), (blockIndex 105), mark86, mark105, template265, [
       (EN.Certificate.SharedKeys.v08828, maskMove22)]⟩,
     ⟨(blockIndex 86), (blockIndex 106), mark86, mark106, template265, [
       (EN.Certificate.SharedKeys.v08835, maskMove22)]⟩,
     ⟨(blockIndex 86), (blockIndex 107), mark86, mark107, template266, [
       (EN.Certificate.SharedKeys.v09200, maskMove23)]⟩,
     ⟨(blockIndex 86), (blockIndex 108), mark86, mark108, template266, [
       (EN.Certificate.SharedKeys.v09241, maskMove23)]⟩,
     ⟨(blockIndex 86), (blockIndex 109), mark86, mark109, template266, [
       (EN.Certificate.SharedKeys.v09281, maskMove23)]⟩,
     ⟨(blockIndex 86), (blockIndex 110), mark86, mark110, template266, [
       (EN.Certificate.SharedKeys.v09241, maskMove24)]⟩,
     ⟨(blockIndex 86), (blockIndex 111), mark86, mark111, template266, [
       (EN.Certificate.SharedKeys.v09308, maskMove23)]⟩,
     ⟨(blockIndex 86), (blockIndex 112), mark86, mark112, template266, [
       (EN.Certificate.SharedKeys.v09301, maskMove23)]⟩,
     ⟨(blockIndex 86), (blockIndex 113), mark86, mark113, template266, [
       (EN.Certificate.SharedKeys.v09308, maskMove24)]⟩,
     ⟨(blockIndex 86), (blockIndex 114), mark86, mark114, template266, [
       (EN.Certificate.SharedKeys.v09315, maskMove23)]⟩,
     ⟨(blockIndex 86), (blockIndex 115), mark86, mark115, template266, [
       (EN.Certificate.SharedKeys.v09315, maskMove24)]⟩,
     ⟨(blockIndex 86), (blockIndex 116), mark86, mark116, template267, [
       (EN.Certificate.SharedKeys.v08751, maskMove25)]⟩,
     ⟨(blockIndex 86), (blockIndex 117), mark86, mark117, template267, [
       (EN.Certificate.SharedKeys.v08702, maskMove25)]⟩,
     ⟨(blockIndex 86), (blockIndex 118), mark86, mark118, template267, [
       (EN.Certificate.SharedKeys.v08793, maskMove25)]⟩,
     ⟨(blockIndex 86), (blockIndex 119), mark86, mark119, template267, [
       (EN.Certificate.SharedKeys.v08856, maskMove25)]⟩,
     ⟨(blockIndex 86), (blockIndex 120), mark86, mark120, template267, [
       (EN.Certificate.SharedKeys.v08891, maskMove25)]⟩,
     ⟨(blockIndex 86), (blockIndex 121), mark86, mark121, template267, [
       (EN.Certificate.SharedKeys.v08828, maskMove25)]⟩] (by checked_rfl)

end Representatives11616

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11648


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 122), mark86, mark122, template267, [
      (EN.Certificate.SharedKeys.v08877, maskMove25)]⟩,
     ⟨(blockIndex 86), (blockIndex 123), mark86, mark123, template267, [
       (EN.Certificate.SharedKeys.v08898, maskMove25)]⟩,
     ⟨(blockIndex 86), (blockIndex 124), mark86, mark124, template268, [
       (EN.Certificate.SharedKeys.v09262, maskMove26)]⟩,
     ⟨(blockIndex 86), (blockIndex 125), mark86, mark125, template268, [
       (EN.Certificate.SharedKeys.v09214, maskMove26)]⟩,
     ⟨(blockIndex 86), (blockIndex 126), mark86, mark126, template268, [
       (EN.Certificate.SharedKeys.v09295, maskMove26)]⟩,
     ⟨(blockIndex 86), (blockIndex 127), mark86, mark127, template268, [
       (EN.Certificate.SharedKeys.v09269, maskMove27)]⟩,
     ⟨(blockIndex 86), (blockIndex 128), mark86, mark128, template268, [
       (EN.Certificate.SharedKeys.v09335, maskMove26)]⟩,
     ⟨(blockIndex 86), (blockIndex 129), mark86, mark129, template268, [
       (EN.Certificate.SharedKeys.v09349, maskMove26)]⟩,
     ⟨(blockIndex 86), (blockIndex 130), mark86, mark130, template268, [
       (EN.Certificate.SharedKeys.v09315, maskMove26)]⟩,
     ⟨(blockIndex 86), (blockIndex 131), mark86, mark131, template268, [
       (EN.Certificate.SharedKeys.v09342, maskMove27)]⟩,
     ⟨(blockIndex 86), (blockIndex 132), mark86, mark132, template268, [
       (EN.Certificate.SharedKeys.v09355, maskMove26)]⟩,
     ⟨(blockIndex 86), (blockIndex 133), mark86, mark133, template269, [
       (EN.Certificate.SharedKeys.v12045, maskMove28)]⟩,
     ⟨(blockIndex 86), (blockIndex 134), mark86, mark134, template269, [
       (EN.Certificate.SharedKeys.v12052, maskMove30)]⟩,
     ⟨(blockIndex 86), (blockIndex 135), mark86, mark135, template269, [
       (EN.Certificate.SharedKeys.v12075, maskMove28)]⟩,
     ⟨(blockIndex 86), (blockIndex 136), mark86, mark136, template269, [
       (EN.Certificate.SharedKeys.v12092, maskMove28)]⟩,
     ⟨(blockIndex 86), (blockIndex 137), mark86, mark137, template269, [
       (EN.Certificate.SharedKeys.v12104, maskMove28)]⟩,
     ⟨(blockIndex 86), (blockIndex 138), mark86, mark138, template269, [
       (EN.Certificate.SharedKeys.v12110, maskMove29)]⟩,
     ⟨(blockIndex 86), (blockIndex 139), mark86, mark139, template269, [
       (EN.Certificate.SharedKeys.v12117, maskMove28)]⟩,
     ⟨(blockIndex 86), (blockIndex 140), mark86, mark140, template269, [
       (EN.Certificate.SharedKeys.v12122, maskMove31)]⟩,
     ⟨(blockIndex 86), (blockIndex 141), mark86, mark141, template269, [
       (EN.Certificate.SharedKeys.v12128, maskMove28)]⟩,
     ⟨(blockIndex 86), (blockIndex 142), mark86, mark142, template270, [
       (EN.Certificate.SharedKeys.v12164, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 143), mark86, mark143, template270, [
       (EN.Certificate.SharedKeys.v12176, maskMove34)]⟩,
     ⟨(blockIndex 86), (blockIndex 144), mark86, mark144, template270, [
       (EN.Certificate.SharedKeys.v12194, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 145), mark86, mark145, template270, [
       (EN.Certificate.SharedKeys.v12176, maskMove35)]⟩,
     ⟨(blockIndex 86), (blockIndex 146), mark86, mark146, template270, [
       (EN.Certificate.SharedKeys.v12212, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 147), mark86, mark147, template270, [
       (EN.Certificate.SharedKeys.v12225, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 148), mark86, mark148, template270, [
       (EN.Certificate.SharedKeys.v12212, maskMove33)]⟩,
     ⟨(blockIndex 86), (blockIndex 149), mark86, mark149, template270, [
       (EN.Certificate.SharedKeys.v12231, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 150), mark86, mark150, template270, [
       (EN.Certificate.SharedKeys.v12219, maskMove37)]⟩,
     ⟨(blockIndex 86), (blockIndex 151), mark86, mark151, template270, [
       (EN.Certificate.SharedKeys.v12231, maskMove33)]⟩,
     ⟨(blockIndex 86), (blockIndex 152), mark86, mark152, template271, [
       (EN.Certificate.SharedKeys.v02111, maskMove0)]⟩,
     ⟨(blockIndex 86), (blockIndex 153), mark86, mark153, template272, [
       (EN.Certificate.SharedKeys.v08625, maskMove38)]⟩] (by checked_rfl)

end Representatives11648

namespace Representatives11680


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 154), mark86, mark154, template271, [
      (EN.Certificate.SharedKeys.v02132, maskMove1)]⟩,
     ⟨(blockIndex 86), (blockIndex 155), mark86, mark155, template272, [
       (EN.Certificate.SharedKeys.v08638, maskMove39)]⟩,
     ⟨(blockIndex 86), (blockIndex 156), mark86, mark156, template271, [
       (EN.Certificate.SharedKeys.v02185, maskMove0)]⟩,
     ⟨(blockIndex 86), (blockIndex 157), mark86, mark157, template272, [
       (EN.Certificate.SharedKeys.v08565, maskMove38)]⟩,
     ⟨(blockIndex 86), (blockIndex 158), mark86, mark158, template271, [
       (EN.Certificate.SharedKeys.v02222, maskMove0)]⟩,
     ⟨(blockIndex 86), (blockIndex 159), mark86, mark159, template272, [
       (EN.Certificate.SharedKeys.v08611, maskMove38)]⟩,
     ⟨(blockIndex 86), (blockIndex 160), mark86, mark160, template271, [
       (EN.Certificate.SharedKeys.v02243, maskMove0)]⟩,
     ⟨(blockIndex 86), (blockIndex 161), mark86, mark161, template272, [
       (EN.Certificate.SharedKeys.v08645, maskMove38)]⟩,
     ⟨(blockIndex 86), (blockIndex 162), mark86, mark162, template271, [
       (EN.Certificate.SharedKeys.v02264, maskMove0)]⟩,
     ⟨(blockIndex 86), (blockIndex 163), mark86, mark163, template272, [
       (EN.Certificate.SharedKeys.v08652, maskMove38)]⟩,
     ⟨(blockIndex 86), (blockIndex 164), mark86, mark164, template272, [
       (EN.Certificate.SharedKeys.v08591, maskMove38)]⟩,
     ⟨(blockIndex 86), (blockIndex 165), mark86, mark165, template273, [
       (EN.Certificate.SharedKeys.v12397, maskMove40)]⟩,
     ⟨(blockIndex 86), (blockIndex 166), mark86, mark166, template273, [
       (EN.Certificate.SharedKeys.v12403, maskMove42)]⟩,
     ⟨(blockIndex 86), (blockIndex 167), mark86, mark167, template273, [
       (EN.Certificate.SharedKeys.v12367, maskMove40)]⟩,
     ⟨(blockIndex 86), (blockIndex 168), mark86, mark168, template273, [
       (EN.Certificate.SharedKeys.v12367, maskMove41)]⟩,
     ⟨(blockIndex 86), (blockIndex 169), mark86, mark169, template273, [
       (EN.Certificate.SharedKeys.v12430, maskMove40)]⟩,
     ⟨(blockIndex 86), (blockIndex 170), mark86, mark170, template273, [
       (EN.Certificate.SharedKeys.v12436, maskMove40)]⟩,
     ⟨(blockIndex 86), (blockIndex 171), mark86, mark171, template273, [
       (EN.Certificate.SharedKeys.v12442, maskMove40)]⟩,
     ⟨(blockIndex 86), (blockIndex 172), mark86, mark172, template273, [
       (EN.Certificate.SharedKeys.v12419, maskMove40)]⟩,
     ⟨(blockIndex 86), (blockIndex 173), mark86, mark173, template274, [
       (EN.Certificate.SharedKeys.v09870, maskMove44)]⟩,
     ⟨(blockIndex 86), (blockIndex 174), mark86, mark174, template274, [
       (EN.Certificate.SharedKeys.v09954, maskMove44)]⟩,
     ⟨(blockIndex 86), (blockIndex 175), mark86, mark175, template274, [
       (EN.Certificate.SharedKeys.v09968, maskMove44)]⟩,
     ⟨(blockIndex 86), (blockIndex 176), mark86, mark176, template274, [
       (EN.Certificate.SharedKeys.v09821, maskMove44)]⟩,
     ⟨(blockIndex 86), (blockIndex 177), mark86, mark177, template274, [
       (EN.Certificate.SharedKeys.v09947, maskMove44)]⟩,
     ⟨(blockIndex 86), (blockIndex 178), mark86, mark178, template274, [
       (EN.Certificate.SharedKeys.v09912, maskMove44)]⟩,
     ⟨(blockIndex 86), (blockIndex 179), mark86, mark179, template274, [
       (EN.Certificate.SharedKeys.v09961, maskMove44)]⟩,
     ⟨(blockIndex 86), (blockIndex 180), mark86, mark180, template274, [
       (EN.Certificate.SharedKeys.v09975, maskMove44)]⟩,
     ⟨(blockIndex 86), (blockIndex 181), mark86, mark181, template275, [
       (EN.Certificate.SharedKeys.v12658, maskMove46)]⟩,
     ⟨(blockIndex 86), (blockIndex 182), mark86, mark182, template275, [
       (EN.Certificate.SharedKeys.v12698, maskMove45)]⟩,
     ⟨(blockIndex 86), (blockIndex 183), mark86, mark183, template275, [
       (EN.Certificate.SharedKeys.v12725, maskMove46)]⟩,
     ⟨(blockIndex 86), (blockIndex 184), mark86, mark184, template275, [
       (EN.Certificate.SharedKeys.v12634, maskMove45)]⟩,
     ⟨(blockIndex 86), (blockIndex 185), mark86, mark185, template275, [
       (EN.Certificate.SharedKeys.v12608, maskMove46)]⟩] (by checked_rfl)

end Representatives11680

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11712


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 186), mark86, mark186, template275, [
      (EN.Certificate.SharedKeys.v12711, maskMove46)]⟩,
     ⟨(blockIndex 86), (blockIndex 187), mark86, mark187, template275, [
       (EN.Certificate.SharedKeys.v12679, maskMove46)]⟩,
     ⟨(blockIndex 86), (blockIndex 188), mark86, mark188, template275, [
       (EN.Certificate.SharedKeys.v12718, maskMove46)]⟩,
     ⟨(blockIndex 86), (blockIndex 189), mark86, mark189, template275, [
       (EN.Certificate.SharedKeys.v12729, maskMove46)]⟩,
     ⟨(blockIndex 86), (blockIndex 190), mark86, mark190, template276, [
       (EN.Certificate.SharedKeys.v09989, maskMove47)]⟩,
     ⟨(blockIndex 86), (blockIndex 191), mark86, mark191, template276, [
       (EN.Certificate.SharedKeys.v09884, maskMove47)]⟩,
     ⟨(blockIndex 86), (blockIndex 192), mark86, mark192, template276, [
       (EN.Certificate.SharedKeys.v10017, maskMove47)]⟩,
     ⟨(blockIndex 86), (blockIndex 193), mark86, mark193, template276, [
       (EN.Certificate.SharedKeys.v09835, maskMove47)]⟩,
     ⟨(blockIndex 86), (blockIndex 194), mark86, mark194, template276, [
       (EN.Certificate.SharedKeys.v10010, maskMove47)]⟩,
     ⟨(blockIndex 86), (blockIndex 195), mark86, mark195, template276, [
       (EN.Certificate.SharedKeys.v09961, maskMove47)]⟩,
     ⟨(blockIndex 86), (blockIndex 196), mark86, mark196, template276, [
       (EN.Certificate.SharedKeys.v09926, maskMove47)]⟩,
     ⟨(blockIndex 86), (blockIndex 197), mark86, mark197, template276, [
       (EN.Certificate.SharedKeys.v10024, maskMove47)]⟩,
     ⟨(blockIndex 86), (blockIndex 198), mark86, mark198, template277, [
       (EN.Certificate.SharedKeys.v12705, maskMove48)]⟩,
     ⟨(blockIndex 86), (blockIndex 199), mark86, mark199, template277, [
       (EN.Certificate.SharedKeys.v12665, maskMove49)]⟩,
     ⟨(blockIndex 86), (blockIndex 200), mark86, mark200, template277, [
       (EN.Certificate.SharedKeys.v12730, maskMove48)]⟩,
     ⟨(blockIndex 86), (blockIndex 201), mark86, mark201, template277, [
       (EN.Certificate.SharedKeys.v12641, maskMove48)]⟩,
     ⟨(blockIndex 86), (blockIndex 202), mark86, mark202, template277, [
       (EN.Certificate.SharedKeys.v12622, maskMove49)]⟩,
     ⟨(blockIndex 86), (blockIndex 203), mark86, mark203, template277, [
       (EN.Certificate.SharedKeys.v12736, maskMove49)]⟩,
     ⟨(blockIndex 86), (blockIndex 204), mark86, mark204, template277, [
       (EN.Certificate.SharedKeys.v12718, maskMove49)]⟩,
     ⟨(blockIndex 86), (blockIndex 205), mark86, mark205, template277, [
       (EN.Certificate.SharedKeys.v12690, maskMove49)]⟩,
     ⟨(blockIndex 86), (blockIndex 206), mark86, mark206, template277, [
       (EN.Certificate.SharedKeys.v12743, maskMove49)]⟩,
     ⟨(blockIndex 86), (blockIndex 207), mark86, mark207, template278, [
       (EN.Certificate.SharedKeys.v11009, maskMove50)]⟩,
     ⟨(blockIndex 86), (blockIndex 208), mark86, mark208, template278, [
       (EN.Certificate.SharedKeys.v11027, maskMove51)]⟩,
     ⟨(blockIndex 86), (blockIndex 209), mark86, mark209, template278, [
       (EN.Certificate.SharedKeys.v11059, maskMove50)]⟩,
     ⟨(blockIndex 86), (blockIndex 210), mark86, mark210, template278, [
       (EN.Certificate.SharedKeys.v10984, maskMove50)]⟩,
     ⟨(blockIndex 86), (blockIndex 211), mark86, mark211, template278, [
       (EN.Certificate.SharedKeys.v11048, maskMove50)]⟩,
     ⟨(blockIndex 86), (blockIndex 212), mark86, mark212, template278, [
       (EN.Certificate.SharedKeys.v11009, maskMove52)]⟩,
     ⟨(blockIndex 86), (blockIndex 213), mark86, mark213, template278, [
       (EN.Certificate.SharedKeys.v11054, maskMove50)]⟩,
     ⟨(blockIndex 86), (blockIndex 214), mark86, mark214, template278, [
       (EN.Certificate.SharedKeys.v11027, maskMove53)]⟩,
     ⟨(blockIndex 86), (blockIndex 215), mark86, mark215, template278, [
       (EN.Certificate.SharedKeys.v11059, maskMove52)]⟩,
     ⟨(blockIndex 86), (blockIndex 216), mark86, mark216, template279, [
       (EN.Certificate.SharedKeys.v13427, maskMove58)]⟩,
     ⟨(blockIndex 86), (blockIndex 217), mark86, mark217, template279, [
       (EN.Certificate.SharedKeys.v13437, maskMove59)]⟩] (by checked_rfl)

end Representatives11712

namespace Representatives11744


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 218), mark86, mark218, template279, [
      (EN.Certificate.SharedKeys.v13455, maskMove58)]⟩,
     ⟨(blockIndex 86), (blockIndex 219), mark86, mark219, template279, [
       (EN.Certificate.SharedKeys.v13412, maskMove54)]⟩,
     ⟨(blockIndex 86), (blockIndex 220), mark86, mark220, template279, [
       (EN.Certificate.SharedKeys.v13402, maskMove58)]⟩,
     ⟨(blockIndex 86), (blockIndex 221), mark86, mark221, template279, [
       (EN.Certificate.SharedKeys.v13444, maskMove58)]⟩,
     ⟨(blockIndex 86), (blockIndex 222), mark86, mark222, template279, [
       (EN.Certificate.SharedKeys.v13427, maskMove60)]⟩,
     ⟨(blockIndex 86), (blockIndex 223), mark86, mark223, template279, [
       (EN.Certificate.SharedKeys.v13450, maskMove58)]⟩,
     ⟨(blockIndex 86), (blockIndex 224), mark86, mark224, template279, [
       (EN.Certificate.SharedKeys.v13437, maskMove61)]⟩,
     ⟨(blockIndex 86), (blockIndex 225), mark86, mark225, template279, [
       (EN.Certificate.SharedKeys.v13455, maskMove60)]⟩,
     ⟨(blockIndex 86), (blockIndex 226), mark86, mark226, template280, [
       (EN.Certificate.SharedKeys.v12784, maskMove62)]⟩,
     ⟨(blockIndex 86), (blockIndex 227), mark86, mark227, template280, [
       (EN.Certificate.SharedKeys.v12788, maskMove63)]⟩,
     ⟨(blockIndex 86), (blockIndex 228), mark86, mark228, template280, [
       (EN.Certificate.SharedKeys.v12772, maskMove64)]⟩,
     ⟨(blockIndex 86), (blockIndex 229), mark86, mark229, template280, [
       (EN.Certificate.SharedKeys.v12795, maskMove64)]⟩,
     ⟨(blockIndex 86), (blockIndex 230), mark86, mark230, template280, [
       (EN.Certificate.SharedKeys.v12752, maskMove64)]⟩,
     ⟨(blockIndex 86), (blockIndex 231), mark86, mark231, template280, [
       (EN.Certificate.SharedKeys.v12758, maskMove64)]⟩,
     ⟨(blockIndex 86), (blockIndex 232), mark86, mark232, template280, [
       (EN.Certificate.SharedKeys.v12765, maskMove64)]⟩,
     ⟨(blockIndex 86), (blockIndex 233), mark86, mark233, template280, [
       (EN.Certificate.SharedKeys.v12779, maskMove64)]⟩,
     ⟨(blockIndex 86), (blockIndex 234), mark86, mark234, template281, [
       (EN.Certificate.SharedKeys.v12912, maskMove66)]⟩,
     ⟨(blockIndex 86), (blockIndex 235), mark86, mark235, template281, [
       (EN.Certificate.SharedKeys.v12919, maskMove67)]⟩,
     ⟨(blockIndex 86), (blockIndex 236), mark86, mark236, template281, [
       (EN.Certificate.SharedKeys.v12951, maskMove66)]⟩,
     ⟨(blockIndex 86), (blockIndex 237), mark86, mark237, template281, [
       (EN.Certificate.SharedKeys.v12865, maskMove66)]⟩,
     ⟨(blockIndex 86), (blockIndex 238), mark86, mark238, template281, [
       (EN.Certificate.SharedKeys.v13021, maskMove66)]⟩,
     ⟨(blockIndex 86), (blockIndex 239), mark86, mark239, template281, [
       (EN.Certificate.SharedKeys.v13008, maskMove66)]⟩,
     ⟨(blockIndex 86), (blockIndex 240), mark86, mark240, template281, [
       (EN.Certificate.SharedKeys.v13014, maskMove66)]⟩,
     ⟨(blockIndex 86), (blockIndex 241), mark86, mark241, template281, [
       (EN.Certificate.SharedKeys.v12976, maskMove66)]⟩,
     ⟨(blockIndex 86), (blockIndex 242), mark86, mark242, template281, [
       (EN.Certificate.SharedKeys.v12995, maskMove66)]⟩,
     ⟨(blockIndex 86), (blockIndex 243), mark86, mark243, template282, [
       (EN.Certificate.SharedKeys.v13501, maskMove68)]⟩,
     ⟨(blockIndex 86), (blockIndex 244), mark86, mark244, template282, [
       (EN.Certificate.SharedKeys.v13548, maskMove68)]⟩,
     ⟨(blockIndex 86), (blockIndex 245), mark86, mark245, template282, [
       (EN.Certificate.SharedKeys.v13581, maskMove68)]⟩,
     ⟨(blockIndex 86), (blockIndex 246), mark86, mark246, template282, [
       (EN.Certificate.SharedKeys.v13608, maskMove69)]⟩,
     ⟨(blockIndex 86), (blockIndex 247), mark86, mark247, template282, [
       (EN.Certificate.SharedKeys.v13602, maskMove68)]⟩,
     ⟨(blockIndex 86), (blockIndex 248), mark86, mark248, template282, [
       (EN.Certificate.SharedKeys.v13507, maskMove69)]⟩,
     ⟨(blockIndex 86), (blockIndex 249), mark86, mark249, template282, [
       (EN.Certificate.SharedKeys.v13614, maskMove68)]⟩] (by checked_rfl)

end Representatives11744

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11776


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 250), mark86, mark250, template282, [
      (EN.Certificate.SharedKeys.v13554, maskMove69)]⟩,
     ⟨(blockIndex 86), (blockIndex 251), mark86, mark251, template282, [
       (EN.Certificate.SharedKeys.v13587, maskMove69)]⟩,
     ⟨(blockIndex 86), (blockIndex 252), mark86, mark252, template283, [
       (EN.Certificate.SharedKeys.v13704, maskMove70)]⟩,
     ⟨(blockIndex 86), (blockIndex 253), mark86, mark253, template283, [
       (EN.Certificate.SharedKeys.v13751, maskMove70)]⟩,
     ⟨(blockIndex 86), (blockIndex 254), mark86, mark254, template283, [
       (EN.Certificate.SharedKeys.v13784, maskMove70)]⟩,
     ⟨(blockIndex 86), (blockIndex 255), mark86, mark255, template283, [
       (EN.Certificate.SharedKeys.v13652, maskMove70)]⟩,
     ⟨(blockIndex 86), (blockIndex 256), mark86, mark256, template283, [
       (EN.Certificate.SharedKeys.v13811, maskMove71)]⟩,
     ⟨(blockIndex 86), (blockIndex 257), mark86, mark257, template283, [
       (EN.Certificate.SharedKeys.v13805, maskMove70)]⟩,
     ⟨(blockIndex 86), (blockIndex 258), mark86, mark258, template283, [
       (EN.Certificate.SharedKeys.v13710, maskMove71)]⟩,
     ⟨(blockIndex 86), (blockIndex 259), mark86, mark259, template283, [
       (EN.Certificate.SharedKeys.v13817, maskMove70)]⟩,
     ⟨(blockIndex 86), (blockIndex 260), mark86, mark260, template283, [
       (EN.Certificate.SharedKeys.v13757, maskMove71)]⟩,
     ⟨(blockIndex 86), (blockIndex 261), mark86, mark261, template283, [
       (EN.Certificate.SharedKeys.v13790, maskMove71)]⟩,
     ⟨(blockIndex 86), (blockIndex 262), mark86, mark262, template284, [
       (EN.Certificate.SharedKeys.v13562, maskMove72)]⟩,
     ⟨(blockIndex 86), (blockIndex 263), mark86, mark263, template284, [
       (EN.Certificate.SharedKeys.v13515, maskMove72)]⟩,
     ⟨(blockIndex 86), (blockIndex 264), mark86, mark264, template284, [
       (EN.Certificate.SharedKeys.v13595, maskMove72)]⟩,
     ⟨(blockIndex 86), (blockIndex 265), mark86, mark265, template284, [
       (EN.Certificate.SharedKeys.v13613, maskMove73)]⟩,
     ⟨(blockIndex 86), (blockIndex 266), mark86, mark266, template284, [
       (EN.Certificate.SharedKeys.v13620, maskMove73)]⟩,
     ⟨(blockIndex 86), (blockIndex 267), mark86, mark267, template284, [
       (EN.Certificate.SharedKeys.v13614, maskMove72)]⟩,
     ⟨(blockIndex 86), (blockIndex 268), mark86, mark268, template284, [
       (EN.Certificate.SharedKeys.v13514, maskMove73)]⟩,
     ⟨(blockIndex 86), (blockIndex 269), mark86, mark269, template284, [
       (EN.Certificate.SharedKeys.v13561, maskMove73)]⟩,
     ⟨(blockIndex 86), (blockIndex 270), mark86, mark270, template284, [
       (EN.Certificate.SharedKeys.v13594, maskMove73)]⟩,
     ⟨(blockIndex 86), (blockIndex 271), mark86, mark271, template285, [
       (EN.Certificate.SharedKeys.v13765, maskMove74)]⟩,
     ⟨(blockIndex 86), (blockIndex 272), mark86, mark272, template285, [
       (EN.Certificate.SharedKeys.v13718, maskMove74)]⟩,
     ⟨(blockIndex 86), (blockIndex 273), mark86, mark273, template285, [
       (EN.Certificate.SharedKeys.v13798, maskMove74)]⟩,
     ⟨(blockIndex 86), (blockIndex 274), mark86, mark274, template285, [
       (EN.Certificate.SharedKeys.v13658, maskMove75)]⟩,
     ⟨(blockIndex 86), (blockIndex 275), mark86, mark275, template285, [
       (EN.Certificate.SharedKeys.v13816, maskMove75)]⟩,
     ⟨(blockIndex 86), (blockIndex 276), mark86, mark276, template285, [
       (EN.Certificate.SharedKeys.v13823, maskMove75)]⟩,
     ⟨(blockIndex 86), (blockIndex 277), mark86, mark277, template285, [
       (EN.Certificate.SharedKeys.v13817, maskMove74)]⟩,
     ⟨(blockIndex 86), (blockIndex 278), mark86, mark278, template285, [
       (EN.Certificate.SharedKeys.v13717, maskMove75)]⟩,
     ⟨(blockIndex 86), (blockIndex 279), mark86, mark279, template285, [
       (EN.Certificate.SharedKeys.v13764, maskMove75)]⟩,
     ⟨(blockIndex 86), (blockIndex 280), mark86, mark280, template285, [
       (EN.Certificate.SharedKeys.v13797, maskMove75)]⟩,
     ⟨(blockIndex 86), (blockIndex 281), mark86, mark281, template286, [
       (EN.Certificate.SharedKeys.v13994, maskMove76)]⟩] (by checked_rfl)

end Representatives11776

namespace Representatives11808


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 282), mark86, mark282, template286, [
      (EN.Certificate.SharedKeys.v14001, maskMove77)]⟩,
     ⟨(blockIndex 86), (blockIndex 283), mark86, mark283, template286, [
       (EN.Certificate.SharedKeys.v14020, maskMove76)]⟩,
     ⟨(blockIndex 86), (blockIndex 284), mark86, mark284, template286, [
       (EN.Certificate.SharedKeys.v14033, maskMove76)]⟩,
     ⟨(blockIndex 86), (blockIndex 285), mark86, mark285, template286, [
       (EN.Certificate.SharedKeys.v14040, maskMove76)]⟩,
     ⟨(blockIndex 86), (blockIndex 286), mark86, mark286, template286, [
       (EN.Certificate.SharedKeys.v13883, maskMove76)]⟩,
     ⟨(blockIndex 86), (blockIndex 287), mark86, mark287, template286, [
       (EN.Certificate.SharedKeys.v14047, maskMove76)]⟩,
     ⟨(blockIndex 86), (blockIndex 288), mark86, mark288, template286, [
       (EN.Certificate.SharedKeys.v13890, maskMove77)]⟩,
     ⟨(blockIndex 86), (blockIndex 289), mark86, mark289, template286, [
       (EN.Certificate.SharedKeys.v13928, maskMove76)]⟩,
     ⟨(blockIndex 86), (blockIndex 290), mark86, mark290, template286, [
       (EN.Certificate.SharedKeys.v13960, maskMove76)]⟩,
     ⟨(blockIndex 86), (blockIndex 291), mark86, mark291, template287, [
       (EN.Certificate.SharedKeys.v14270, maskMove78)]⟩,
     ⟨(blockIndex 86), (blockIndex 292), mark86, mark292, template287, [
       (EN.Certificate.SharedKeys.v14277, maskMove79)]⟩,
     ⟨(blockIndex 86), (blockIndex 293), mark86, mark293, template287, [
       (EN.Certificate.SharedKeys.v14296, maskMove78)]⟩,
     ⟨(blockIndex 86), (blockIndex 294), mark86, mark294, template287, [
       (EN.Certificate.SharedKeys.v14097, maskMove78)]⟩,
     ⟨(blockIndex 86), (blockIndex 295), mark86, mark295, template287, [
       (EN.Certificate.SharedKeys.v14309, maskMove78)]⟩,
     ⟨(blockIndex 86), (blockIndex 296), mark86, mark296, template287, [
       (EN.Certificate.SharedKeys.v14316, maskMove78)]⟩,
     ⟨(blockIndex 86), (blockIndex 297), mark86, mark297, template287, [
       (EN.Certificate.SharedKeys.v14159, maskMove78)]⟩,
     ⟨(blockIndex 86), (blockIndex 298), mark86, mark298, template287, [
       (EN.Certificate.SharedKeys.v14323, maskMove78)]⟩,
     ⟨(blockIndex 86), (blockIndex 299), mark86, mark299, template287, [
       (EN.Certificate.SharedKeys.v14166, maskMove79)]⟩,
     ⟨(blockIndex 86), (blockIndex 300), mark86, mark300, template287, [
       (EN.Certificate.SharedKeys.v14204, maskMove78)]⟩,
     ⟨(blockIndex 86), (blockIndex 301), mark86, mark301, template287, [
       (EN.Certificate.SharedKeys.v14236, maskMove78)]⟩,
     ⟨(blockIndex 87), (blockIndex 87), mark87, mark87, template288, [
       (EN.Certificate.SharedKeys.v16466, maskMove210), (EN.Certificate.SharedKeys.v24286,
       maskMove950)]⟩,
     ⟨(blockIndex 87), (blockIndex 89), mark87, mark89, template288, [
       (EN.Certificate.SharedKeys.v16467, maskMove210), (EN.Certificate.SharedKeys.v24287,
       maskMove950)]⟩,
     ⟨(blockIndex 87), (blockIndex 90), mark87, mark90, template288, [
       (EN.Certificate.SharedKeys.v16468, maskMove211), (EN.Certificate.SharedKeys.v24282,
       maskMove951)]⟩,
     ⟨(blockIndex 87), (blockIndex 91), mark87, mark91, template290, [
       (EN.Certificate.SharedKeys.v17240, maskMove213), (EN.Certificate.SharedKeys.v24337,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 92), mark87, mark92, template290, [
       (EN.Certificate.SharedKeys.v17241, maskMove214), (EN.Certificate.SharedKeys.v24338,
       maskMove953)]⟩,
     ⟨(blockIndex 87), (blockIndex 93), mark87, mark93, template290, [
       (EN.Certificate.SharedKeys.v17243, maskMove215), (EN.Certificate.SharedKeys.v24344,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 94), mark87, mark94, template290, [
       (EN.Certificate.SharedKeys.v17242, maskMove215), (EN.Certificate.SharedKeys.v24329,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 95), mark87, mark95, template290, [
       (EN.Certificate.SharedKeys.v17244, maskMove215), (EN.Certificate.SharedKeys.v24357,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 96), mark87, mark96, template290, [
       (EN.Certificate.SharedKeys.v17236, maskMove215), (EN.Certificate.SharedKeys.v24353,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 97), mark87, mark97, template290, [
       (EN.Certificate.SharedKeys.v17237, maskMove215), (EN.Certificate.SharedKeys.v24354,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 98), mark87, mark98, template290, [
       (EN.Certificate.SharedKeys.v17238, maskMove215), (EN.Certificate.SharedKeys.v24349,
       maskMove952)]⟩,
     ⟨(blockIndex 87), (blockIndex 99), mark87, mark99, template291, [
       (EN.Certificate.SharedKeys.v18516, maskMove218), (EN.Certificate.SharedKeys.v26722,
       maskMove958)]⟩] (by checked_rfl)

end Representatives11808

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives11840


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 100), mark87, mark100, template291, [
      (EN.Certificate.SharedKeys.v18517, maskMove218), (EN.Certificate.SharedKeys.v26731,
      maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 101), mark87, mark101, template291, [
       (EN.Certificate.SharedKeys.v18518, maskMove218), (EN.Certificate.SharedKeys.v26739,
       maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 102), mark87, mark102, template291, [
       (EN.Certificate.SharedKeys.v18519, maskMove218), (EN.Certificate.SharedKeys.v26757,
       maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 103), mark87, mark103, template291, [
       (EN.Certificate.SharedKeys.v18512, maskMove218), (EN.Certificate.SharedKeys.v26752,
       maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 104), mark87, mark104, template291, [
       (EN.Certificate.SharedKeys.v18520, maskMove218), (EN.Certificate.SharedKeys.v26755,
       maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 105), mark87, mark105, template291, [
       (EN.Certificate.SharedKeys.v18513, maskMove218), (EN.Certificate.SharedKeys.v26753,
       maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 106), mark87, mark106, template291, [
       (EN.Certificate.SharedKeys.v18514, maskMove218), (EN.Certificate.SharedKeys.v26746,
       maskMove958)]⟩,
     ⟨(blockIndex 87), (blockIndex 107), mark87, mark107, template292, [
       (EN.Certificate.SharedKeys.v19338, maskMove220), (EN.Certificate.SharedKeys.v26854,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 108), mark87, mark108, template292, [
       (EN.Certificate.SharedKeys.v19339, maskMove222), (EN.Certificate.SharedKeys.v26863,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 109), mark87, mark109, template292, [
       (EN.Certificate.SharedKeys.v19340, maskMove222), (EN.Certificate.SharedKeys.v26871,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 110), mark87, mark110, template292, [
       (EN.Certificate.SharedKeys.v19339, maskMove223), (EN.Certificate.SharedKeys.v26844,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 111), mark87, mark111, template292, [
       (EN.Certificate.SharedKeys.v19341, maskMove222), (EN.Certificate.SharedKeys.v26889,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 112), mark87, mark112, template292, [
       (EN.Certificate.SharedKeys.v19335, maskMove222), (EN.Certificate.SharedKeys.v26884,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 113), mark87, mark113, template292, [
       (EN.Certificate.SharedKeys.v19341, maskMove223), (EN.Certificate.SharedKeys.v26887,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 114), mark87, mark114, template292, [
       (EN.Certificate.SharedKeys.v19336, maskMove222), (EN.Certificate.SharedKeys.v26885,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 115), mark87, mark115, template292, [
       (EN.Certificate.SharedKeys.v19336, maskMove223), (EN.Certificate.SharedKeys.v26878,
       maskMove960)]⟩,
     ⟨(blockIndex 87), (blockIndex 116), mark87, mark116, template293, [
       (EN.Certificate.SharedKeys.v18525, maskMove236), (EN.Certificate.SharedKeys.v26732,
       maskMove968)]⟩,
     ⟨(blockIndex 87), (blockIndex 117), mark87, mark117, template293, [
       (EN.Certificate.SharedKeys.v18524, maskMove236), (EN.Certificate.SharedKeys.v26723,
       maskMove968)]⟩,
     ⟨(blockIndex 87), (blockIndex 118), mark87, mark118, template293, [
       (EN.Certificate.SharedKeys.v18526, maskMove236), (EN.Certificate.SharedKeys.v26740,
       maskMove968)]⟩,
     ⟨(blockIndex 87), (blockIndex 119), mark87, mark119, template293, [
       (EN.Certificate.SharedKeys.v18527, maskMove236), (EN.Certificate.SharedKeys.v26762,
       maskMove968)]⟩,
     ⟨(blockIndex 87), (blockIndex 120), mark87, mark120, template293, [
       (EN.Certificate.SharedKeys.v18521, maskMove236), (EN.Certificate.SharedKeys.v26758,
       maskMove968)]⟩,
     ⟨(blockIndex 87), (blockIndex 121), mark87, mark121, template293, [
       (EN.Certificate.SharedKeys.v18513, maskMove236), (EN.Certificate.SharedKeys.v26753,
       maskMove968)]⟩,
     ⟨(blockIndex 87), (blockIndex 122), mark87, mark122, template293, [
       (EN.Certificate.SharedKeys.v18528, maskMove236), (EN.Certificate.SharedKeys.v26760,
       maskMove968)]⟩,
     ⟨(blockIndex 87), (blockIndex 123), mark87, mark123, template293, [
       (EN.Certificate.SharedKeys.v18522, maskMove236), (EN.Certificate.SharedKeys.v26747,
       maskMove968)]⟩,
     ⟨(blockIndex 87), (blockIndex 124), mark87, mark124, template294, [
       (EN.Certificate.SharedKeys.v19345, maskMove238), (EN.Certificate.SharedKeys.v26864,
       maskMove970)]⟩,
     ⟨(blockIndex 87), (blockIndex 125), mark87, mark125, template294, [
       (EN.Certificate.SharedKeys.v19339, maskMove238), (EN.Certificate.SharedKeys.v26855,
       maskMove970)]⟩,
     ⟨(blockIndex 87), (blockIndex 126), mark87, mark126, template294, [
       (EN.Certificate.SharedKeys.v19347, maskMove240), (EN.Certificate.SharedKeys.v26872,
       maskMove970)]⟩,
     ⟨(blockIndex 87), (blockIndex 127), mark87, mark127, template294, [
       (EN.Certificate.SharedKeys.v19346, maskMove239), (EN.Certificate.SharedKeys.v26845,
       maskMove970)]⟩,
     ⟨(blockIndex 87), (blockIndex 128), mark87, mark128, template294, [
       (EN.Certificate.SharedKeys.v19348, maskMove240), (EN.Certificate.SharedKeys.v26894,
       maskMove970)]⟩,
     ⟨(blockIndex 87), (blockIndex 129), mark87, mark129, template294, [
       (EN.Certificate.SharedKeys.v19342, maskMove240), (EN.Certificate.SharedKeys.v26890,
       maskMove970)]⟩,
     ⟨(blockIndex 87), (blockIndex 130), mark87, mark130, template294, [
       (EN.Certificate.SharedKeys.v19336, maskMove240), (EN.Certificate.SharedKeys.v26885,
       maskMove970)]⟩,
     ⟨(blockIndex 87), (blockIndex 131), mark87, mark131, template294, [
       (EN.Certificate.SharedKeys.v19349, maskMove240), (EN.Certificate.SharedKeys.v26892,
       maskMove970)]⟩] (by checked_rfl)

end Representatives11840

namespace Representatives11872


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 87), (blockIndex 132), mark87, mark132, template294, [
      (EN.Certificate.SharedKeys.v19343, maskMove240), (EN.Certificate.SharedKeys.v26879,
      maskMove970)]⟩,
     ⟨(blockIndex 87), (blockIndex 133), mark87, mark133, template295, [
       (EN.Certificate.SharedKeys.v22582, maskMove248), (EN.Certificate.SharedKeys.v30752,
       maskMove985)]⟩,
     ⟨(blockIndex 87), (blockIndex 134), mark87, mark134, template295, [
       (EN.Certificate.SharedKeys.v22583, maskMove248), (EN.Certificate.SharedKeys.v30753,
       maskMove987)]⟩,
     ⟨(blockIndex 87), (blockIndex 135), mark87, mark135, template295, [
       (EN.Certificate.SharedKeys.v22584, maskMove248), (EN.Certificate.SharedKeys.v30758,
       maskMove985)]⟩,
     ⟨(blockIndex 87), (blockIndex 136), mark87, mark136, template295, [
       (EN.Certificate.SharedKeys.v22585, maskMove248), (EN.Certificate.SharedKeys.v30771,
       maskMove985)]⟩,
     ⟨(blockIndex 87), (blockIndex 137), mark87, mark137, template295, [
       (EN.Certificate.SharedKeys.v22578, maskMove248), (EN.Certificate.SharedKeys.v30765,
       maskMove985)]⟩,
     ⟨(blockIndex 87), (blockIndex 138), mark87, mark138, template295, [
       (EN.Certificate.SharedKeys.v22586, maskMove248), (EN.Certificate.SharedKeys.v30768,
       maskMove985)]⟩,
     ⟨(blockIndex 87), (blockIndex 139), mark87, mark139, template295, [
       (EN.Certificate.SharedKeys.v22579, maskMove248), (EN.Certificate.SharedKeys.v30766,
       maskMove985)]⟩,
     ⟨(blockIndex 87), (blockIndex 140), mark87, mark140, template295, [
       (EN.Certificate.SharedKeys.v22587, maskMove248), (EN.Certificate.SharedKeys.v30769,
       maskMove985)]⟩,
     ⟨(blockIndex 87), (blockIndex 141), mark87, mark141, template295, [
       (EN.Certificate.SharedKeys.v22580, maskMove248), (EN.Certificate.SharedKeys.v30762,
       maskMove985)]⟩,
     ⟨(blockIndex 87), (blockIndex 142), mark87, mark142, template296, [
       (EN.Certificate.SharedKeys.v23172, maskMove252), (EN.Certificate.SharedKeys.v30792,
       maskMove991)]⟩,
     ⟨(blockIndex 87), (blockIndex 143), mark87, mark143, template296, [
       (EN.Certificate.SharedKeys.v23173, maskMove254), (EN.Certificate.SharedKeys.v30793,
       maskMove992)]⟩,
     ⟨(blockIndex 87), (blockIndex 144), mark87, mark144, template296, [
       (EN.Certificate.SharedKeys.v23174, maskMove256), (EN.Certificate.SharedKeys.v30800,
       maskMove991)]⟩,
     ⟨(blockIndex 87), (blockIndex 145), mark87, mark145, template296, [
       (EN.Certificate.SharedKeys.v23173, maskMove255), (EN.Certificate.SharedKeys.v30782,
       maskMove991)]⟩,
     ⟨(blockIndex 87), (blockIndex 146), mark87, mark146, template296, [
       (EN.Certificate.SharedKeys.v23175, maskMove256), (EN.Certificate.SharedKeys.v30823,
       maskMove991)]⟩,
     ⟨(blockIndex 87), (blockIndex 147), mark87, mark147, template296, [
       (EN.Certificate.SharedKeys.v23169, maskMove256), (EN.Certificate.SharedKeys.v30820,
       maskMove991)]⟩,
     ⟨(blockIndex 87), (blockIndex 148), mark87, mark148, template296, [
       (EN.Certificate.SharedKeys.v23175, maskMove257), (EN.Certificate.SharedKeys.v30812,
       maskMove991)]⟩,
     ⟨(blockIndex 87), (blockIndex 149), mark87, mark149, template296, [
       (EN.Certificate.SharedKeys.v23170, maskMove256), (EN.Certificate.SharedKeys.v30821,
       maskMove991)]⟩,
     ⟨(blockIndex 87), (blockIndex 150), mark87, mark150, template296, [
       (EN.Certificate.SharedKeys.v23176, maskMove256), (EN.Certificate.SharedKeys.v30813,
       maskMove992)]⟩,
     ⟨(blockIndex 87), (blockIndex 151), mark87, mark151, template296, [
       (EN.Certificate.SharedKeys.v23170, maskMove257), (EN.Certificate.SharedKeys.v30806,
       maskMove991)]⟩,
     ⟨(blockIndex 87), (blockIndex 152), mark87, mark152, template297, [
       (EN.Certificate.SharedKeys.v05842, maskMove16)]⟩,
     ⟨(blockIndex 87), (blockIndex 153), mark87, mark153, template298, [
       (EN.Certificate.SharedKeys.v21908, maskMove359), (EN.Certificate.SharedKeys.v31302,
       maskMove1112)]⟩,
     ⟨(blockIndex 87), (blockIndex 154), mark87, mark154, template297, [
       (EN.Certificate.SharedKeys.v05847, maskMove17)]⟩,
     ⟨(blockIndex 87), (blockIndex 155), mark87, mark155, template298, [
       (EN.Certificate.SharedKeys.v21909, maskMove359), (EN.Certificate.SharedKeys.v31303,
       maskMove1113)]⟩,
     ⟨(blockIndex 87), (blockIndex 156), mark87, mark156, template297, [
       (EN.Certificate.SharedKeys.v05852, maskMove18)]⟩,
     ⟨(blockIndex 87), (blockIndex 157), mark87, mark157, template298, [
       (EN.Certificate.SharedKeys.v21906, maskMove359), (EN.Certificate.SharedKeys.v31304,
       maskMove1114)]⟩,
     ⟨(blockIndex 87), (blockIndex 158), mark87, mark158, template297, [
       (EN.Certificate.SharedKeys.v05859, maskMove18)]⟩,
     ⟨(blockIndex 87), (blockIndex 159), mark87, mark159, template298, [
       (EN.Certificate.SharedKeys.v21910, maskMove359), (EN.Certificate.SharedKeys.v31305,
       maskMove1114)]⟩,
     ⟨(blockIndex 87), (blockIndex 160), mark87, mark160, template297, [
       (EN.Certificate.SharedKeys.v05823, maskMove18)]⟩,
     ⟨(blockIndex 87), (blockIndex 161), mark87, mark161, template298, [
       (EN.Certificate.SharedKeys.v21903, maskMove359), (EN.Certificate.SharedKeys.v31299,
       maskMove1114)]⟩,
     ⟨(blockIndex 87), (blockIndex 162), mark87, mark162, template297, [
       (EN.Certificate.SharedKeys.v05830, maskMove18)]⟩,
     ⟨(blockIndex 87), (blockIndex 163), mark87, mark163, template298, [
       (EN.Certificate.SharedKeys.v21904, maskMove359), (EN.Certificate.SharedKeys.v31300,
       maskMove1114)]⟩] (by checked_rfl)

end Representatives11872

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end
