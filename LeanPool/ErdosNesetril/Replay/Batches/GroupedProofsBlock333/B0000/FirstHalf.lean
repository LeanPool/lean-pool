/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block333.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock333FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock333MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock333TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007930
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock333.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0000


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v01694, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v01710, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), mark0, mark3, template0, [
       (EN.Certificate.SharedKeys.v01726, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), mark0, mark4, template0, [
       (EN.Certificate.SharedKeys.v01738, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), mark0, mark6, template1, [
       (EN.Certificate.SharedKeys.v01705, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), mark0, mark7, template2, [
       (EN.Certificate.SharedKeys.v04318, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), mark0, mark8, template1, [
       (EN.Certificate.SharedKeys.v01721, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), mark0, mark9, template2, [
       (EN.Certificate.SharedKeys.v04324, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), mark0, mark12, template2, [
       (EN.Certificate.SharedKeys.v04330, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), mark0, mark13, template1, [
       (EN.Certificate.SharedKeys.v01733, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), mark0, mark14, template2, [
       (EN.Certificate.SharedKeys.v04336, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), mark0, mark15, template1, [
       (EN.Certificate.SharedKeys.v01745, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), mark0, mark16, template2, [
       (EN.Certificate.SharedKeys.v04342, maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), mark0, mark19, template3, [
       (EN.Certificate.SharedKeys.v01701, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), mark0, mark20, template4, [
       (EN.Certificate.SharedKeys.v04360, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), mark0, mark21, template3, [
       (EN.Certificate.SharedKeys.v01717, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), mark0, mark22, template4, [
       (EN.Certificate.SharedKeys.v04366, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), mark0, mark25, template3, [
       (EN.Certificate.SharedKeys.v01733, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), mark0, mark26, template4, [
       (EN.Certificate.SharedKeys.v04336, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), mark0, mark27, template3, [
       (EN.Certificate.SharedKeys.v01745, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), mark0, mark28, template4, [
       (EN.Certificate.SharedKeys.v04342, maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), mark0, mark31, template4, [
       (EN.Certificate.SharedKeys.v04354, maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 32), mark0, mark32, template5, [
       (EN.Certificate.SharedKeys.v04448, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), mark0, mark33, template5, [
       (EN.Certificate.SharedKeys.v04453, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), mark0, mark35, template5, [
       (EN.Certificate.SharedKeys.v04453, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), mark0, mark36, template5, [
       (EN.Certificate.SharedKeys.v04458, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), mark0, mark37, template5, [
       (EN.Certificate.SharedKeys.v04462, maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), mark0, mark39, template5, [
       (EN.Certificate.SharedKeys.v04462, maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), mark0, mark40, template6, [
       (EN.Certificate.SharedKeys.v01698, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template7, [
       (EN.Certificate.SharedKeys.v07407, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), mark0, mark42, template6, [
       (EN.Certificate.SharedKeys.v01713, maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), mark0, mark43, template7, [
       (EN.Certificate.SharedKeys.v07413, maskMove29)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end Representatives0000

namespace Representatives0032


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template6, [
      (EN.Certificate.SharedKeys.v01730, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template7, [
       (EN.Certificate.SharedKeys.v07420, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), mark0, mark48, template6, [
       (EN.Certificate.SharedKeys.v01741, maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), mark0, mark49, template7, [
       (EN.Certificate.SharedKeys.v07425, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), mark0, mark52, template7, [
       (EN.Certificate.SharedKeys.v07432, maskMove29)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), mark0, mark53, template8, [
       (EN.Certificate.SharedKeys.v07711, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), mark0, mark54, template8, [
       (EN.Certificate.SharedKeys.v07723, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), mark0, mark56, template8, [
       (EN.Certificate.SharedKeys.v07717, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), mark0, mark57, template8, [
       (EN.Certificate.SharedKeys.v07730, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), mark0, mark58, template8, [
       (EN.Certificate.SharedKeys.v07736, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), mark0, mark60, template8, [
       (EN.Certificate.SharedKeys.v07743, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), mark0, mark61, template9, [
       (EN.Certificate.SharedKeys.v07822, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), mark0, mark62, template9, [
       (EN.Certificate.SharedKeys.v07828, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), mark0, mark64, template9, [
       (EN.Certificate.SharedKeys.v07730, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), mark0, mark65, template9, [
       (EN.Certificate.SharedKeys.v07794, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), mark0, mark67, template9, [
       (EN.Certificate.SharedKeys.v07762, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), mark0, mark68, template9, [
       (EN.Certificate.SharedKeys.v07835, maskMove33)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), mark0, mark69, template10, [
       (EN.Certificate.SharedKeys.v08067, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), mark0, mark70, template10, [
       (EN.Certificate.SharedKeys.v08078, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), mark0, mark72, template10, [
       (EN.Certificate.SharedKeys.v08073, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), mark0, mark73, template10, [
       (EN.Certificate.SharedKeys.v08085, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), mark0, mark74, template10, [
       (EN.Certificate.SharedKeys.v08094, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), mark0, mark76, template10, [
       (EN.Certificate.SharedKeys.v08090, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), mark0, mark77, template10, [
       (EN.Certificate.SharedKeys.v08101, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 78), mark0, mark78, template11, [
       (EN.Certificate.SharedKeys.v01695, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), mark0, mark79, template12, [
       (EN.Certificate.SharedKeys.v07438, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), mark0, mark80, template11, [
       (EN.Certificate.SharedKeys.v01713, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 81), mark0, mark81, template12, [
       (EN.Certificate.SharedKeys.v07413, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 82), mark0, mark82, template11, [
       (EN.Certificate.SharedKeys.v01711, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), mark0, mark83, template12, [
       (EN.Certificate.SharedKeys.v07445, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 84), mark0, mark84, template11, [
       (EN.Certificate.SharedKeys.v01727, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 85), mark0, mark85, template12, [
       (EN.Certificate.SharedKeys.v07451, maskMove39)]⟩] (by checked_rfl)

end Representatives0032

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0064


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 86), mark0, mark86, template11, [
      (EN.Certificate.SharedKeys.v01741, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 87), mark0, mark87, template12, [
       (EN.Certificate.SharedKeys.v07425, maskMove41)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), mark0, mark88, template11, [
       (EN.Certificate.SharedKeys.v01739, maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 89), mark0, mark89, template12, [
       (EN.Certificate.SharedKeys.v07457, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 90), mark0, mark90, template12, [
       (EN.Certificate.SharedKeys.v07462, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 91), mark0, mark91, template13, [
       (EN.Certificate.SharedKeys.v07781, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 92), mark0, mark92, template13, [
       (EN.Certificate.SharedKeys.v07723, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 93), mark0, mark93, template13, [
       (EN.Certificate.SharedKeys.v07788, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 94), mark0, mark94, template13, [
       (EN.Certificate.SharedKeys.v07755, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 95), mark0, mark95, template13, [
       (EN.Certificate.SharedKeys.v07801, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 96), mark0, mark96, template13, [
       (EN.Certificate.SharedKeys.v07794, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 97), mark0, mark97, template13, [
       (EN.Certificate.SharedKeys.v07808, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 98), mark0, mark98, template13, [
       (EN.Certificate.SharedKeys.v07815, maskMove43)]⟩,
     ⟨(blockIndex 0), (blockIndex 99), mark0, mark99, template14, [
       (EN.Certificate.SharedKeys.v07841, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 100), mark0, mark100, template14, [
       (EN.Certificate.SharedKeys.v07828, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 101), mark0, mark101, template14, [
       (EN.Certificate.SharedKeys.v07848, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 102), mark0, mark102, template14, [
       (EN.Certificate.SharedKeys.v07801, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 103), mark0, mark103, template14, [
       (EN.Certificate.SharedKeys.v07736, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 104), mark0, mark104, template14, [
       (EN.Certificate.SharedKeys.v07808, maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 105), mark0, mark105, template14, [
       (EN.Certificate.SharedKeys.v07768, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 106), mark0, mark106, template14, [
       (EN.Certificate.SharedKeys.v07854, maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 107), mark0, mark107, template15, [
       (EN.Certificate.SharedKeys.v08107, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 108), mark0, mark108, template15, [
       (EN.Certificate.SharedKeys.v08078, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 109), mark0, mark109, template15, [
       (EN.Certificate.SharedKeys.v08113, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 110), mark0, mark110, template15, [
       (EN.Certificate.SharedKeys.v08078, maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 111), mark0, mark111, template15, [
       (EN.Certificate.SharedKeys.v08118, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 112), mark0, mark112, template15, [
       (EN.Certificate.SharedKeys.v08094, maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 113), mark0, mark113, template15, [
       (EN.Certificate.SharedKeys.v08123, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 114), mark0, mark114, template15, [
       (EN.Certificate.SharedKeys.v08094, maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 115), mark0, mark115, template15, [
       (EN.Certificate.SharedKeys.v08127, maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), mark0, mark116, template16, [
       (EN.Certificate.SharedKeys.v10929, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), mark0, mark117, template16, [
       (EN.Certificate.SharedKeys.v10933, maskMove53)]⟩] (by checked_rfl)

end Representatives0064

namespace Representatives0096


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 118), mark0, mark118, template16, [
      (EN.Certificate.SharedKeys.v10939, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), mark0, mark119, template16, [
       (EN.Certificate.SharedKeys.v10933, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 120), mark0, mark120, template16, [
       (EN.Certificate.SharedKeys.v10946, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), mark0, mark121, template16, [
       (EN.Certificate.SharedKeys.v10949, maskMove53)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), mark0, mark122, template16, [
       (EN.Certificate.SharedKeys.v10939, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 123), mark0, mark123, template16, [
       (EN.Certificate.SharedKeys.v10949, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), mark0, mark124, template17, [
       (EN.Certificate.SharedKeys.v11115, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), mark0, mark125, template17, [
       (EN.Certificate.SharedKeys.v11122, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 126), mark0, mark126, template17, [
       (EN.Certificate.SharedKeys.v11128, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), mark0, mark127, template17, [
       (EN.Certificate.SharedKeys.v11082, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 128), mark0, mark128, template17, [
       (EN.Certificate.SharedKeys.v11135, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), mark0, mark129, template17, [
       (EN.Certificate.SharedKeys.v11142, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), mark0, mark130, template17, [
       (EN.Certificate.SharedKeys.v11149, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), mark0, mark131, template17, [
       (EN.Certificate.SharedKeys.v11156, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 132), mark0, mark132, template17, [
       (EN.Certificate.SharedKeys.v11163, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 133), mark0, mark133, template18, [
       (EN.Certificate.SharedKeys.v11196, maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 134), mark0, mark134, template18, [
       (EN.Certificate.SharedKeys.v11203, maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 135), mark0, mark135, template18, [
       (EN.Certificate.SharedKeys.v11209, maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 136), mark0, mark136, template18, [
       (EN.Certificate.SharedKeys.v11135, maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 137), mark0, mark137, template18, [
       (EN.Certificate.SharedKeys.v11142, maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 138), mark0, mark138, template18, [
       (EN.Certificate.SharedKeys.v11176, maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 139), mark0, mark139, template18, [
       (EN.Certificate.SharedKeys.v11095, maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 140), mark0, mark140, template18, [
       (EN.Certificate.SharedKeys.v11216, maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 141), mark0, mark141, template18, [
       (EN.Certificate.SharedKeys.v11223, maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), mark0, mark142, template19, [
       (EN.Certificate.SharedKeys.v11525, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 143), mark0, mark143, template19, [
       (EN.Certificate.SharedKeys.v11532, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 144), mark0, mark144, template19, [
       (EN.Certificate.SharedKeys.v11538, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), mark0, mark145, template19, [
       (EN.Certificate.SharedKeys.v11487, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 146), mark0, mark146, template19, [
       (EN.Certificate.SharedKeys.v11545, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 147), mark0, mark147, template19, [
       (EN.Certificate.SharedKeys.v11551, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 148), mark0, mark148, template19, [
       (EN.Certificate.SharedKeys.v11556, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), mark0, mark149, template19, [
       (EN.Certificate.SharedKeys.v11505, maskMove67)]⟩] (by checked_rfl)

end Representatives0096

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0128


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 150), mark0, mark150, template19, [
      (EN.Certificate.SharedKeys.v11563, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 151), mark0, mark151, template19, [
       (EN.Certificate.SharedKeys.v11570, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 226), mark0, mark226, template20, [
       (EN.Certificate.SharedKeys.v10956, maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 227), mark0, mark227, template20, [
       (EN.Certificate.SharedKeys.v10939, maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 229), mark0, mark229, template20, [
       (EN.Certificate.SharedKeys.v10962, maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 230), mark0, mark230, template20, [
       (EN.Certificate.SharedKeys.v10949, maskMove90)]⟩,
     ⟨(blockIndex 0), (blockIndex 232), mark0, mark232, template20, [
       (EN.Certificate.SharedKeys.v10967, maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 234), mark0, mark234, template21, [
       (EN.Certificate.SharedKeys.v11170, maskMove93)]⟩,
     ⟨(blockIndex 0), (blockIndex 235), mark0, mark235, template21, [
       (EN.Certificate.SharedKeys.v11128, maskMove93)]⟩,
     ⟨(blockIndex 0), (blockIndex 237), mark0, mark237, template21, [
       (EN.Certificate.SharedKeys.v11089, maskMove93)]⟩,
     ⟨(blockIndex 0), (blockIndex 238), mark0, mark238, template21, [
       (EN.Certificate.SharedKeys.v11183, maskMove93)]⟩,
     ⟨(blockIndex 0), (blockIndex 239), mark0, mark239, template21, [
       (EN.Certificate.SharedKeys.v11176, maskMove93)]⟩,
     ⟨(blockIndex 0), (blockIndex 241), mark0, mark241, template21, [
       (EN.Certificate.SharedKeys.v11189, maskMove93)]⟩,
     ⟨(blockIndex 0), (blockIndex 243), mark0, mark243, template22, [
       (EN.Certificate.SharedKeys.v11230, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 244), mark0, mark244, template22, [
       (EN.Certificate.SharedKeys.v11209, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 246), mark0, mark246, template22, [
       (EN.Certificate.SharedKeys.v11183, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 247), mark0, mark247, template22, [
       (EN.Certificate.SharedKeys.v11149, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 249), mark0, mark249, template22, [
       (EN.Certificate.SharedKeys.v11102, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 250), mark0, mark250, template22, [
       (EN.Certificate.SharedKeys.v11236, maskMove94)]⟩,
     ⟨(blockIndex 0), (blockIndex 252), mark0, mark252, template23, [
       (EN.Certificate.SharedKeys.v11577, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 253), mark0, mark253, template23, [
       (EN.Certificate.SharedKeys.v11538, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 255), mark0, mark255, template23, [
       (EN.Certificate.SharedKeys.v11494, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 256), mark0, mark256, template23, [
       (EN.Certificate.SharedKeys.v11583, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 257), mark0, mark257, template23, [
       (EN.Certificate.SharedKeys.v11556, maskMove97)]⟩,
     ⟨(blockIndex 0), (blockIndex 259), mark0, mark259, template23, [
       (EN.Certificate.SharedKeys.v11512, maskMove97)]⟩,
     ⟨(blockIndex 0), (blockIndex 260), mark0, mark260, template23, [
       (EN.Certificate.SharedKeys.v11588, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 262), mark0, mark262, template24, [
       (EN.Certificate.SharedKeys.v11761, maskMove106)]⟩,
     ⟨(blockIndex 0), (blockIndex 263), mark0, mark263, template24, [
       (EN.Certificate.SharedKeys.v11764, maskMove98)]⟩,
     ⟨(blockIndex 0), (blockIndex 265), mark0, mark265, template24, [
       (EN.Certificate.SharedKeys.v11764, maskMove106)]⟩,
     ⟨(blockIndex 0), (blockIndex 266), mark0, mark266, template24, [
       (EN.Certificate.SharedKeys.v11769, maskMove106)]⟩,
     ⟨(blockIndex 0), (blockIndex 268), mark0, mark268, template24, [
       (EN.Certificate.SharedKeys.v11764, maskMove108)]⟩,
     ⟨(blockIndex 0), (blockIndex 269), mark0, mark269, template24, [
       (EN.Certificate.SharedKeys.v11769, maskMove108)]⟩] (by checked_rfl)

end Representatives0128

namespace Representatives0160


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 271), mark0, mark271, template25, [
      (EN.Certificate.SharedKeys.v11787, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 272), mark0, mark272, template25, [
       (EN.Certificate.SharedKeys.v11793, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 274), mark0, mark274, template25, [
       (EN.Certificate.SharedKeys.v11776, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 275), mark0, mark275, template25, [
       (EN.Certificate.SharedKeys.v11809, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 276), mark0, mark276, template25, [
       (EN.Certificate.SharedKeys.v11815, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 278), mark0, mark278, template25, [
       (EN.Certificate.SharedKeys.v11799, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 279), mark0, mark279, template25, [
       (EN.Certificate.SharedKeys.v11804, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 281), mark0, mark281, template26, [
       (EN.Certificate.SharedKeys.v11822, maskMove122)]⟩,
     ⟨(blockIndex 0), (blockIndex 282), mark0, mark282, template26, [
       (EN.Certificate.SharedKeys.v11827, maskMove122)]⟩,
     ⟨(blockIndex 0), (blockIndex 284), mark0, mark284, template26, [
       (EN.Certificate.SharedKeys.v11809, maskMove122)]⟩,
     ⟨(blockIndex 0), (blockIndex 285), mark0, mark285, template26, [
       (EN.Certificate.SharedKeys.v11815, maskMove123)]⟩,
     ⟨(blockIndex 0), (blockIndex 287), mark0, mark287, template26, [
       (EN.Certificate.SharedKeys.v11782, maskMove122)]⟩,
     ⟨(blockIndex 0), (blockIndex 288), mark0, mark288, template26, [
       (EN.Certificate.SharedKeys.v11809, maskMove126)]⟩,
     ⟨(blockIndex 0), (blockIndex 289), mark0, mark289, template26, [
       (EN.Certificate.SharedKeys.v11815, maskMove127)]⟩,
     ⟨(blockIndex 0), (blockIndex 291), mark0, mark291, template27, [
       (EN.Certificate.SharedKeys.v11882, maskMove130)]⟩,
     ⟨(blockIndex 0), (blockIndex 292), mark0, mark292, template27, [
       (EN.Certificate.SharedKeys.v11888, maskMove130)]⟩,
     ⟨(blockIndex 0), (blockIndex 294), mark0, mark294, template27, [
       (EN.Certificate.SharedKeys.v11847, maskMove130)]⟩,
     ⟨(blockIndex 0), (blockIndex 295), mark0, mark295, template27, [
       (EN.Certificate.SharedKeys.v11894, maskMove130)]⟩,
     ⟨(blockIndex 0), (blockIndex 296), mark0, mark296, template27, [
       (EN.Certificate.SharedKeys.v11899, maskMove130)]⟩,
     ⟨(blockIndex 0), (blockIndex 298), mark0, mark298, template27, [
       (EN.Certificate.SharedKeys.v11853, maskMove134)]⟩,
     ⟨(blockIndex 0), (blockIndex 299), mark0, mark299, template27, [
       (EN.Certificate.SharedKeys.v11869, maskMove130)]⟩,
     ⟨(blockIndex 0), (blockIndex 300), mark0, mark300, template27, [
       (EN.Certificate.SharedKeys.v11875, maskMove131)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), mark6, mark6, template28, [
       (EN.Certificate.SharedKeys.v01709, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 7), mark6, mark7, template29, [
       (EN.Certificate.SharedKeys.v04323, maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), mark6, mark8, template28, [
       (EN.Certificate.SharedKeys.v01725, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), mark6, mark9, template29, [
       (EN.Certificate.SharedKeys.v04329, maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), mark6, mark12, template29, [
       (EN.Certificate.SharedKeys.v04335, maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), mark6, mark13, template28, [
       (EN.Certificate.SharedKeys.v01736, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), mark6, mark14, template29, [
       (EN.Certificate.SharedKeys.v04341, maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), mark6, mark15, template28, [
       (EN.Certificate.SharedKeys.v01749, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), mark6, mark16, template29, [
       (EN.Certificate.SharedKeys.v04348, maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), mark6, mark19, template30, [
       (EN.Certificate.SharedKeys.v01708, maskMove0)]⟩] (by checked_rfl)

end Representatives0160

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0192


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 20), mark6, mark20, template31, [
      (EN.Certificate.SharedKeys.v04364, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), mark6, mark21, template30, [
       (EN.Certificate.SharedKeys.v01724, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), mark6, mark22, template31, [
       (EN.Certificate.SharedKeys.v04370, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), mark6, mark25, template30, [
       (EN.Certificate.SharedKeys.v01737, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), mark6, mark26, template31, [
       (EN.Certificate.SharedKeys.v04340, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), mark6, mark27, template30, [
       (EN.Certificate.SharedKeys.v01750, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), mark6, mark28, template31, [
       (EN.Certificate.SharedKeys.v04347, maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), mark6, mark31, template31, [
       (EN.Certificate.SharedKeys.v04358, maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), mark6, mark32, template32, [
       (EN.Certificate.SharedKeys.v04452, maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), mark6, mark33, template32, [
       (EN.Certificate.SharedKeys.v04457, maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), mark6, mark35, template32, [
       (EN.Certificate.SharedKeys.v04457, maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), mark6, mark36, template32, [
       (EN.Certificate.SharedKeys.v04461, maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), mark6, mark37, template32, [
       (EN.Certificate.SharedKeys.v04465, maskMove27)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), mark6, mark39, template32, [
       (EN.Certificate.SharedKeys.v04465, maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 40), mark6, mark40, template33, [
       (EN.Certificate.SharedKeys.v01707, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), mark6, mark41, template34, [
       (EN.Certificate.SharedKeys.v07412, maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), mark6, mark42, template33, [
       (EN.Certificate.SharedKeys.v01723, maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), mark6, mark43, template34, [
       (EN.Certificate.SharedKeys.v07419, maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), mark6, mark46, template33, [
       (EN.Certificate.SharedKeys.v01735, maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), mark6, mark47, template34, [
       (EN.Certificate.SharedKeys.v07424, maskMove31)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), mark6, mark48, template33, [
       (EN.Certificate.SharedKeys.v01747, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), mark6, mark49, template34, [
       (EN.Certificate.SharedKeys.v07431, maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), mark6, mark52, template34, [
       (EN.Certificate.SharedKeys.v07437, maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), mark6, mark53, template35, [
       (EN.Certificate.SharedKeys.v07716, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), mark6, mark54, template35, [
       (EN.Certificate.SharedKeys.v07729, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), mark6, mark56, template35, [
       (EN.Certificate.SharedKeys.v07722, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), mark6, mark57, template35, [
       (EN.Certificate.SharedKeys.v07735, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), mark6, mark58, template35, [
       (EN.Certificate.SharedKeys.v07742, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), mark6, mark60, template35, [
       (EN.Certificate.SharedKeys.v07748, maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), mark6, mark61, template36, [
       (EN.Certificate.SharedKeys.v07826, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), mark6, mark62, template36, [
       (EN.Certificate.SharedKeys.v07833, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), mark6, mark64, template36, [
       (EN.Certificate.SharedKeys.v07734, maskMove33)]⟩] (by checked_rfl)

end Representatives0192

namespace Representatives0224


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 65), mark6, mark65, template36, [
      (EN.Certificate.SharedKeys.v07799, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), mark6, mark67, template36, [
       (EN.Certificate.SharedKeys.v07766, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), mark6, mark68, template36, [
       (EN.Certificate.SharedKeys.v07839, maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), mark6, mark69, template37, [
       (EN.Certificate.SharedKeys.v08072, maskMove35)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), mark6, mark70, template37, [
       (EN.Certificate.SharedKeys.v08084, maskMove35)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), mark6, mark72, template37, [
       (EN.Certificate.SharedKeys.v08077, maskMove35)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), mark6, mark73, template37, [
       (EN.Certificate.SharedKeys.v08089, maskMove37)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), mark6, mark74, template37, [
       (EN.Certificate.SharedKeys.v08100, maskMove35)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), mark6, mark76, template37, [
       (EN.Certificate.SharedKeys.v08093, maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), mark6, mark77, template37, [
       (EN.Certificate.SharedKeys.v08106, maskMove35)]⟩,
     ⟨(blockIndex 6), (blockIndex 78), mark6, mark78, template38, [
       (EN.Certificate.SharedKeys.v01706, maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 79), mark6, mark79, template39, [
       (EN.Certificate.SharedKeys.v07444, maskMove39)]⟩,
     ⟨(blockIndex 6), (blockIndex 80), mark6, mark80, template38, [
       (EN.Certificate.SharedKeys.v01723, maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 81), mark6, mark81, template39, [
       (EN.Certificate.SharedKeys.v07419, maskMove39)]⟩,
     ⟨(blockIndex 6), (blockIndex 82), mark6, mark82, template38, [
       (EN.Certificate.SharedKeys.v01722, maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 83), mark6, mark83, template39, [
       (EN.Certificate.SharedKeys.v07450, maskMove39)]⟩,
     ⟨(blockIndex 6), (blockIndex 84), mark6, mark84, template38, [
       (EN.Certificate.SharedKeys.v01734, maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 85), mark6, mark85, template39, [
       (EN.Certificate.SharedKeys.v07456, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 86), mark6, mark86, template38, [
       (EN.Certificate.SharedKeys.v01748, maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 87), mark6, mark87, template39, [
       (EN.Certificate.SharedKeys.v07430, maskMove41)]⟩,
     ⟨(blockIndex 6), (blockIndex 88), mark6, mark88, template38, [
       (EN.Certificate.SharedKeys.v01746, maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 89), mark6, mark89, template39, [
       (EN.Certificate.SharedKeys.v07461, maskMove42)]⟩,
     ⟨(blockIndex 6), (blockIndex 90), mark6, mark90, template39, [
       (EN.Certificate.SharedKeys.v07468, maskMove39)]⟩,
     ⟨(blockIndex 6), (blockIndex 91), mark6, mark91, template40, [
       (EN.Certificate.SharedKeys.v07787, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 92), mark6, mark92, template40, [
       (EN.Certificate.SharedKeys.v07729, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 93), mark6, mark93, template40, [
       (EN.Certificate.SharedKeys.v07793, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 94), mark6, mark94, template40, [
       (EN.Certificate.SharedKeys.v07761, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 95), mark6, mark95, template40, [
       (EN.Certificate.SharedKeys.v07807, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 96), mark6, mark96, template40, [
       (EN.Certificate.SharedKeys.v07800, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 97), mark6, mark97, template40, [
       (EN.Certificate.SharedKeys.v07814, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 98), mark6, mark98, template40, [
       (EN.Certificate.SharedKeys.v07821, maskMove43)]⟩,
     ⟨(blockIndex 6), (blockIndex 99), mark6, mark99, template41, [
       (EN.Certificate.SharedKeys.v07846, maskMove45)]⟩] (by checked_rfl)

end Representatives0224

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0256


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 100), mark6, mark100, template41, [
      (EN.Certificate.SharedKeys.v07833, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 101), mark6, mark101, template41, [
       (EN.Certificate.SharedKeys.v07852, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 102), mark6, mark102, template41, [
       (EN.Certificate.SharedKeys.v07806, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 103), mark6, mark103, template41, [
       (EN.Certificate.SharedKeys.v07741, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 104), mark6, mark104, template41, [
       (EN.Certificate.SharedKeys.v07813, maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 105), mark6, mark105, template41, [
       (EN.Certificate.SharedKeys.v07773, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 106), mark6, mark106, template41, [
       (EN.Certificate.SharedKeys.v07859, maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 107), mark6, mark107, template42, [
       (EN.Certificate.SharedKeys.v08112, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 108), mark6, mark108, template42, [
       (EN.Certificate.SharedKeys.v08084, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 109), mark6, mark109, template42, [
       (EN.Certificate.SharedKeys.v08117, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 110), mark6, mark110, template42, [
       (EN.Certificate.SharedKeys.v08084, maskMove48)]⟩,
     ⟨(blockIndex 6), (blockIndex 111), mark6, mark111, template42, [
       (EN.Certificate.SharedKeys.v08122, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 112), mark6, mark112, template42, [
       (EN.Certificate.SharedKeys.v08099, maskMove50)]⟩,
     ⟨(blockIndex 6), (blockIndex 113), mark6, mark113, template42, [
       (EN.Certificate.SharedKeys.v08126, maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 114), mark6, mark114, template42, [
       (EN.Certificate.SharedKeys.v08099, maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 115), mark6, mark115, template42, [
       (EN.Certificate.SharedKeys.v08132, maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), mark6, mark116, template43, [
       (EN.Certificate.SharedKeys.v10932, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), mark6, mark117, template43, [
       (EN.Certificate.SharedKeys.v10938, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 118), mark6, mark118, template43, [
       (EN.Certificate.SharedKeys.v10945, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), mark6, mark119, template43, [
       (EN.Certificate.SharedKeys.v10935, maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), mark6, mark120, template43, [
       (EN.Certificate.SharedKeys.v10948, maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), mark6, mark121, template43, [
       (EN.Certificate.SharedKeys.v10955, maskMove53)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), mark6, mark122, template43, [
       (EN.Certificate.SharedKeys.v10942, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 123), mark6, mark123, template43, [
       (EN.Certificate.SharedKeys.v10952, maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), mark6, mark124, template44, [
       (EN.Certificate.SharedKeys.v11121, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), mark6, mark125, template44, [
       (EN.Certificate.SharedKeys.v11127, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 126), mark6, mark126, template44, [
       (EN.Certificate.SharedKeys.v11134, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), mark6, mark127, template44, [
       (EN.Certificate.SharedKeys.v11088, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), mark6, mark128, template44, [
       (EN.Certificate.SharedKeys.v11141, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 129), mark6, mark129, template44, [
       (EN.Certificate.SharedKeys.v11148, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), mark6, mark130, template44, [
       (EN.Certificate.SharedKeys.v11155, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), mark6, mark131, template44, [
       (EN.Certificate.SharedKeys.v11162, maskMove61)]⟩] (by checked_rfl)

end Representatives0256

namespace Representatives0288


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 132), mark6, mark132, template44, [
      (EN.Certificate.SharedKeys.v11169, maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 133), mark6, mark133, template45, [
       (EN.Certificate.SharedKeys.v11201, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 134), mark6, mark134, template45, [
       (EN.Certificate.SharedKeys.v11207, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 135), mark6, mark135, template45, [
       (EN.Certificate.SharedKeys.v11214, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 136), mark6, mark136, template45, [
       (EN.Certificate.SharedKeys.v11140, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 137), mark6, mark137, template45, [
       (EN.Certificate.SharedKeys.v11147, maskMove64)]⟩,
     ⟨(blockIndex 6), (blockIndex 138), mark6, mark138, template45, [
       (EN.Certificate.SharedKeys.v11181, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 139), mark6, mark139, template45, [
       (EN.Certificate.SharedKeys.v11100, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 140), mark6, mark140, template45, [
       (EN.Certificate.SharedKeys.v11221, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 141), mark6, mark141, template45, [
       (EN.Certificate.SharedKeys.v11228, maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 142), mark6, mark142, template46, [
       (EN.Certificate.SharedKeys.v11531, maskMove65)]⟩,
     ⟨(blockIndex 6), (blockIndex 143), mark6, mark143, template46, [
       (EN.Certificate.SharedKeys.v11537, maskMove65)]⟩,
     ⟨(blockIndex 6), (blockIndex 144), mark6, mark144, template46, [
       (EN.Certificate.SharedKeys.v11544, maskMove65)]⟩,
     ⟨(blockIndex 6), (blockIndex 145), mark6, mark145, template46, [
       (EN.Certificate.SharedKeys.v11493, maskMove65)]⟩,
     ⟨(blockIndex 6), (blockIndex 146), mark6, mark146, template46, [
       (EN.Certificate.SharedKeys.v11550, maskMove67)]⟩,
     ⟨(blockIndex 6), (blockIndex 147), mark6, mark147, template46, [
       (EN.Certificate.SharedKeys.v11555, maskMove68)]⟩,
     ⟨(blockIndex 6), (blockIndex 148), mark6, mark148, template46, [
       (EN.Certificate.SharedKeys.v11562, maskMove65)]⟩,
     ⟨(blockIndex 6), (blockIndex 149), mark6, mark149, template46, [
       (EN.Certificate.SharedKeys.v11510, maskMove67)]⟩,
     ⟨(blockIndex 6), (blockIndex 150), mark6, mark150, template46, [
       (EN.Certificate.SharedKeys.v11569, maskMove65)]⟩,
     ⟨(blockIndex 6), (blockIndex 151), mark6, mark151, template46, [
       (EN.Certificate.SharedKeys.v11576, maskMove65)]⟩,
     ⟨(blockIndex 6), (blockIndex 226), mark6, mark226, template47, [
       (EN.Certificate.SharedKeys.v10961, maskMove89)]⟩,
     ⟨(blockIndex 6), (blockIndex 227), mark6, mark227, template47, [
       (EN.Certificate.SharedKeys.v10945, maskMove89)]⟩,
     ⟨(blockIndex 6), (blockIndex 229), mark6, mark229, template47, [
       (EN.Certificate.SharedKeys.v10966, maskMove90)]⟩,
     ⟨(blockIndex 6), (blockIndex 230), mark6, mark230, template47, [
       (EN.Certificate.SharedKeys.v10954, maskMove90)]⟩,
     ⟨(blockIndex 6), (blockIndex 232), mark6, mark232, template47, [
       (EN.Certificate.SharedKeys.v10970, maskMove91)]⟩,
     ⟨(blockIndex 6), (blockIndex 234), mark6, mark234, template48, [
       (EN.Certificate.SharedKeys.v11175, maskMove93)]⟩,
     ⟨(blockIndex 6), (blockIndex 235), mark6, mark235, template48, [
       (EN.Certificate.SharedKeys.v11134, maskMove93)]⟩,
     ⟨(blockIndex 6), (blockIndex 237), mark6, mark237, template48, [
       (EN.Certificate.SharedKeys.v11094, maskMove93)]⟩,
     ⟨(blockIndex 6), (blockIndex 238), mark6, mark238, template48, [
       (EN.Certificate.SharedKeys.v11188, maskMove93)]⟩,
     ⟨(blockIndex 6), (blockIndex 239), mark6, mark239, template48, [
       (EN.Certificate.SharedKeys.v11182, maskMove93)]⟩,
     ⟨(blockIndex 6), (blockIndex 241), mark6, mark241, template48, [
       (EN.Certificate.SharedKeys.v11195, maskMove93)]⟩,
     ⟨(blockIndex 6), (blockIndex 243), mark6, mark243, template49, [
       (EN.Certificate.SharedKeys.v11234, maskMove94)]⟩] (by checked_rfl)

end Representatives0288

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0320


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 244), mark6, mark244, template49, [
      (EN.Certificate.SharedKeys.v11214, maskMove94)]⟩,
     ⟨(blockIndex 6), (blockIndex 246), mark6, mark246, template49, [
       (EN.Certificate.SharedKeys.v11187, maskMove94)]⟩,
     ⟨(blockIndex 6), (blockIndex 247), mark6, mark247, template49, [
       (EN.Certificate.SharedKeys.v11154, maskMove94)]⟩,
     ⟨(blockIndex 6), (blockIndex 249), mark6, mark249, template49, [
       (EN.Certificate.SharedKeys.v11106, maskMove94)]⟩,
     ⟨(blockIndex 6), (blockIndex 250), mark6, mark250, template49, [
       (EN.Certificate.SharedKeys.v11241, maskMove94)]⟩,
     ⟨(blockIndex 6), (blockIndex 252), mark6, mark252, template50, [
       (EN.Certificate.SharedKeys.v11582, maskMove96)]⟩,
     ⟨(blockIndex 6), (blockIndex 253), mark6, mark253, template50, [
       (EN.Certificate.SharedKeys.v11544, maskMove96)]⟩,
     ⟨(blockIndex 6), (blockIndex 255), mark6, mark255, template50, [
       (EN.Certificate.SharedKeys.v11499, maskMove96)]⟩,
     ⟨(blockIndex 6), (blockIndex 256), mark6, mark256, template50, [
       (EN.Certificate.SharedKeys.v11587, maskMove97)]⟩,
     ⟨(blockIndex 6), (blockIndex 257), mark6, mark257, template50, [
       (EN.Certificate.SharedKeys.v11561, maskMove97)]⟩,
     ⟨(blockIndex 6), (blockIndex 259), mark6, mark259, template50, [
       (EN.Certificate.SharedKeys.v11516, maskMove97)]⟩,
     ⟨(blockIndex 6), (blockIndex 260), mark6, mark260, template50, [
       (EN.Certificate.SharedKeys.v11594, maskMove96)]⟩,
     ⟨(blockIndex 6), (blockIndex 262), mark6, mark262, template51, [
       (EN.Certificate.SharedKeys.v11763, maskMove106)]⟩,
     ⟨(blockIndex 6), (blockIndex 263), mark6, mark263, template51, [
       (EN.Certificate.SharedKeys.v11768, maskMove98)]⟩,
     ⟨(blockIndex 6), (blockIndex 265), mark6, mark265, template51, [
       (EN.Certificate.SharedKeys.v11766, maskMove110)]⟩,
     ⟨(blockIndex 6), (blockIndex 266), mark6, mark266, template51, [
       (EN.Certificate.SharedKeys.v11771, maskMove111)]⟩,
     ⟨(blockIndex 6), (blockIndex 268), mark6, mark268, template51, [
       (EN.Certificate.SharedKeys.v11766, maskMove112)]⟩,
     ⟨(blockIndex 6), (blockIndex 269), mark6, mark269, template51, [
       (EN.Certificate.SharedKeys.v11771, maskMove113)]⟩,
     ⟨(blockIndex 6), (blockIndex 271), mark6, mark271, template52, [
       (EN.Certificate.SharedKeys.v11792, maskMove116)]⟩,
     ⟨(blockIndex 6), (blockIndex 272), mark6, mark272, template52, [
       (EN.Certificate.SharedKeys.v11798, maskMove116)]⟩,
     ⟨(blockIndex 6), (blockIndex 274), mark6, mark274, template52, [
       (EN.Certificate.SharedKeys.v11781, maskMove116)]⟩,
     ⟨(blockIndex 6), (blockIndex 275), mark6, mark275, template52, [
       (EN.Certificate.SharedKeys.v11814, maskMove116)]⟩,
     ⟨(blockIndex 6), (blockIndex 276), mark6, mark276, template52, [
       (EN.Certificate.SharedKeys.v11821, maskMove116)]⟩,
     ⟨(blockIndex 6), (blockIndex 278), mark6, mark278, template52, [
       (EN.Certificate.SharedKeys.v11803, maskMove120)]⟩,
     ⟨(blockIndex 6), (blockIndex 279), mark6, mark279, template52, [
       (EN.Certificate.SharedKeys.v11808, maskMove121)]⟩,
     ⟨(blockIndex 6), (blockIndex 281), mark6, mark281, template53, [
       (EN.Certificate.SharedKeys.v11825, maskMove122)]⟩,
     ⟨(blockIndex 6), (blockIndex 282), mark6, mark282, template53, [
       (EN.Certificate.SharedKeys.v11830, maskMove122)]⟩,
     ⟨(blockIndex 6), (blockIndex 284), mark6, mark284, template53, [
       (EN.Certificate.SharedKeys.v11812, maskMove122)]⟩,
     ⟨(blockIndex 6), (blockIndex 285), mark6, mark285, template53, [
       (EN.Certificate.SharedKeys.v11819, maskMove123)]⟩,
     ⟨(blockIndex 6), (blockIndex 287), mark6, mark287, template53, [
       (EN.Certificate.SharedKeys.v11785, maskMove122)]⟩,
     ⟨(blockIndex 6), (blockIndex 288), mark6, mark288, template53, [
       (EN.Certificate.SharedKeys.v11812, maskMove126)]⟩,
     ⟨(blockIndex 6), (blockIndex 289), mark6, mark289, template53, [
       (EN.Certificate.SharedKeys.v11819, maskMove127)]⟩] (by checked_rfl)

end Representatives0320

namespace Representatives0352


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 291), mark6, mark291, template54, [
      (EN.Certificate.SharedKeys.v11886, maskMove130)]⟩,
     ⟨(blockIndex 6), (blockIndex 292), mark6, mark292, template54, [
       (EN.Certificate.SharedKeys.v11892, maskMove130)]⟩,
     ⟨(blockIndex 6), (blockIndex 294), mark6, mark294, template54, [
       (EN.Certificate.SharedKeys.v11851, maskMove130)]⟩,
     ⟨(blockIndex 6), (blockIndex 295), mark6, mark295, template54, [
       (EN.Certificate.SharedKeys.v11897, maskMove134)]⟩,
     ⟨(blockIndex 6), (blockIndex 296), mark6, mark296, template54, [
       (EN.Certificate.SharedKeys.v11902, maskMove135)]⟩,
     ⟨(blockIndex 6), (blockIndex 298), mark6, mark298, template54, [
       (EN.Certificate.SharedKeys.v11856, maskMove134)]⟩,
     ⟨(blockIndex 6), (blockIndex 299), mark6, mark299, template54, [
       (EN.Certificate.SharedKeys.v11873, maskMove130)]⟩,
     ⟨(blockIndex 6), (blockIndex 300), mark6, mark300, template54, [
       (EN.Certificate.SharedKeys.v11880, maskMove131)]⟩,
     ⟨(blockIndex 7), (blockIndex 7), mark7, mark7, template55, [
       (EN.Certificate.SharedKeys.v16065, maskMove137), (EN.Certificate.SharedKeys.v17488,
       maskMove502)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), mark7, mark9, template55, [
       (EN.Certificate.SharedKeys.v16066, maskMove137), (EN.Certificate.SharedKeys.v17489,
       maskMove502)]⟩,
     ⟨(blockIndex 7), (blockIndex 12), mark7, mark12, template55, [
       (EN.Certificate.SharedKeys.v16067, maskMove138), (EN.Certificate.SharedKeys.v17485,
       maskMove503)]⟩,
     ⟨(blockIndex 7), (blockIndex 13), mark7, mark13, template56, [
       (EN.Certificate.SharedKeys.v04341, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 14), mark7, mark14, template55, [
       (EN.Certificate.SharedKeys.v16068, maskMove137), (EN.Certificate.SharedKeys.v17490,
       maskMove502)]⟩,
     ⟨(blockIndex 7), (blockIndex 15), mark7, mark15, template56, [
       (EN.Certificate.SharedKeys.v04348, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 16), mark7, mark16, template55, [
       (EN.Certificate.SharedKeys.v16069, maskMove137), (EN.Certificate.SharedKeys.v17491,
       maskMove502)]⟩,
     ⟨(blockIndex 7), (blockIndex 19), mark7, mark19, template57, [
       (EN.Certificate.SharedKeys.v04322, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 20), mark7, mark20, template58, [
       (EN.Certificate.SharedKeys.v16089, maskMove139), (EN.Certificate.SharedKeys.v17547,
       maskMove504)]⟩,
     ⟨(blockIndex 7), (blockIndex 21), mark7, mark21, template57, [
       (EN.Certificate.SharedKeys.v04328, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), mark7, mark22, template58, [
       (EN.Certificate.SharedKeys.v16090, maskMove139), (EN.Certificate.SharedKeys.v17548,
       maskMove504)]⟩,
     ⟨(blockIndex 7), (blockIndex 26), mark7, mark26, template58, [
       (EN.Certificate.SharedKeys.v16092, maskMove139), (EN.Certificate.SharedKeys.v17549,
       maskMove504)]⟩,
     ⟨(blockIndex 7), (blockIndex 28), mark7, mark28, template58, [
       (EN.Certificate.SharedKeys.v16093, maskMove139), (EN.Certificate.SharedKeys.v17550,
       maskMove504)]⟩,
     ⟨(blockIndex 7), (blockIndex 31), mark7, mark31, template58, [
       (EN.Certificate.SharedKeys.v16094, maskMove139), (EN.Certificate.SharedKeys.v17545,
       maskMove506)]⟩,
     ⟨(blockIndex 7), (blockIndex 32), mark7, mark32, template59, [
       (EN.Certificate.SharedKeys.v16108, maskMove141), (EN.Certificate.SharedKeys.v17579,
       maskMove507)]⟩,
     ⟨(blockIndex 7), (blockIndex 33), mark7, mark33, template59, [
       (EN.Certificate.SharedKeys.v16109, maskMove141), (EN.Certificate.SharedKeys.v17580,
       maskMove507)]⟩,
     ⟨(blockIndex 7), (blockIndex 35), mark7, mark35, template59, [
       (EN.Certificate.SharedKeys.v16109, maskMove142), (EN.Certificate.SharedKeys.v17570,
       maskMove507)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), mark7, mark36, template59, [
       (EN.Certificate.SharedKeys.v16111, maskMove141), (EN.Certificate.SharedKeys.v17582,
       maskMove507)]⟩,
     ⟨(blockIndex 7), (blockIndex 37), mark7, mark37, template59, [
       (EN.Certificate.SharedKeys.v16112, maskMove141), (EN.Certificate.SharedKeys.v17583,
       maskMove507)]⟩,
     ⟨(blockIndex 7), (blockIndex 39), mark7, mark39, template59, [
       (EN.Certificate.SharedKeys.v16112, maskMove142), (EN.Certificate.SharedKeys.v17581,
       maskMove507)]⟩,
     ⟨(blockIndex 7), (blockIndex 40), mark7, mark40, template60, [
       (EN.Certificate.SharedKeys.v04321, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 41), mark7, mark41, template61, [
       (EN.Certificate.SharedKeys.v17056, maskMove149), (EN.Certificate.SharedKeys.v20205,
       maskMove512)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), mark7, mark42, template60, [
       (EN.Certificate.SharedKeys.v04327, maskMove13)]⟩,
     ⟨(blockIndex 7), (blockIndex 43), mark7, mark43, template61, [
       (EN.Certificate.SharedKeys.v17057, maskMove149), (EN.Certificate.SharedKeys.v20207,
       maskMove512)]⟩] (by checked_rfl)

end Representatives0352

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0384


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 46), mark7, mark46, template60, [
      (EN.Certificate.SharedKeys.v04339, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 47), mark7, mark47, template61, [
       (EN.Certificate.SharedKeys.v17059, maskMove149), (EN.Certificate.SharedKeys.v20208,
       maskMove512)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), mark7, mark48, template60, [
       (EN.Certificate.SharedKeys.v04346, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), mark7, mark49, template61, [
       (EN.Certificate.SharedKeys.v17060, maskMove149), (EN.Certificate.SharedKeys.v20209,
       maskMove512)]⟩,
     ⟨(blockIndex 7), (blockIndex 52), mark7, mark52, template61, [
       (EN.Certificate.SharedKeys.v17061, maskMove149), (EN.Certificate.SharedKeys.v20210,
       maskMove512)]⟩,
     ⟨(blockIndex 7), (blockIndex 53), mark7, mark53, template62, [
       (EN.Certificate.SharedKeys.v17166, maskMove150), (EN.Certificate.SharedKeys.v20283,
       maskMove513)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), mark7, mark54, template62, [
       (EN.Certificate.SharedKeys.v17168, maskMove150), (EN.Certificate.SharedKeys.v20285,
       maskMove513)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), mark7, mark56, template62, [
       (EN.Certificate.SharedKeys.v17167, maskMove150), (EN.Certificate.SharedKeys.v20276,
       maskMove513)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), mark7, mark57, template62, [
       (EN.Certificate.SharedKeys.v17170, maskMove150), (EN.Certificate.SharedKeys.v20286,
       maskMove513)]⟩,
     ⟨(blockIndex 7), (blockIndex 58), mark7, mark58, template62, [
       (EN.Certificate.SharedKeys.v17171, maskMove150), (EN.Certificate.SharedKeys.v20287,
       maskMove513)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), mark7, mark60, template62, [
       (EN.Certificate.SharedKeys.v17172, maskMove150), (EN.Certificate.SharedKeys.v20288,
       maskMove513)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), mark7, mark61, template63, [
       (EN.Certificate.SharedKeys.v17321, maskMove158), (EN.Certificate.SharedKeys.v20463,
       maskMove518)]⟩,
     ⟨(blockIndex 7), (blockIndex 62), mark7, mark62, template63, [
       (EN.Certificate.SharedKeys.v17322, maskMove158), (EN.Certificate.SharedKeys.v20465,
       maskMove518)]⟩,
     ⟨(blockIndex 7), (blockIndex 64), mark7, mark64, template63, [
       (EN.Certificate.SharedKeys.v17324, maskMove158), (EN.Certificate.SharedKeys.v20467,
       maskMove518)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), mark7, mark65, template63, [
       (EN.Certificate.SharedKeys.v17326, maskMove158), (EN.Certificate.SharedKeys.v20468,
       maskMove518)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), mark7, mark67, template63, [
       (EN.Certificate.SharedKeys.v17325, maskMove158), (EN.Certificate.SharedKeys.v20466,
       maskMove518)]⟩,
     ⟨(blockIndex 7), (blockIndex 68), mark7, mark68, template63, [
       (EN.Certificate.SharedKeys.v17327, maskMove158), (EN.Certificate.SharedKeys.v20469,
       maskMove518)]⟩,
     ⟨(blockIndex 7), (blockIndex 69), mark7, mark69, template64, [
       (EN.Certificate.SharedKeys.v17391, maskMove159), (EN.Certificate.SharedKeys.v20559,
       maskMove519)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), mark7, mark70, template64, [
       (EN.Certificate.SharedKeys.v17393, maskMove159), (EN.Certificate.SharedKeys.v20561,
       maskMove519)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), mark7, mark72, template64, [
       (EN.Certificate.SharedKeys.v17392, maskMove159), (EN.Certificate.SharedKeys.v20551,
       maskMove519)]⟩,
     ⟨(blockIndex 7), (blockIndex 73), mark7, mark73, template64, [
       (EN.Certificate.SharedKeys.v17395, maskMove159), (EN.Certificate.SharedKeys.v20563,
       maskMove519)]⟩,
     ⟨(blockIndex 7), (blockIndex 74), mark7, mark74, template64, [
       (EN.Certificate.SharedKeys.v17397, maskMove159), (EN.Certificate.SharedKeys.v20564,
       maskMove519)]⟩,
     ⟨(blockIndex 7), (blockIndex 76), mark7, mark76, template64, [
       (EN.Certificate.SharedKeys.v17396, maskMove159), (EN.Certificate.SharedKeys.v20562,
       maskMove519)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), mark7, mark77, template64, [
       (EN.Certificate.SharedKeys.v17398, maskMove159), (EN.Certificate.SharedKeys.v20565,
       maskMove519)]⟩,
     ⟨(blockIndex 7), (blockIndex 78), mark7, mark78, template65, [
       (EN.Certificate.SharedKeys.v04320, maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 79), mark7, mark79, template66, [
       (EN.Certificate.SharedKeys.v17062, maskMove187), (EN.Certificate.SharedKeys.v20218,
       maskMove550)]⟩,
     ⟨(blockIndex 7), (blockIndex 80), mark7, mark80, template65, [
       (EN.Certificate.SharedKeys.v04327, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 81), mark7, mark81, template66, [
       (EN.Certificate.SharedKeys.v17057, maskMove187), (EN.Certificate.SharedKeys.v20207,
       maskMove550)]⟩,
     ⟨(blockIndex 7), (blockIndex 82), mark7, mark82, template65, [
       (EN.Certificate.SharedKeys.v04326, maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 83), mark7, mark83, template66, [
       (EN.Certificate.SharedKeys.v17063, maskMove187), (EN.Certificate.SharedKeys.v20219,
       maskMove550)]⟩,
     ⟨(blockIndex 7), (blockIndex 84), mark7, mark84, template65, [
       (EN.Certificate.SharedKeys.v04338, maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 85), mark7, mark85, template66, [
       (EN.Certificate.SharedKeys.v17066, maskMove187), (EN.Certificate.SharedKeys.v20221,
       maskMove550)]⟩] (by checked_rfl)

end Representatives0384

namespace Representatives0416


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 86), mark7, mark86, template65, [
      (EN.Certificate.SharedKeys.v04345, maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 87), mark7, mark87, template66, [
       (EN.Certificate.SharedKeys.v17065, maskMove187), (EN.Certificate.SharedKeys.v20220,
       maskMove550)]⟩,
     ⟨(blockIndex 7), (blockIndex 88), mark7, mark88, template65, [
       (EN.Certificate.SharedKeys.v04344, maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 89), mark7, mark89, template66, [
       (EN.Certificate.SharedKeys.v17067, maskMove187), (EN.Certificate.SharedKeys.v20222,
       maskMove550)]⟩,
     ⟨(blockIndex 7), (blockIndex 90), mark7, mark90, template66, [
       (EN.Certificate.SharedKeys.v17068, maskMove187), (EN.Certificate.SharedKeys.v20223,
       maskMove550)]⟩,
     ⟨(blockIndex 7), (blockIndex 91), mark7, mark91, template67, [
       (EN.Certificate.SharedKeys.v17179, maskMove189), (EN.Certificate.SharedKeys.v20296,
       maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 92), mark7, mark92, template67, [
       (EN.Certificate.SharedKeys.v17168, maskMove189), (EN.Certificate.SharedKeys.v20285,
       maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 93), mark7, mark93, template67, [
       (EN.Certificate.SharedKeys.v17180, maskMove189), (EN.Certificate.SharedKeys.v20297,
       maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 94), mark7, mark94, template67, [
       (EN.Certificate.SharedKeys.v17174, maskMove189), (EN.Certificate.SharedKeys.v20278,
       maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 95), mark7, mark95, template67, [
       (EN.Certificate.SharedKeys.v17183, maskMove189), (EN.Certificate.SharedKeys.v20299,
       maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 96), mark7, mark96, template67, [
       (EN.Certificate.SharedKeys.v17182, maskMove189), (EN.Certificate.SharedKeys.v20298,
       maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 97), mark7, mark97, template67, [
       (EN.Certificate.SharedKeys.v17184, maskMove189), (EN.Certificate.SharedKeys.v20300,
       maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 98), mark7, mark98, template67, [
       (EN.Certificate.SharedKeys.v17185, maskMove189), (EN.Certificate.SharedKeys.v20301,
       maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 99), mark7, mark99, template68, [
       (EN.Certificate.SharedKeys.v17328, maskMove194), (EN.Certificate.SharedKeys.v20478,
       maskMove557)]⟩,
     ⟨(blockIndex 7), (blockIndex 100), mark7, mark100, template68, [
       (EN.Certificate.SharedKeys.v17322, maskMove194), (EN.Certificate.SharedKeys.v20465,
       maskMove557)]⟩,
     ⟨(blockIndex 7), (blockIndex 101), mark7, mark101, template68, [
       (EN.Certificate.SharedKeys.v17329, maskMove194), (EN.Certificate.SharedKeys.v20479,
       maskMove557)]⟩,
     ⟨(blockIndex 7), (blockIndex 102), mark7, mark102, template68, [
       (EN.Certificate.SharedKeys.v17333, maskMove194), (EN.Certificate.SharedKeys.v20482,
       maskMove557)]⟩,
     ⟨(blockIndex 7), (blockIndex 103), mark7, mark103, template68, [
       (EN.Certificate.SharedKeys.v17331, maskMove194), (EN.Certificate.SharedKeys.v20481,
       maskMove557)]⟩,
     ⟨(blockIndex 7), (blockIndex 104), mark7, mark104, template68, [
       (EN.Certificate.SharedKeys.v17334, maskMove194), (EN.Certificate.SharedKeys.v20483,
       maskMove557)]⟩,
     ⟨(blockIndex 7), (blockIndex 105), mark7, mark105, template68, [
       (EN.Certificate.SharedKeys.v17332, maskMove194), (EN.Certificate.SharedKeys.v20480,
       maskMove557)]⟩,
     ⟨(blockIndex 7), (blockIndex 106), mark7, mark106, template68, [
       (EN.Certificate.SharedKeys.v17335, maskMove194), (EN.Certificate.SharedKeys.v20484,
       maskMove557)]⟩,
     ⟨(blockIndex 7), (blockIndex 107), mark7, mark107, template69, [
       (EN.Certificate.SharedKeys.v17399, maskMove196), (EN.Certificate.SharedKeys.v20574,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 108), mark7, mark108, template69, [
       (EN.Certificate.SharedKeys.v17393, maskMove196), (EN.Certificate.SharedKeys.v20561,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 109), mark7, mark109, template69, [
       (EN.Certificate.SharedKeys.v17400, maskMove196), (EN.Certificate.SharedKeys.v20575,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 110), mark7, mark110, template69, [
       (EN.Certificate.SharedKeys.v17393, maskMove197), (EN.Certificate.SharedKeys.v20553,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 111), mark7, mark111, template69, [
       (EN.Certificate.SharedKeys.v17403, maskMove196), (EN.Certificate.SharedKeys.v20578,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 112), mark7, mark112, template69, [
       (EN.Certificate.SharedKeys.v17402, maskMove196), (EN.Certificate.SharedKeys.v20577,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 113), mark7, mark113, template69, [
       (EN.Certificate.SharedKeys.v17404, maskMove196), (EN.Certificate.SharedKeys.v20579,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 114), mark7, mark114, template69, [
       (EN.Certificate.SharedKeys.v17402, maskMove197), (EN.Certificate.SharedKeys.v20576,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 115), mark7, mark115, template69, [
       (EN.Certificate.SharedKeys.v17405, maskMove196), (EN.Certificate.SharedKeys.v20580,
       maskMove559)]⟩,
     ⟨(blockIndex 7), (blockIndex 116), mark7, mark116, template70, [
       (EN.Certificate.SharedKeys.v19198, maskMove224), (EN.Certificate.SharedKeys.v21167,
       maskMove579)]⟩,
     ⟨(blockIndex 7), (blockIndex 117), mark7, mark117, template70, [
       (EN.Certificate.SharedKeys.v19199, maskMove224), (EN.Certificate.SharedKeys.v21168,
       maskMove579)]⟩] (by checked_rfl)

end Representatives0416

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0448


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 118), mark7, mark118, template70, [
      (EN.Certificate.SharedKeys.v19200, maskMove224), (EN.Certificate.SharedKeys.v21169,
      maskMove581)]⟩,
     ⟨(blockIndex 7), (blockIndex 119), mark7, mark119, template70, [
       (EN.Certificate.SharedKeys.v19202, maskMove224), (EN.Certificate.SharedKeys.v21170,
       maskMove579)]⟩,
     ⟨(blockIndex 7), (blockIndex 120), mark7, mark120, template70, [
       (EN.Certificate.SharedKeys.v19203, maskMove224), (EN.Certificate.SharedKeys.v21171,
       maskMove579)]⟩,
     ⟨(blockIndex 7), (blockIndex 121), mark7, mark121, template70, [
       (EN.Certificate.SharedKeys.v19204, maskMove224), (EN.Certificate.SharedKeys.v21172,
       maskMove579)]⟩,
     ⟨(blockIndex 7), (blockIndex 122), mark7, mark122, template70, [
       (EN.Certificate.SharedKeys.v19205, maskMove224), (EN.Certificate.SharedKeys.v21170,
       maskMove581)]⟩,
     ⟨(blockIndex 7), (blockIndex 123), mark7, mark123, template70, [
       (EN.Certificate.SharedKeys.v19206, maskMove224), (EN.Certificate.SharedKeys.v21171,
       maskMove581)]⟩,
     ⟨(blockIndex 7), (blockIndex 124), mark7, mark124, template71, [
       (EN.Certificate.SharedKeys.v19266, maskMove226), (EN.Certificate.SharedKeys.v21195,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 125), mark7, mark125, template71, [
       (EN.Certificate.SharedKeys.v19267, maskMove226), (EN.Certificate.SharedKeys.v21196,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 126), mark7, mark126, template71, [
       (EN.Certificate.SharedKeys.v19268, maskMove226), (EN.Certificate.SharedKeys.v21197,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 127), mark7, mark127, template71, [
       (EN.Certificate.SharedKeys.v19260, maskMove226), (EN.Certificate.SharedKeys.v21188,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 128), mark7, mark128, template71, [
       (EN.Certificate.SharedKeys.v19270, maskMove226), (EN.Certificate.SharedKeys.v21202,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 129), mark7, mark129, template71, [
       (EN.Certificate.SharedKeys.v19271, maskMove226), (EN.Certificate.SharedKeys.v21203,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 130), mark7, mark130, template71, [
       (EN.Certificate.SharedKeys.v19272, maskMove226), (EN.Certificate.SharedKeys.v21204,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 131), mark7, mark131, template71, [
       (EN.Certificate.SharedKeys.v19273, maskMove226), (EN.Certificate.SharedKeys.v21199,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 132), mark7, mark132, template71, [
       (EN.Certificate.SharedKeys.v19274, maskMove226), (EN.Certificate.SharedKeys.v21200,
       maskMove582)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), mark7, mark133, template72, [
       (EN.Certificate.SharedKeys.v19726, maskMove233), (EN.Certificate.SharedKeys.v21275,
       maskMove590)]⟩,
     ⟨(blockIndex 7), (blockIndex 134), mark7, mark134, template72, [
       (EN.Certificate.SharedKeys.v19727, maskMove233), (EN.Certificate.SharedKeys.v21276,
       maskMove590)]⟩,
     ⟨(blockIndex 7), (blockIndex 135), mark7, mark135, template72, [
       (EN.Certificate.SharedKeys.v19728, maskMove233), (EN.Certificate.SharedKeys.v21277,
       maskMove592)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), mark7, mark136, template72, [
       (EN.Certificate.SharedKeys.v19731, maskMove233), (EN.Certificate.SharedKeys.v21279,
       maskMove590)]⟩,
     ⟨(blockIndex 7), (blockIndex 137), mark7, mark137, template72, [
       (EN.Certificate.SharedKeys.v19732, maskMove233), (EN.Certificate.SharedKeys.v21280,
       maskMove590)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), mark7, mark138, template72, [
       (EN.Certificate.SharedKeys.v19733, maskMove233), (EN.Certificate.SharedKeys.v21281,
       maskMove590)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), mark7, mark139, template72, [
       (EN.Certificate.SharedKeys.v19730, maskMove233), (EN.Certificate.SharedKeys.v21278,
       maskMove590)]⟩,
     ⟨(blockIndex 7), (blockIndex 140), mark7, mark140, template72, [
       (EN.Certificate.SharedKeys.v19734, maskMove233), (EN.Certificate.SharedKeys.v21279,
       maskMove592)]⟩,
     ⟨(blockIndex 7), (blockIndex 141), mark7, mark141, template72, [
       (EN.Certificate.SharedKeys.v19735, maskMove233), (EN.Certificate.SharedKeys.v21280,
       maskMove592)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), mark7, mark142, template73, [
       (EN.Certificate.SharedKeys.v19810, maskMove235), (EN.Certificate.SharedKeys.v21309,
       maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 143), mark7, mark143, template73, [
       (EN.Certificate.SharedKeys.v19811, maskMove235), (EN.Certificate.SharedKeys.v21310,
       maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 144), mark7, mark144, template73, [
       (EN.Certificate.SharedKeys.v19812, maskMove235), (EN.Certificate.SharedKeys.v21311,
       maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), mark7, mark145, template73, [
       (EN.Certificate.SharedKeys.v19803, maskMove235), (EN.Certificate.SharedKeys.v21301,
       maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), mark7, mark146, template73, [
       (EN.Certificate.SharedKeys.v19815, maskMove235), (EN.Certificate.SharedKeys.v21317,
       maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 147), mark7, mark147, template73, [
       (EN.Certificate.SharedKeys.v19816, maskMove235), (EN.Certificate.SharedKeys.v21318,
       maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), mark7, mark148, template73, [
       (EN.Certificate.SharedKeys.v19817, maskMove235), (EN.Certificate.SharedKeys.v21319,
       maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), mark7, mark149, template73, [
       (EN.Certificate.SharedKeys.v19814, maskMove235), (EN.Certificate.SharedKeys.v21313,
       maskMove593)]⟩] (by checked_rfl)

end Representatives0448

namespace Representatives0480


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 150), mark7, mark150, template73, [
      (EN.Certificate.SharedKeys.v19818, maskMove235), (EN.Certificate.SharedKeys.v21314,
      maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 151), mark7, mark151, template73, [
       (EN.Certificate.SharedKeys.v19819, maskMove235), (EN.Certificate.SharedKeys.v21315,
       maskMove593)]⟩,
     ⟨(blockIndex 7), (blockIndex 226), mark7, mark226, template74, [
       (EN.Certificate.SharedKeys.v19207, maskMove336), (EN.Certificate.SharedKeys.v21173,
       maskMove693)]⟩,
     ⟨(blockIndex 7), (blockIndex 227), mark7, mark227, template74, [
       (EN.Certificate.SharedKeys.v19200, maskMove336), (EN.Certificate.SharedKeys.v21169,
       maskMove693)]⟩,
     ⟨(blockIndex 7), (blockIndex 229), mark7, mark229, template74, [
       (EN.Certificate.SharedKeys.v19210, maskMove336), (EN.Certificate.SharedKeys.v21178,
       maskMove693)]⟩,
     ⟨(blockIndex 7), (blockIndex 230), mark7, mark230, template74, [
       (EN.Certificate.SharedKeys.v19209, maskMove336), (EN.Certificate.SharedKeys.v21177,
       maskMove693)]⟩,
     ⟨(blockIndex 7), (blockIndex 232), mark7, mark232, template74, [
       (EN.Certificate.SharedKeys.v19211, maskMove336), (EN.Certificate.SharedKeys.v21175,
       maskMove693)]⟩,
     ⟨(blockIndex 7), (blockIndex 234), mark7, mark234, template75, [
       (EN.Certificate.SharedKeys.v19275, maskMove337), (EN.Certificate.SharedKeys.v21205,
       maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 235), mark7, mark235, template75, [
       (EN.Certificate.SharedKeys.v19268, maskMove337), (EN.Certificate.SharedKeys.v21197,
       maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 237), mark7, mark237, template75, [
       (EN.Certificate.SharedKeys.v19261, maskMove337), (EN.Certificate.SharedKeys.v21189,
       maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 238), mark7, mark238, template75, [
       (EN.Certificate.SharedKeys.v19278, maskMove337), (EN.Certificate.SharedKeys.v21210,
       maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 239), mark7, mark239, template75, [
       (EN.Certificate.SharedKeys.v19277, maskMove337), (EN.Certificate.SharedKeys.v21209,
       maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 241), mark7, mark241, template75, [
       (EN.Certificate.SharedKeys.v19279, maskMove337), (EN.Certificate.SharedKeys.v21207,
       maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 243), mark7, mark243, template76, [
       (EN.Certificate.SharedKeys.v19736, maskMove341), (EN.Certificate.SharedKeys.v21282,
       maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 244), mark7, mark244, template76, [
       (EN.Certificate.SharedKeys.v19728, maskMove341), (EN.Certificate.SharedKeys.v21277,
       maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 246), mark7, mark246, template76, [
       (EN.Certificate.SharedKeys.v19740, maskMove341), (EN.Certificate.SharedKeys.v21288,
       maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 247), mark7, mark247, template76, [
       (EN.Certificate.SharedKeys.v19739, maskMove341), (EN.Certificate.SharedKeys.v21287,
       maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 249), mark7, mark249, template76, [
       (EN.Certificate.SharedKeys.v19738, maskMove341), (EN.Certificate.SharedKeys.v21284,
       maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 250), mark7, mark250, template76, [
       (EN.Certificate.SharedKeys.v19741, maskMove341), (EN.Certificate.SharedKeys.v21285,
       maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 252), mark7, mark252, template77, [
       (EN.Certificate.SharedKeys.v19820, maskMove342), (EN.Certificate.SharedKeys.v21320,
       maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 253), mark7, mark253, template77, [
       (EN.Certificate.SharedKeys.v19812, maskMove342), (EN.Certificate.SharedKeys.v21311,
       maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 255), mark7, mark255, template77, [
       (EN.Certificate.SharedKeys.v19804, maskMove342), (EN.Certificate.SharedKeys.v21302,
       maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 256), mark7, mark256, template77, [
       (EN.Certificate.SharedKeys.v19824, maskMove342), (EN.Certificate.SharedKeys.v21326,
       maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 257), mark7, mark257, template77, [
       (EN.Certificate.SharedKeys.v19823, maskMove342), (EN.Certificate.SharedKeys.v21325,
       maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 259), mark7, mark259, template77, [
       (EN.Certificate.SharedKeys.v19822, maskMove342), (EN.Certificate.SharedKeys.v21322,
       maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 260), mark7, mark260, template77, [
       (EN.Certificate.SharedKeys.v19825, maskMove342), (EN.Certificate.SharedKeys.v21323,
       maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 262), mark7, mark262, template78, [
       (EN.Certificate.SharedKeys.v20882, maskMove373), (EN.Certificate.SharedKeys.v21386,
       maskMove732)]⟩,
     ⟨(blockIndex 7), (blockIndex 263), mark7, mark263, template78, [
       (EN.Certificate.SharedKeys.v20883, maskMove373), (EN.Certificate.SharedKeys.v21387,
       maskMove732)]⟩,
     ⟨(blockIndex 7), (blockIndex 265), mark7, mark265, template78, [
       (EN.Certificate.SharedKeys.v20885, maskMove373), (EN.Certificate.SharedKeys.v21392,
       maskMove732)]⟩,
     ⟨(blockIndex 7), (blockIndex 266), mark7, mark266, template78, [
       (EN.Certificate.SharedKeys.v20886, maskMove373), (EN.Certificate.SharedKeys.v21393,
       maskMove732)]⟩,
     ⟨(blockIndex 7), (blockIndex 268), mark7, mark268, template78, [
       (EN.Certificate.SharedKeys.v20885, maskMove375), (EN.Certificate.SharedKeys.v21389,
       maskMove732)]⟩,
     ⟨(blockIndex 7), (blockIndex 269), mark7, mark269, template78, [
       (EN.Certificate.SharedKeys.v20886, maskMove375), (EN.Certificate.SharedKeys.v21390,
       maskMove732)]⟩] (by checked_rfl)

end Representatives0480

end EN.Certificate.ReplayFlagActions.Block333
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0512


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 271), mark7, mark271, template79, [
      (EN.Certificate.SharedKeys.v20898, maskMove376), (EN.Certificate.SharedKeys.v21403,
      maskMove736)]⟩,
     ⟨(blockIndex 7), (blockIndex 272), mark7, mark272, template79, [
       (EN.Certificate.SharedKeys.v20899, maskMove376), (EN.Certificate.SharedKeys.v21404,
       maskMove736)]⟩,
     ⟨(blockIndex 7), (blockIndex 274), mark7, mark274, template79, [
       (EN.Certificate.SharedKeys.v20894, maskMove376), (EN.Certificate.SharedKeys.v21400,
       maskMove736)]⟩,
     ⟨(blockIndex 7), (blockIndex 275), mark7, mark275, template79, [
       (EN.Certificate.SharedKeys.v20903, maskMove376), (EN.Certificate.SharedKeys.v21409,
       maskMove736)]⟩,
     ⟨(blockIndex 7), (blockIndex 276), mark7, mark276, template79, [
       (EN.Certificate.SharedKeys.v20904, maskMove376), (EN.Certificate.SharedKeys.v21410,
       maskMove736)]⟩,
     ⟨(blockIndex 7), (blockIndex 278), mark7, mark278, template79, [
       (EN.Certificate.SharedKeys.v20901, maskMove376), (EN.Certificate.SharedKeys.v21406,
       maskMove736)]⟩,
     ⟨(blockIndex 7), (blockIndex 279), mark7, mark279, template79, [
       (EN.Certificate.SharedKeys.v20902, maskMove376), (EN.Certificate.SharedKeys.v21407,
       maskMove736)]⟩,
     ⟨(blockIndex 7), (blockIndex 281), mark7, mark281, template80, [
       (EN.Certificate.SharedKeys.v21026, maskMove381), (EN.Certificate.SharedKeys.v21434,
       maskMove748)]⟩,
     ⟨(blockIndex 7), (blockIndex 282), mark7, mark282, template80, [
       (EN.Certificate.SharedKeys.v21027, maskMove381), (EN.Certificate.SharedKeys.v21435,
       maskMove748)]⟩,
     ⟨(blockIndex 7), (blockIndex 284), mark7, mark284, template80, [
       (EN.Certificate.SharedKeys.v21030, maskMove381), (EN.Certificate.SharedKeys.v21437,
       maskMove748)]⟩,
     ⟨(blockIndex 7), (blockIndex 285), mark7, mark285, template80, [
       (EN.Certificate.SharedKeys.v21031, maskMove381), (EN.Certificate.SharedKeys.v21438,
       maskMove748)]⟩,
     ⟨(blockIndex 7), (blockIndex 287), mark7, mark287, template80, [
       (EN.Certificate.SharedKeys.v21029, maskMove381), (EN.Certificate.SharedKeys.v21419,
       maskMove748)]⟩,
     ⟨(blockIndex 7), (blockIndex 288), mark7, mark288, template80, [
       (EN.Certificate.SharedKeys.v21030, maskMove383), (EN.Certificate.SharedKeys.v21425,
       maskMove748)]⟩,
     ⟨(blockIndex 7), (blockIndex 289), mark7, mark289, template80, [
       (EN.Certificate.SharedKeys.v21031, maskMove383), (EN.Certificate.SharedKeys.v21426,
       maskMove749)]⟩,
     ⟨(blockIndex 7), (blockIndex 291), mark7, mark291, template81, [
       (EN.Certificate.SharedKeys.v21047, maskMove384), (EN.Certificate.SharedKeys.v21468,
       maskMove750)]⟩,
     ⟨(blockIndex 7), (blockIndex 292), mark7, mark292, template81, [
       (EN.Certificate.SharedKeys.v21048, maskMove384), (EN.Certificate.SharedKeys.v21469,
       maskMove750)]⟩,
     ⟨(blockIndex 7), (blockIndex 294), mark7, mark294, template81, [
       (EN.Certificate.SharedKeys.v21042, maskMove384), (EN.Certificate.SharedKeys.v21447,
       maskMove750)]⟩,
     ⟨(blockIndex 7), (blockIndex 295), mark7, mark295, template81, [
       (EN.Certificate.SharedKeys.v21053, maskMove384), (EN.Certificate.SharedKeys.v21471,
       maskMove750)]⟩,
     ⟨(blockIndex 7), (blockIndex 296), mark7, mark296, template81, [
       (EN.Certificate.SharedKeys.v21054, maskMove384), (EN.Certificate.SharedKeys.v21472,
       maskMove750)]⟩,
     ⟨(blockIndex 7), (blockIndex 298), mark7, mark298, template81, [
       (EN.Certificate.SharedKeys.v21050, maskMove384), (EN.Certificate.SharedKeys.v21453,
       maskMove750)]⟩,
     ⟨(blockIndex 7), (blockIndex 299), mark7, mark299, template81, [
       (EN.Certificate.SharedKeys.v21051, maskMove384), (EN.Certificate.SharedKeys.v21459,
       maskMove750)]⟩,
     ⟨(blockIndex 7), (blockIndex 300), mark7, mark300, template81, [
       (EN.Certificate.SharedKeys.v21052, maskMove384), (EN.Certificate.SharedKeys.v21460,
       maskMove751)]⟩,
     ⟨(blockIndex 12), (blockIndex 12), mark12, mark12, template55, [
       (EN.Certificate.SharedKeys.v16071, maskMove137), (EN.Certificate.SharedKeys.v17484,
       maskMove502)]⟩,
     ⟨(blockIndex 12), (blockIndex 13), mark12, mark13, template56, [
       (EN.Certificate.SharedKeys.v04359, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 14), mark12, mark14, template55, [
       (EN.Certificate.SharedKeys.v16072, maskMove137), (EN.Certificate.SharedKeys.v17486,
       maskMove502)]⟩,
     ⟨(blockIndex 12), (blockIndex 19), mark12, mark19, template57, [
       (EN.Certificate.SharedKeys.v04334, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 20), mark12, mark20, template58, [
       (EN.Certificate.SharedKeys.v16091, maskMove139), (EN.Certificate.SharedKeys.v17543,
       maskMove504)]⟩,
     ⟨(blockIndex 12), (blockIndex 31), mark12, mark31, template58, [
       (EN.Certificate.SharedKeys.v16096, maskMove139), (EN.Certificate.SharedKeys.v17544,
       maskMove504)]⟩,
     ⟨(blockIndex 12), (blockIndex 32), mark12, mark32, template59, [
       (EN.Certificate.SharedKeys.v16110, maskMove141), (EN.Certificate.SharedKeys.v17575,
       maskMove507)]⟩,
     ⟨(blockIndex 12), (blockIndex 35), mark12, mark35, template59, [
       (EN.Certificate.SharedKeys.v16110, maskMove144), (EN.Certificate.SharedKeys.v17569,
       maskMove507)]⟩,
     ⟨(blockIndex 12), (blockIndex 36), mark12, mark36, template59, [
       (EN.Certificate.SharedKeys.v16114, maskMove141), (EN.Certificate.SharedKeys.v17577,
       maskMove507)]⟩,
     ⟨(blockIndex 12), (blockIndex 39), mark12, mark39, template59, [
       (EN.Certificate.SharedKeys.v16114, maskMove144), (EN.Certificate.SharedKeys.v17576,
       maskMove507)]⟩] (by checked_rfl)

end Representatives0512

namespace Representatives0544


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 40), mark12, mark40, template60, [
      (EN.Certificate.SharedKeys.v04333, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 41), mark12, mark41, template61, [
       (EN.Certificate.SharedKeys.v17058, maskMove149), (EN.Certificate.SharedKeys.v20206,
       maskMove512)]⟩,
     ⟨(blockIndex 12), (blockIndex 42), mark12, mark42, template60, [
       (EN.Certificate.SharedKeys.v04332, maskMove15)]⟩,
     ⟨(blockIndex 12), (blockIndex 43), mark12, mark43, template61, [
       (EN.Certificate.SharedKeys.v17064, maskMove149), (EN.Certificate.SharedKeys.v20213,
       maskMove512)]⟩,
     ⟨(blockIndex 12), (blockIndex 46), mark12, mark46, template60, [
       (EN.Certificate.SharedKeys.v04357, maskMove11)]⟩,
     ⟨(blockIndex 12), (blockIndex 47), mark12, mark47, template61, [
       (EN.Certificate.SharedKeys.v17070, maskMove149), (EN.Certificate.SharedKeys.v20214,
       maskMove512)]⟩,
     ⟨(blockIndex 12), (blockIndex 48), mark12, mark48, template60, [
       (EN.Certificate.SharedKeys.v04356, maskMove15)]⟩,
     ⟨(blockIndex 12), (blockIndex 49), mark12, mark49, template61, [
       (EN.Certificate.SharedKeys.v17071, maskMove149), (EN.Certificate.SharedKeys.v20215,
       maskMove512)]⟩,
     ⟨(blockIndex 12), (blockIndex 52), mark12, mark52, template61, [
       (EN.Certificate.SharedKeys.v17072, maskMove149), (EN.Certificate.SharedKeys.v20216,
       maskMove512)]⟩,
     ⟨(blockIndex 12), (blockIndex 53), mark12, mark53, template62, [
       (EN.Certificate.SharedKeys.v17169, maskMove150), (EN.Certificate.SharedKeys.v20284,
       maskMove513)]⟩,
     ⟨(blockIndex 12), (blockIndex 54), mark12, mark54, template62, [
       (EN.Certificate.SharedKeys.v17181, maskMove150), (EN.Certificate.SharedKeys.v20291,
       maskMove513)]⟩,
     ⟨(blockIndex 12), (blockIndex 56), mark12, mark56, template62, [
       (EN.Certificate.SharedKeys.v17175, maskMove150), (EN.Certificate.SharedKeys.v20277,
       maskMove513)]⟩,
     ⟨(blockIndex 12), (blockIndex 57), mark12, mark57, template62, [
       (EN.Certificate.SharedKeys.v17187, maskMove150), (EN.Certificate.SharedKeys.v20292,
       maskMove513)]⟩,
     ⟨(blockIndex 12), (blockIndex 58), mark12, mark58, template62, [
       (EN.Certificate.SharedKeys.v17188, maskMove150), (EN.Certificate.SharedKeys.v20293,
       maskMove513)]⟩,
     ⟨(blockIndex 12), (blockIndex 60), mark12, mark60, template62, [
       (EN.Certificate.SharedKeys.v17189, maskMove150), (EN.Certificate.SharedKeys.v20294,
       maskMove513)]⟩,
     ⟨(blockIndex 12), (blockIndex 61), mark12, mark61, template63, [
       (EN.Certificate.SharedKeys.v17323, maskMove158), (EN.Certificate.SharedKeys.v20464,
       maskMove518)]⟩,
     ⟨(blockIndex 12), (blockIndex 62), mark12, mark62, template63, [
       (EN.Certificate.SharedKeys.v17330, maskMove158), (EN.Certificate.SharedKeys.v20472,
       maskMove518)]⟩,
     ⟨(blockIndex 12), (blockIndex 64), mark12, mark64, template63, [
       (EN.Certificate.SharedKeys.v17337, maskMove158), (EN.Certificate.SharedKeys.v20474,
       maskMove518)]⟩,
     ⟨(blockIndex 12), (blockIndex 65), mark12, mark65, template63, [
       (EN.Certificate.SharedKeys.v17339, maskMove158), (EN.Certificate.SharedKeys.v20475,
       maskMove518)]⟩,
     ⟨(blockIndex 12), (blockIndex 67), mark12, mark67, template63, [
       (EN.Certificate.SharedKeys.v17338, maskMove158), (EN.Certificate.SharedKeys.v20473,
       maskMove518)]⟩,
     ⟨(blockIndex 12), (blockIndex 68), mark12, mark68, template63, [
       (EN.Certificate.SharedKeys.v17340, maskMove158), (EN.Certificate.SharedKeys.v20476,
       maskMove518)]⟩,
     ⟨(blockIndex 12), (blockIndex 69), mark12, mark69, template64, [
       (EN.Certificate.SharedKeys.v17394, maskMove159), (EN.Certificate.SharedKeys.v20560,
       maskMove519)]⟩,
     ⟨(blockIndex 12), (blockIndex 70), mark12, mark70, template64, [
       (EN.Certificate.SharedKeys.v17401, maskMove159), (EN.Certificate.SharedKeys.v20568,
       maskMove519)]⟩,
     ⟨(blockIndex 12), (blockIndex 72), mark12, mark72, template64, [
       (EN.Certificate.SharedKeys.v17394, maskMove160), (EN.Certificate.SharedKeys.v20552,
       maskMove519)]⟩,
     ⟨(blockIndex 12), (blockIndex 73), mark12, mark73, template64, [
       (EN.Certificate.SharedKeys.v17407, maskMove159), (EN.Certificate.SharedKeys.v20570,
       maskMove519)]⟩,
     ⟨(blockIndex 12), (blockIndex 74), mark12, mark74, template64, [
       (EN.Certificate.SharedKeys.v17408, maskMove159), (EN.Certificate.SharedKeys.v20571,
       maskMove519)]⟩,
     ⟨(blockIndex 12), (blockIndex 76), mark12, mark76, template64, [
       (EN.Certificate.SharedKeys.v17407, maskMove160), (EN.Certificate.SharedKeys.v20569,
       maskMove519)]⟩,
     ⟨(blockIndex 12), (blockIndex 77), mark12, mark77, template64, [
       (EN.Certificate.SharedKeys.v17409, maskMove159), (EN.Certificate.SharedKeys.v20572,
       maskMove519)]⟩,
     ⟨(blockIndex 12), (blockIndex 116), mark12, mark116, template70, [
       (EN.Certificate.SharedKeys.v19201, maskMove224), (EN.Certificate.SharedKeys.v21169,
       maskMove579)]⟩,
     ⟨(blockIndex 12), (blockIndex 118), mark12, mark118, template70, [
       (EN.Certificate.SharedKeys.v19208, maskMove224), (EN.Certificate.SharedKeys.v21174,
       maskMove579)]⟩,
     ⟨(blockIndex 12), (blockIndex 119), mark12, mark119, template70, [
       (EN.Certificate.SharedKeys.v19213, maskMove224), (EN.Certificate.SharedKeys.v21175,
       maskMove579)]⟩,
     ⟨(blockIndex 12), (blockIndex 121), mark12, mark121, template70, [
       (EN.Certificate.SharedKeys.v19214, maskMove224), (EN.Certificate.SharedKeys.v21176,
       maskMove579)]⟩] (by checked_rfl)

end Representatives0544

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0576


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 122), mark12, mark122, template70, [
      (EN.Certificate.SharedKeys.v19215, maskMove224), (EN.Certificate.SharedKeys.v21177,
      maskMove579)]⟩,
     ⟨(blockIndex 12), (blockIndex 124), mark12, mark124, template71, [
       (EN.Certificate.SharedKeys.v19269, maskMove226), (EN.Certificate.SharedKeys.v21198,
       maskMove582)]⟩,
     ⟨(blockIndex 12), (blockIndex 126), mark12, mark126, template71, [
       (EN.Certificate.SharedKeys.v19276, maskMove226), (EN.Certificate.SharedKeys.v21206,
       maskMove582)]⟩,
     ⟨(blockIndex 12), (blockIndex 127), mark12, mark127, template71, [
       (EN.Certificate.SharedKeys.v19262, maskMove226), (EN.Certificate.SharedKeys.v21190,
       maskMove582)]⟩,
     ⟨(blockIndex 12), (blockIndex 128), mark12, mark128, template71, [
       (EN.Certificate.SharedKeys.v19281, maskMove226), (EN.Certificate.SharedKeys.v21214,
       maskMove582)]⟩,
     ⟨(blockIndex 12), (blockIndex 130), mark12, mark130, template71, [
       (EN.Certificate.SharedKeys.v19282, maskMove226), (EN.Certificate.SharedKeys.v21215,
       maskMove582)]⟩,
     ⟨(blockIndex 12), (blockIndex 131), mark12, mark131, template71, [
       (EN.Certificate.SharedKeys.v19283, maskMove226), (EN.Certificate.SharedKeys.v21212,
       maskMove582)]⟩,
     ⟨(blockIndex 12), (blockIndex 133), mark12, mark133, template72, [
       (EN.Certificate.SharedKeys.v19729, maskMove233), (EN.Certificate.SharedKeys.v21277,
       maskMove590)]⟩,
     ⟨(blockIndex 12), (blockIndex 135), mark12, mark135, template72, [
       (EN.Certificate.SharedKeys.v19737, maskMove233), (EN.Certificate.SharedKeys.v21283,
       maskMove590)]⟩,
     ⟨(blockIndex 12), (blockIndex 136), mark12, mark136, template72, [
       (EN.Certificate.SharedKeys.v19744, maskMove233), (EN.Certificate.SharedKeys.v21285,
       maskMove590)]⟩,
     ⟨(blockIndex 12), (blockIndex 138), mark12, mark138, template72, [
       (EN.Certificate.SharedKeys.v19745, maskMove233), (EN.Certificate.SharedKeys.v21286,
       maskMove590)]⟩,
     ⟨(blockIndex 12), (blockIndex 139), mark12, mark139, template72, [
       (EN.Certificate.SharedKeys.v19743, maskMove233), (EN.Certificate.SharedKeys.v21284,
       maskMove590)]⟩,
     ⟨(blockIndex 12), (blockIndex 140), mark12, mark140, template72, [
       (EN.Certificate.SharedKeys.v19746, maskMove233), (EN.Certificate.SharedKeys.v21287,
       maskMove590)]⟩,
     ⟨(blockIndex 12), (blockIndex 142), mark12, mark142, template73, [
       (EN.Certificate.SharedKeys.v19813, maskMove235), (EN.Certificate.SharedKeys.v21312,
       maskMove593)]⟩,
     ⟨(blockIndex 12), (blockIndex 144), mark12, mark144, template73, [
       (EN.Certificate.SharedKeys.v19821, maskMove235), (EN.Certificate.SharedKeys.v21321,
       maskMove593)]⟩,
     ⟨(blockIndex 12), (blockIndex 145), mark12, mark145, template73, [
       (EN.Certificate.SharedKeys.v19805, maskMove235), (EN.Certificate.SharedKeys.v21303,
       maskMove593)]⟩,
     ⟨(blockIndex 12), (blockIndex 146), mark12, mark146, template73, [
       (EN.Certificate.SharedKeys.v19828, maskMove235), (EN.Certificate.SharedKeys.v21331,
       maskMove593)]⟩,
     ⟨(blockIndex 12), (blockIndex 148), mark12, mark148, template73, [
       (EN.Certificate.SharedKeys.v19829, maskMove235), (EN.Certificate.SharedKeys.v21332,
       maskMove593)]⟩,
     ⟨(blockIndex 12), (blockIndex 149), mark12, mark149, template73, [
       (EN.Certificate.SharedKeys.v19827, maskMove235), (EN.Certificate.SharedKeys.v21328,
       maskMove593)]⟩,
     ⟨(blockIndex 12), (blockIndex 150), mark12, mark150, template73, [
       (EN.Certificate.SharedKeys.v19830, maskMove235), (EN.Certificate.SharedKeys.v21329,
       maskMove593)]⟩,
     ⟨(blockIndex 12), (blockIndex 262), mark12, mark262, template78, [
       (EN.Certificate.SharedKeys.v20884, maskMove373), (EN.Certificate.SharedKeys.v21388,
       maskMove732)]⟩,
     ⟨(blockIndex 12), (blockIndex 265), mark12, mark265, template78, [
       (EN.Certificate.SharedKeys.v20888, maskMove373), (EN.Certificate.SharedKeys.v21396,
       maskMove732)]⟩,
     ⟨(blockIndex 12), (blockIndex 268), mark12, mark268, template78, [
       (EN.Certificate.SharedKeys.v20888, maskMove375), (EN.Certificate.SharedKeys.v21391,
       maskMove734)]⟩,
     ⟨(blockIndex 12), (blockIndex 271), mark12, mark271, template79, [
       (EN.Certificate.SharedKeys.v20900, maskMove376), (EN.Certificate.SharedKeys.v21405,
       maskMove736)]⟩,
     ⟨(blockIndex 12), (blockIndex 274), mark12, mark274, template79, [
       (EN.Certificate.SharedKeys.v20895, maskMove376), (EN.Certificate.SharedKeys.v21401,
       maskMove736)]⟩,
     ⟨(blockIndex 12), (blockIndex 275), mark12, mark275, template79, [
       (EN.Certificate.SharedKeys.v20907, maskMove376), (EN.Certificate.SharedKeys.v21413,
       maskMove736)]⟩,
     ⟨(blockIndex 12), (blockIndex 278), mark12, mark278, template79, [
       (EN.Certificate.SharedKeys.v20906, maskMove376), (EN.Certificate.SharedKeys.v21408,
       maskMove738)]⟩,
     ⟨(blockIndex 12), (blockIndex 281), mark12, mark281, template80, [
       (EN.Certificate.SharedKeys.v21028, maskMove381), (EN.Certificate.SharedKeys.v21436,
       maskMove748)]⟩,
     ⟨(blockIndex 12), (blockIndex 284), mark12, mark284, template80, [
       (EN.Certificate.SharedKeys.v21034, maskMove381), (EN.Certificate.SharedKeys.v21440,
       maskMove748)]⟩,
     ⟨(blockIndex 12), (blockIndex 287), mark12, mark287, template80, [
       (EN.Certificate.SharedKeys.v21033, maskMove381), (EN.Certificate.SharedKeys.v21420,
       maskMove748)]⟩,
     ⟨(blockIndex 12), (blockIndex 288), mark12, mark288, template80, [
       (EN.Certificate.SharedKeys.v21034, maskMove383), (EN.Certificate.SharedKeys.v21427,
       maskMove748)]⟩,
     ⟨(blockIndex 12), (blockIndex 291), mark12, mark291, template81, [
       (EN.Certificate.SharedKeys.v21049, maskMove384), (EN.Certificate.SharedKeys.v21470,
       maskMove750)]⟩] (by checked_rfl)

end Representatives0576

namespace Representatives0608


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 294), mark12, mark294, template81, [
      (EN.Certificate.SharedKeys.v21043, maskMove384), (EN.Certificate.SharedKeys.v21448,
      maskMove750)]⟩,
     ⟨(blockIndex 12), (blockIndex 295), mark12, mark295, template81, [
       (EN.Certificate.SharedKeys.v21058, maskMove384), (EN.Certificate.SharedKeys.v21474,
       maskMove750)]⟩,
     ⟨(blockIndex 12), (blockIndex 298), mark12, mark298, template81, [
       (EN.Certificate.SharedKeys.v21056, maskMove384), (EN.Certificate.SharedKeys.v21454,
       maskMove750)]⟩,
     ⟨(blockIndex 12), (blockIndex 299), mark12, mark299, template81, [
       (EN.Certificate.SharedKeys.v21057, maskMove384), (EN.Certificate.SharedKeys.v21461,
       maskMove750)]⟩,
     ⟨(blockIndex 13), (blockIndex 13), mark13, mark13, template28, [
       (EN.Certificate.SharedKeys.v01704, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 14), mark13, mark14, template29, [
       (EN.Certificate.SharedKeys.v04365, maskMove11)]⟩,
     ⟨(blockIndex 13), (blockIndex 15), mark13, mark15, template28, [
       (EN.Certificate.SharedKeys.v01720, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 16), mark13, mark16, template29, [
       (EN.Certificate.SharedKeys.v04371, maskMove11)]⟩,
     ⟨(blockIndex 13), (blockIndex 19), mark13, mark19, template30, [
       (EN.Certificate.SharedKeys.v01737, maskMove0)]⟩,
     ⟨(blockIndex 13), (blockIndex 20), mark13, mark20, template31, [
       (EN.Certificate.SharedKeys.v04340, maskMove16)]⟩,
     ⟨(blockIndex 13), (blockIndex 21), mark13, mark21, template30, [
       (EN.Certificate.SharedKeys.v01750, maskMove2)]⟩,
     ⟨(blockIndex 13), (blockIndex 22), mark13, mark22, template31, [
       (EN.Certificate.SharedKeys.v04347, maskMove16)]⟩,
     ⟨(blockIndex 13), (blockIndex 32), mark13, mark32, template32, [
       (EN.Certificate.SharedKeys.v04461, maskMove25)]⟩,
     ⟨(blockIndex 13), (blockIndex 33), mark13, mark33, template32, [
       (EN.Certificate.SharedKeys.v04465, maskMove25)]⟩,
     ⟨(blockIndex 13), (blockIndex 35), mark13, mark35, template32, [
       (EN.Certificate.SharedKeys.v04465, maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 36), mark13, mark36, template32, [
       (EN.Certificate.SharedKeys.v04451, maskMove25)]⟩,
     ⟨(blockIndex 13), (blockIndex 37), mark13, mark37, template32, [
       (EN.Certificate.SharedKeys.v04456, maskMove25)]⟩,
     ⟨(blockIndex 13), (blockIndex 39), mark13, mark39, template32, [
       (EN.Certificate.SharedKeys.v04456, maskMove26)]⟩,
     ⟨(blockIndex 13), (blockIndex 40), mark13, mark40, template33, [
       (EN.Certificate.SharedKeys.v01735, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 41), mark13, mark41, template34, [
       (EN.Certificate.SharedKeys.v07424, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 42), mark13, mark42, template33, [
       (EN.Certificate.SharedKeys.v01748, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 43), mark13, mark43, template34, [
       (EN.Certificate.SharedKeys.v07430, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 46), mark13, mark46, template33, [
       (EN.Certificate.SharedKeys.v01703, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 47), mark13, mark47, template34, [
       (EN.Certificate.SharedKeys.v07411, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 48), mark13, mark48, template33, [
       (EN.Certificate.SharedKeys.v01719, maskMove8)]⟩,
     ⟨(blockIndex 13), (blockIndex 49), mark13, mark49, template34, [
       (EN.Certificate.SharedKeys.v07418, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 52), mark13, mark52, template34, [
       (EN.Certificate.SharedKeys.v07436, maskMove31)]⟩,
     ⟨(blockIndex 13), (blockIndex 53), mark13, mark53, template35, [
       (EN.Certificate.SharedKeys.v07735, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 54), mark13, mark54, template35, [
       (EN.Certificate.SharedKeys.v07800, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 56), mark13, mark56, template35, [
       (EN.Certificate.SharedKeys.v07767, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 57), mark13, mark57, template35, [
       (EN.Certificate.SharedKeys.v07827, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 58), mark13, mark58, template35, [
       (EN.Certificate.SharedKeys.v07834, maskMove32)]⟩] (by checked_rfl)

end Representatives0608

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0640


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 60), mark13, mark60, template35, [
      (EN.Certificate.SharedKeys.v07840, maskMove32)]⟩,
     ⟨(blockIndex 13), (blockIndex 61), mark13, mark61, template36, [
       (EN.Certificate.SharedKeys.v07734, maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 62), mark13, mark62, template36, [
       (EN.Certificate.SharedKeys.v07741, maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 64), mark13, mark64, template36, [
       (EN.Certificate.SharedKeys.v07715, maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 65), mark13, mark65, template36, [
       (EN.Certificate.SharedKeys.v07728, maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 67), mark13, mark67, template36, [
       (EN.Certificate.SharedKeys.v07721, maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 68), mark13, mark68, template36, [
       (EN.Certificate.SharedKeys.v07747, maskMove33)]⟩,
     ⟨(blockIndex 13), (blockIndex 69), mark13, mark69, template37, [
       (EN.Certificate.SharedKeys.v08089, maskMove37)]⟩,
     ⟨(blockIndex 13), (blockIndex 70), mark13, mark70, template37, [
       (EN.Certificate.SharedKeys.v08099, maskMove37)]⟩,
     ⟨(blockIndex 13), (blockIndex 72), mark13, mark72, template37, [
       (EN.Certificate.SharedKeys.v08093, maskMove37)]⟩,
     ⟨(blockIndex 13), (blockIndex 73), mark13, mark73, template37, [
       (EN.Certificate.SharedKeys.v08071, maskMove37)]⟩,
     ⟨(blockIndex 13), (blockIndex 74), mark13, mark74, template37, [
       (EN.Certificate.SharedKeys.v08083, maskMove37)]⟩,
     ⟨(blockIndex 13), (blockIndex 76), mark13, mark76, template37, [
       (EN.Certificate.SharedKeys.v08076, maskMove37)]⟩,
     ⟨(blockIndex 13), (blockIndex 77), mark13, mark77, template37, [
       (EN.Certificate.SharedKeys.v08105, maskMove37)]⟩,
     ⟨(blockIndex 13), (blockIndex 78), mark13, mark78, template38, [
       (EN.Certificate.SharedKeys.v01734, maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 79), mark13, mark79, template39, [
       (EN.Certificate.SharedKeys.v07456, maskMove41)]⟩,
     ⟨(blockIndex 13), (blockIndex 80), mark13, mark80, template38, [
       (EN.Certificate.SharedKeys.v01747, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 81), mark13, mark81, template39, [
       (EN.Certificate.SharedKeys.v07431, maskMove39)]⟩,
     ⟨(blockIndex 13), (blockIndex 82), mark13, mark82, template38, [
       (EN.Certificate.SharedKeys.v01746, maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 83), mark13, mark83, template39, [
       (EN.Certificate.SharedKeys.v07461, maskMove41)]⟩,
     ⟨(blockIndex 13), (blockIndex 84), mark13, mark84, template38, [
       (EN.Certificate.SharedKeys.v01702, maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 85), mark13, mark85, template39, [
       (EN.Certificate.SharedKeys.v07443, maskMove41)]⟩,
     ⟨(blockIndex 13), (blockIndex 86), mark13, mark86, template38, [
       (EN.Certificate.SharedKeys.v01719, maskMove6)]⟩,
     ⟨(blockIndex 13), (blockIndex 87), mark13, mark87, template39, [
       (EN.Certificate.SharedKeys.v07418, maskMove41)]⟩,
     ⟨(blockIndex 13), (blockIndex 88), mark13, mark88, template38, [
       (EN.Certificate.SharedKeys.v01718, maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 89), mark13, mark89, template39, [
       (EN.Certificate.SharedKeys.v07449, maskMove41)]⟩,
     ⟨(blockIndex 13), (blockIndex 90), mark13, mark90, template39, [
       (EN.Certificate.SharedKeys.v07467, maskMove41)]⟩,
     ⟨(blockIndex 13), (blockIndex 91), mark13, mark91, template40, [
       (EN.Certificate.SharedKeys.v07807, maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 92), mark13, mark92, template40, [
       (EN.Certificate.SharedKeys.v07742, maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 93), mark13, mark93, template40, [
       (EN.Certificate.SharedKeys.v07814, maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 94), mark13, mark94, template40, [
       (EN.Certificate.SharedKeys.v07774, maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 95), mark13, mark95, template40, [
       (EN.Certificate.SharedKeys.v07847, maskMove43)]⟩] (by checked_rfl)

end Representatives0640

namespace Representatives0672


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 96), mark13, mark96, template40, [
      (EN.Certificate.SharedKeys.v07834, maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 97), mark13, mark97, template40, [
       (EN.Certificate.SharedKeys.v07853, maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 98), mark13, mark98, template40, [
       (EN.Certificate.SharedKeys.v07860, maskMove43)]⟩,
     ⟨(blockIndex 13), (blockIndex 99), mark13, mark99, template41, [
       (EN.Certificate.SharedKeys.v07806, maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 100), mark13, mark100, template41, [
       (EN.Certificate.SharedKeys.v07799, maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 101), mark13, mark101, template41, [
       (EN.Certificate.SharedKeys.v07813, maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 102), mark13, mark102, template41, [
       (EN.Certificate.SharedKeys.v07786, maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 103), mark13, mark103, template41, [
       (EN.Certificate.SharedKeys.v07728, maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 104), mark13, mark104, template41, [
       (EN.Certificate.SharedKeys.v07792, maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 105), mark13, mark105, template41, [
       (EN.Certificate.SharedKeys.v07760, maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 106), mark13, mark106, template41, [
       (EN.Certificate.SharedKeys.v07820, maskMove45)]⟩,
     ⟨(blockIndex 13), (blockIndex 107), mark13, mark107, template42, [
       (EN.Certificate.SharedKeys.v08122, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 108), mark13, mark108, template42, [
       (EN.Certificate.SharedKeys.v08100, maskMove47)]⟩,
     ⟨(blockIndex 13), (blockIndex 109), mark13, mark109, template42, [
       (EN.Certificate.SharedKeys.v08126, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 110), mark13, mark110, template42, [
       (EN.Certificate.SharedKeys.v08100, maskMove48)]⟩,
     ⟨(blockIndex 13), (blockIndex 111), mark13, mark111, template42, [
       (EN.Certificate.SharedKeys.v08111, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 112), mark13, mark112, template42, [
       (EN.Certificate.SharedKeys.v08083, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 113), mark13, mark113, template42, [
       (EN.Certificate.SharedKeys.v08116, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 114), mark13, mark114, template42, [
       (EN.Certificate.SharedKeys.v08083, maskMove51)]⟩,
     ⟨(blockIndex 13), (blockIndex 115), mark13, mark115, template42, [
       (EN.Certificate.SharedKeys.v08131, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 116), mark13, mark116, template43, [
       (EN.Certificate.SharedKeys.v10935, maskMove59)]⟩,
     ⟨(blockIndex 13), (blockIndex 117), mark13, mark117, template43, [
       (EN.Certificate.SharedKeys.v10948, maskMove59)]⟩,
     ⟨(blockIndex 13), (blockIndex 118), mark13, mark118, template43, [
       (EN.Certificate.SharedKeys.v10954, maskMove55)]⟩,
     ⟨(blockIndex 13), (blockIndex 119), mark13, mark119, template43, [
       (EN.Certificate.SharedKeys.v10931, maskMove59)]⟩,
     ⟨(blockIndex 13), (blockIndex 120), mark13, mark120, template43, [
       (EN.Certificate.SharedKeys.v10937, maskMove55)]⟩,
     ⟨(blockIndex 13), (blockIndex 121), mark13, mark121, template43, [
       (EN.Certificate.SharedKeys.v10944, maskMove55)]⟩,
     ⟨(blockIndex 13), (blockIndex 122), mark13, mark122, template43, [
       (EN.Certificate.SharedKeys.v10941, maskMove59)]⟩,
     ⟨(blockIndex 13), (blockIndex 123), mark13, mark123, template43, [
       (EN.Certificate.SharedKeys.v10951, maskMove59)]⟩,
     ⟨(blockIndex 13), (blockIndex 124), mark13, mark124, template44, [
       (EN.Certificate.SharedKeys.v11141, maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 125), mark13, mark125, template44, [
       (EN.Certificate.SharedKeys.v11148, maskMove62)]⟩,
     ⟨(blockIndex 13), (blockIndex 126), mark13, mark126, template44, [
       (EN.Certificate.SharedKeys.v11182, maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 127), mark13, mark127, template44, [
       (EN.Certificate.SharedKeys.v11101, maskMove61)]⟩] (by checked_rfl)

end Representatives0672

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0704


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 128), mark13, mark128, template44, [
      (EN.Certificate.SharedKeys.v11202, maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 129), mark13, mark129, template44, [
       (EN.Certificate.SharedKeys.v11208, maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 130), mark13, mark130, template44, [
       (EN.Certificate.SharedKeys.v11215, maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 131), mark13, mark131, template44, [
       (EN.Certificate.SharedKeys.v11222, maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 132), mark13, mark132, template44, [
       (EN.Certificate.SharedKeys.v11229, maskMove61)]⟩,
     ⟨(blockIndex 13), (blockIndex 133), mark13, mark133, template45, [
       (EN.Certificate.SharedKeys.v11140, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 134), mark13, mark134, template45, [
       (EN.Certificate.SharedKeys.v11147, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 135), mark13, mark135, template45, [
       (EN.Certificate.SharedKeys.v11154, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 136), mark13, mark136, template45, [
       (EN.Certificate.SharedKeys.v11120, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 137), mark13, mark137, template45, [
       (EN.Certificate.SharedKeys.v11126, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 138), mark13, mark138, template45, [
       (EN.Certificate.SharedKeys.v11133, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 139), mark13, mark139, template45, [
       (EN.Certificate.SharedKeys.v11087, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 140), mark13, mark140, template45, [
       (EN.Certificate.SharedKeys.v11161, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 141), mark13, mark141, template45, [
       (EN.Certificate.SharedKeys.v11168, maskMove63)]⟩,
     ⟨(blockIndex 13), (blockIndex 142), mark13, mark142, template46, [
       (EN.Certificate.SharedKeys.v11550, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 143), mark13, mark143, template46, [
       (EN.Certificate.SharedKeys.v11555, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 144), mark13, mark144, template46, [
       (EN.Certificate.SharedKeys.v11561, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 145), mark13, mark145, template46, [
       (EN.Certificate.SharedKeys.v11511, maskMove65)]⟩,
     ⟨(blockIndex 13), (blockIndex 146), mark13, mark146, template46, [
       (EN.Certificate.SharedKeys.v11530, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 147), mark13, mark147, template46, [
       (EN.Certificate.SharedKeys.v11536, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 148), mark13, mark148, template46, [
       (EN.Certificate.SharedKeys.v11543, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 149), mark13, mark149, template46, [
       (EN.Certificate.SharedKeys.v11492, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 150), mark13, mark150, template46, [
       (EN.Certificate.SharedKeys.v11568, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 151), mark13, mark151, template46, [
       (EN.Certificate.SharedKeys.v11575, maskMove67)]⟩,
     ⟨(blockIndex 13), (blockIndex 226), mark13, mark226, template47, [
       (EN.Certificate.SharedKeys.v10966, maskMove90)]⟩,
     ⟨(blockIndex 13), (blockIndex 227), mark13, mark227, template47, [
       (EN.Certificate.SharedKeys.v10955, maskMove89)]⟩,
     ⟨(blockIndex 13), (blockIndex 229), mark13, mark229, template47, [
       (EN.Certificate.SharedKeys.v10960, maskMove90)]⟩,
     ⟨(blockIndex 13), (blockIndex 230), mark13, mark230, template47, [
       (EN.Certificate.SharedKeys.v10944, maskMove90)]⟩,
     ⟨(blockIndex 13), (blockIndex 232), mark13, mark232, template47, [
       (EN.Certificate.SharedKeys.v10969, maskMove92)]⟩,
     ⟨(blockIndex 13), (blockIndex 234), mark13, mark234, template48, [
       (EN.Certificate.SharedKeys.v11188, maskMove93)]⟩,
     ⟨(blockIndex 13), (blockIndex 235), mark13, mark235, template48, [
       (EN.Certificate.SharedKeys.v11155, maskMove93)]⟩,
     ⟨(blockIndex 13), (blockIndex 237), mark13, mark237, template48, [
       (EN.Certificate.SharedKeys.v11107, maskMove93)]⟩] (by checked_rfl)

end Representatives0704

namespace Representatives0736


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 238), mark13, mark238, template48, [
      (EN.Certificate.SharedKeys.v11235, maskMove93)]⟩,
     ⟨(blockIndex 13), (blockIndex 239), mark13, mark239, template48, [
       (EN.Certificate.SharedKeys.v11215, maskMove93)]⟩,
     ⟨(blockIndex 13), (blockIndex 241), mark13, mark241, template48, [
       (EN.Certificate.SharedKeys.v11242, maskMove93)]⟩,
     ⟨(blockIndex 13), (blockIndex 243), mark13, mark243, template49, [
       (EN.Certificate.SharedKeys.v11187, maskMove94)]⟩,
     ⟨(blockIndex 13), (blockIndex 244), mark13, mark244, template49, [
       (EN.Certificate.SharedKeys.v11181, maskMove94)]⟩,
     ⟨(blockIndex 13), (blockIndex 246), mark13, mark246, template49, [
       (EN.Certificate.SharedKeys.v11174, maskMove94)]⟩,
     ⟨(blockIndex 13), (blockIndex 247), mark13, mark247, template49, [
       (EN.Certificate.SharedKeys.v11133, maskMove94)]⟩,
     ⟨(blockIndex 13), (blockIndex 249), mark13, mark249, template49, [
       (EN.Certificate.SharedKeys.v11093, maskMove94)]⟩,
     ⟨(blockIndex 13), (blockIndex 250), mark13, mark250, template49, [
       (EN.Certificate.SharedKeys.v11194, maskMove94)]⟩,
     ⟨(blockIndex 13), (blockIndex 252), mark13, mark252, template50, [
       (EN.Certificate.SharedKeys.v11587, maskMove97)]⟩,
     ⟨(blockIndex 13), (blockIndex 253), mark13, mark253, template50, [
       (EN.Certificate.SharedKeys.v11562, maskMove96)]⟩,
     ⟨(blockIndex 13), (blockIndex 255), mark13, mark255, template50, [
       (EN.Certificate.SharedKeys.v11517, maskMove96)]⟩,
     ⟨(blockIndex 13), (blockIndex 256), mark13, mark256, template50, [
       (EN.Certificate.SharedKeys.v11581, maskMove97)]⟩,
     ⟨(blockIndex 13), (blockIndex 257), mark13, mark257, template50, [
       (EN.Certificate.SharedKeys.v11543, maskMove97)]⟩,
     ⟨(blockIndex 13), (blockIndex 259), mark13, mark259, template50, [
       (EN.Certificate.SharedKeys.v11498, maskMove97)]⟩,
     ⟨(blockIndex 13), (blockIndex 260), mark13, mark260, template50, [
       (EN.Certificate.SharedKeys.v11593, maskMove97)]⟩,
     ⟨(blockIndex 13), (blockIndex 262), mark13, mark262, template51, [
       (EN.Certificate.SharedKeys.v11766, maskMove110)]⟩,
     ⟨(blockIndex 13), (blockIndex 263), mark13, mark263, template51, [
       (EN.Certificate.SharedKeys.v11771, maskMove110)]⟩,
     ⟨(blockIndex 13), (blockIndex 265), mark13, mark265, template51, [
       (EN.Certificate.SharedKeys.v11762, maskMove114)]⟩,
     ⟨(blockIndex 13), (blockIndex 266), mark13, mark266, template51, [
       (EN.Certificate.SharedKeys.v11767, maskMove105)]⟩,
     ⟨(blockIndex 13), (blockIndex 268), mark13, mark268, template51, [
       (EN.Certificate.SharedKeys.v11765, maskMove115)]⟩,
     ⟨(blockIndex 13), (blockIndex 269), mark13, mark269, template51, [
       (EN.Certificate.SharedKeys.v11770, maskMove114)]⟩,
     ⟨(blockIndex 13), (blockIndex 271), mark13, mark271, template52, [
       (EN.Certificate.SharedKeys.v11814, maskMove116)]⟩,
     ⟨(blockIndex 13), (blockIndex 272), mark13, mark272, template52, [
       (EN.Certificate.SharedKeys.v11821, maskMove117)]⟩,
     ⟨(blockIndex 13), (blockIndex 274), mark13, mark274, template52, [
       (EN.Certificate.SharedKeys.v11786, maskMove120)]⟩,
     ⟨(blockIndex 13), (blockIndex 275), mark13, mark275, template52, [
       (EN.Certificate.SharedKeys.v11826, maskMove120)]⟩,
     ⟨(blockIndex 13), (blockIndex 276), mark13, mark276, template52, [
       (EN.Certificate.SharedKeys.v11831, maskMove120)]⟩,
     ⟨(blockIndex 13), (blockIndex 278), mark13, mark278, template52, [
       (EN.Certificate.SharedKeys.v11813, maskMove120)]⟩,
     ⟨(blockIndex 13), (blockIndex 279), mark13, mark279, template52, [
       (EN.Certificate.SharedKeys.v11820, maskMove121)]⟩,
     ⟨(blockIndex 13), (blockIndex 281), mark13, mark281, template53, [
       (EN.Certificate.SharedKeys.v11812, maskMove122)]⟩,
     ⟨(blockIndex 13), (blockIndex 282), mark13, mark282, template53, [
       (EN.Certificate.SharedKeys.v11819, maskMove122)]⟩,
     ⟨(blockIndex 13), (blockIndex 284), mark13, mark284, template53, [
       (EN.Certificate.SharedKeys.v11790, maskMove122)]⟩] (by checked_rfl)

end Representatives0736

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0768


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 285), mark13, mark285, template53, [
      (EN.Certificate.SharedKeys.v11796, maskMove122)]⟩,
     ⟨(blockIndex 13), (blockIndex 287), mark13, mark287, template53, [
       (EN.Certificate.SharedKeys.v11779, maskMove122)]⟩,
     ⟨(blockIndex 13), (blockIndex 288), mark13, mark288, template53, [
       (EN.Certificate.SharedKeys.v11802, maskMove122)]⟩,
     ⟨(blockIndex 13), (blockIndex 289), mark13, mark289, template53, [
       (EN.Certificate.SharedKeys.v11807, maskMove122)]⟩,
     ⟨(blockIndex 13), (blockIndex 291), mark13, mark291, template54, [
       (EN.Certificate.SharedKeys.v11897, maskMove134)]⟩,
     ⟨(blockIndex 13), (blockIndex 292), mark13, mark292, template54, [
       (EN.Certificate.SharedKeys.v11902, maskMove134)]⟩,
     ⟨(blockIndex 13), (blockIndex 294), mark13, mark294, template54, [
       (EN.Certificate.SharedKeys.v11857, maskMove130)]⟩,
     ⟨(blockIndex 13), (blockIndex 295), mark13, mark295, template54, [
       (EN.Certificate.SharedKeys.v11885, maskMove134)]⟩,
     ⟨(blockIndex 13), (blockIndex 296), mark13, mark296, template54, [
       (EN.Certificate.SharedKeys.v11891, maskMove134)]⟩,
     ⟨(blockIndex 13), (blockIndex 298), mark13, mark298, template54, [
       (EN.Certificate.SharedKeys.v11850, maskMove134)]⟩,
     ⟨(blockIndex 13), (blockIndex 299), mark13, mark299, template54, [
       (EN.Certificate.SharedKeys.v11872, maskMove134)]⟩,
     ⟨(blockIndex 13), (blockIndex 300), mark13, mark300, template54, [
       (EN.Certificate.SharedKeys.v11879, maskMove135)]⟩,
     ⟨(blockIndex 14), (blockIndex 14), mark14, mark14, template55, [
       (EN.Certificate.SharedKeys.v16073, maskMove137), (EN.Certificate.SharedKeys.v17493,
       maskMove502)]⟩,
     ⟨(blockIndex 14), (blockIndex 16), mark14, mark16, template55, [
       (EN.Certificate.SharedKeys.v16074, maskMove137), (EN.Certificate.SharedKeys.v17494,
       maskMove502)]⟩,
     ⟨(blockIndex 14), (blockIndex 20), mark14, mark20, template58, [
       (EN.Certificate.SharedKeys.v16092, maskMove139), (EN.Certificate.SharedKeys.v17549,
       maskMove504)]⟩,
     ⟨(blockIndex 14), (blockIndex 22), mark14, mark22, template58, [
       (EN.Certificate.SharedKeys.v16093, maskMove140), (EN.Certificate.SharedKeys.v17550,
       maskMove505)]⟩,
     ⟨(blockIndex 14), (blockIndex 32), mark14, mark32, template59, [
       (EN.Certificate.SharedKeys.v16111, maskMove141), (EN.Certificate.SharedKeys.v17582,
       maskMove507)]⟩,
     ⟨(blockIndex 14), (blockIndex 33), mark14, mark33, template59, [
       (EN.Certificate.SharedKeys.v16112, maskMove143), (EN.Certificate.SharedKeys.v17583,
       maskMove508)]⟩,
     ⟨(blockIndex 14), (blockIndex 35), mark14, mark35, template59, [
       (EN.Certificate.SharedKeys.v16112, maskMove144), (EN.Certificate.SharedKeys.v17572,
       maskMove507)]⟩,
     ⟨(blockIndex 14), (blockIndex 36), mark14, mark36, template59, [
       (EN.Certificate.SharedKeys.v16115, maskMove141), (EN.Certificate.SharedKeys.v17588,
       maskMove507)]⟩,
     ⟨(blockIndex 14), (blockIndex 37), mark14, mark37, template59, [
       (EN.Certificate.SharedKeys.v16116, maskMove141), (EN.Certificate.SharedKeys.v17589,
       maskMove507)]⟩,
     ⟨(blockIndex 14), (blockIndex 39), mark14, mark39, template59, [
       (EN.Certificate.SharedKeys.v16116, maskMove142), (EN.Certificate.SharedKeys.v17586,
       maskMove507)]⟩,
     ⟨(blockIndex 14), (blockIndex 40), mark14, mark40, template60, [
       (EN.Certificate.SharedKeys.v04339, maskMove11)]⟩,
     ⟨(blockIndex 14), (blockIndex 41), mark14, mark41, template61, [
       (EN.Certificate.SharedKeys.v17059, maskMove149), (EN.Certificate.SharedKeys.v20208,
       maskMove512)]⟩,
     ⟨(blockIndex 14), (blockIndex 42), mark14, mark42, template60, [
       (EN.Certificate.SharedKeys.v04345, maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 43), mark14, mark43, template61, [
       (EN.Certificate.SharedKeys.v17065, maskMove149), (EN.Certificate.SharedKeys.v20220,
       maskMove512)]⟩,
     ⟨(blockIndex 14), (blockIndex 46), mark14, mark46, template60, [
       (EN.Certificate.SharedKeys.v04363, maskMove11)]⟩,
     ⟨(blockIndex 14), (blockIndex 47), mark14, mark47, template61, [
       (EN.Certificate.SharedKeys.v17073, maskMove149), (EN.Certificate.SharedKeys.v20225,
       maskMove512)]⟩,
     ⟨(blockIndex 14), (blockIndex 48), mark14, mark48, template60, [
       (EN.Certificate.SharedKeys.v04369, maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 49), mark14, mark49, template61, [
       (EN.Certificate.SharedKeys.v17074, maskMove149), (EN.Certificate.SharedKeys.v20226,
       maskMove512)]⟩,
     ⟨(blockIndex 14), (blockIndex 52), mark14, mark52, template61, [
       (EN.Certificate.SharedKeys.v17075, maskMove149), (EN.Certificate.SharedKeys.v20227,
       maskMove512)]⟩,
     ⟨(blockIndex 14), (blockIndex 53), mark14, mark53, template62, [
       (EN.Certificate.SharedKeys.v17170, maskMove150), (EN.Certificate.SharedKeys.v20286,
       maskMove513)]⟩] (by checked_rfl)

end Representatives0768

namespace Representatives0800


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 54), mark14, mark54, template62, [
      (EN.Certificate.SharedKeys.v17182, maskMove150), (EN.Certificate.SharedKeys.v20298,
      maskMove513)]⟩,
     ⟨(blockIndex 14), (blockIndex 56), mark14, mark56, template62, [
       (EN.Certificate.SharedKeys.v17176, maskMove150), (EN.Certificate.SharedKeys.v20279,
       maskMove513)]⟩,
     ⟨(blockIndex 14), (blockIndex 57), mark14, mark57, template62, [
       (EN.Certificate.SharedKeys.v17190, maskMove150), (EN.Certificate.SharedKeys.v20303,
       maskMove513)]⟩,
     ⟨(blockIndex 14), (blockIndex 58), mark14, mark58, template62, [
       (EN.Certificate.SharedKeys.v17191, maskMove150), (EN.Certificate.SharedKeys.v20304,
       maskMove513)]⟩,
     ⟨(blockIndex 14), (blockIndex 60), mark14, mark60, template62, [
       (EN.Certificate.SharedKeys.v17192, maskMove150), (EN.Certificate.SharedKeys.v20305,
       maskMove513)]⟩,
     ⟨(blockIndex 14), (blockIndex 61), mark14, mark61, template63, [
       (EN.Certificate.SharedKeys.v17324, maskMove158), (EN.Certificate.SharedKeys.v20467,
       maskMove518)]⟩,
     ⟨(blockIndex 14), (blockIndex 62), mark14, mark62, template63, [
       (EN.Certificate.SharedKeys.v17331, maskMove158), (EN.Certificate.SharedKeys.v20481,
       maskMove518)]⟩,
     ⟨(blockIndex 14), (blockIndex 64), mark14, mark64, template63, [
       (EN.Certificate.SharedKeys.v17341, maskMove158), (EN.Certificate.SharedKeys.v20491,
       maskMove518)]⟩,
     ⟨(blockIndex 14), (blockIndex 65), mark14, mark65, template63, [
       (EN.Certificate.SharedKeys.v17343, maskMove158), (EN.Certificate.SharedKeys.v20492,
       maskMove518)]⟩,
     ⟨(blockIndex 14), (blockIndex 67), mark14, mark67, template63, [
       (EN.Certificate.SharedKeys.v17342, maskMove158), (EN.Certificate.SharedKeys.v20487,
       maskMove518)]⟩,
     ⟨(blockIndex 14), (blockIndex 68), mark14, mark68, template63, [
       (EN.Certificate.SharedKeys.v17344, maskMove158), (EN.Certificate.SharedKeys.v20493,
       maskMove518)]⟩,
     ⟨(blockIndex 14), (blockIndex 69), mark14, mark69, template64, [
       (EN.Certificate.SharedKeys.v17395, maskMove159), (EN.Certificate.SharedKeys.v20563,
       maskMove519)]⟩,
     ⟨(blockIndex 14), (blockIndex 70), mark14, mark70, template64, [
       (EN.Certificate.SharedKeys.v17402, maskMove159), (EN.Certificate.SharedKeys.v20577,
       maskMove519)]⟩,
     ⟨(blockIndex 14), (blockIndex 72), mark14, mark72, template64, [
       (EN.Certificate.SharedKeys.v17396, maskMove160), (EN.Certificate.SharedKeys.v20555,
       maskMove519)]⟩,
     ⟨(blockIndex 14), (blockIndex 73), mark14, mark73, template64, [
       (EN.Certificate.SharedKeys.v17410, maskMove159), (EN.Certificate.SharedKeys.v20587,
       maskMove519)]⟩,
     ⟨(blockIndex 14), (blockIndex 74), mark14, mark74, template64, [
       (EN.Certificate.SharedKeys.v17412, maskMove159), (EN.Certificate.SharedKeys.v20588,
       maskMove519)]⟩,
     ⟨(blockIndex 14), (blockIndex 76), mark14, mark76, template64, [
       (EN.Certificate.SharedKeys.v17411, maskMove159), (EN.Certificate.SharedKeys.v20583,
       maskMove519)]⟩,
     ⟨(blockIndex 14), (blockIndex 77), mark14, mark77, template64, [
       (EN.Certificate.SharedKeys.v17413, maskMove159), (EN.Certificate.SharedKeys.v20589,
       maskMove519)]⟩,
     ⟨(blockIndex 14), (blockIndex 78), mark14, mark78, template65, [
       (EN.Certificate.SharedKeys.v04338, maskMove12)]⟩,
     ⟨(blockIndex 14), (blockIndex 79), mark14, mark79, template66, [
       (EN.Certificate.SharedKeys.v17066, maskMove187), (EN.Certificate.SharedKeys.v20221,
       maskMove550)]⟩,
     ⟨(blockIndex 14), (blockIndex 80), mark14, mark80, template65, [
       (EN.Certificate.SharedKeys.v04346, maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 81), mark14, mark81, template66, [
       (EN.Certificate.SharedKeys.v17060, maskMove187), (EN.Certificate.SharedKeys.v20209,
       maskMove550)]⟩,
     ⟨(blockIndex 14), (blockIndex 82), mark14, mark82, template65, [
       (EN.Certificate.SharedKeys.v04344, maskMove14)]⟩,
     ⟨(blockIndex 14), (blockIndex 83), mark14, mark83, template66, [
       (EN.Certificate.SharedKeys.v17067, maskMove188), (EN.Certificate.SharedKeys.v20222,
       maskMove551)]⟩,
     ⟨(blockIndex 14), (blockIndex 84), mark14, mark84, template65, [
       (EN.Certificate.SharedKeys.v04362, maskMove12)]⟩,
     ⟨(blockIndex 14), (blockIndex 85), mark14, mark85, template66, [
       (EN.Certificate.SharedKeys.v17076, maskMove187), (EN.Certificate.SharedKeys.v20229,
       maskMove550)]⟩,
     ⟨(blockIndex 14), (blockIndex 86), mark14, mark86, template65, [
       (EN.Certificate.SharedKeys.v04369, maskMove11)]⟩,
     ⟨(blockIndex 14), (blockIndex 87), mark14, mark87, template66, [
       (EN.Certificate.SharedKeys.v17074, maskMove187), (EN.Certificate.SharedKeys.v20226,
       maskMove550)]⟩,
     ⟨(blockIndex 14), (blockIndex 88), mark14, mark88, template65, [
       (EN.Certificate.SharedKeys.v04368, maskMove12)]⟩,
     ⟨(blockIndex 14), (blockIndex 89), mark14, mark89, template66, [
       (EN.Certificate.SharedKeys.v17077, maskMove187), (EN.Certificate.SharedKeys.v20230,
       maskMove550)]⟩,
     ⟨(blockIndex 14), (blockIndex 90), mark14, mark90, template66, [
       (EN.Certificate.SharedKeys.v17078, maskMove187), (EN.Certificate.SharedKeys.v20231,
       maskMove550)]⟩,
     ⟨(blockIndex 14), (blockIndex 91), mark14, mark91, template67, [
       (EN.Certificate.SharedKeys.v17183, maskMove189), (EN.Certificate.SharedKeys.v20299,
       maskMove552)]⟩] (by checked_rfl)

end Representatives0800

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0832


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 92), mark14, mark92, template67, [
      (EN.Certificate.SharedKeys.v17171, maskMove189), (EN.Certificate.SharedKeys.v20287,
      maskMove552)]⟩,
     ⟨(blockIndex 14), (blockIndex 93), mark14, mark93, template67, [
       (EN.Certificate.SharedKeys.v17184, maskMove190), (EN.Certificate.SharedKeys.v20300,
       maskMove553)]⟩,
     ⟨(blockIndex 14), (blockIndex 94), mark14, mark94, template67, [
       (EN.Certificate.SharedKeys.v17177, maskMove189), (EN.Certificate.SharedKeys.v20280,
       maskMove552)]⟩,
     ⟨(blockIndex 14), (blockIndex 95), mark14, mark95, template67, [
       (EN.Certificate.SharedKeys.v17193, maskMove189), (EN.Certificate.SharedKeys.v20307,
       maskMove552)]⟩,
     ⟨(blockIndex 14), (blockIndex 96), mark14, mark96, template67, [
       (EN.Certificate.SharedKeys.v17191, maskMove189), (EN.Certificate.SharedKeys.v20304,
       maskMove552)]⟩,
     ⟨(blockIndex 14), (blockIndex 97), mark14, mark97, template67, [
       (EN.Certificate.SharedKeys.v17194, maskMove189), (EN.Certificate.SharedKeys.v20308,
       maskMove552)]⟩,
     ⟨(blockIndex 14), (blockIndex 98), mark14, mark98, template67, [
       (EN.Certificate.SharedKeys.v17195, maskMove189), (EN.Certificate.SharedKeys.v20309,
       maskMove552)]⟩,
     ⟨(blockIndex 14), (blockIndex 99), mark14, mark99, template68, [
       (EN.Certificate.SharedKeys.v17333, maskMove194), (EN.Certificate.SharedKeys.v20482,
       maskMove557)]⟩,
     ⟨(blockIndex 14), (blockIndex 100), mark14, mark100, template68, [
       (EN.Certificate.SharedKeys.v17326, maskMove194), (EN.Certificate.SharedKeys.v20468,
       maskMove557)]⟩,
     ⟨(blockIndex 14), (blockIndex 101), mark14, mark101, template68, [
       (EN.Certificate.SharedKeys.v17334, maskMove195), (EN.Certificate.SharedKeys.v20483,
       maskMove558)]⟩,
     ⟨(blockIndex 14), (blockIndex 102), mark14, mark102, template68, [
       (EN.Certificate.SharedKeys.v17348, maskMove194), (EN.Certificate.SharedKeys.v20495,
       maskMove557)]⟩,
     ⟨(blockIndex 14), (blockIndex 103), mark14, mark103, template68, [
       (EN.Certificate.SharedKeys.v17343, maskMove194), (EN.Certificate.SharedKeys.v20492,
       maskMove557)]⟩,
     ⟨(blockIndex 14), (blockIndex 104), mark14, mark104, template68, [
       (EN.Certificate.SharedKeys.v17349, maskMove194), (EN.Certificate.SharedKeys.v20496,
       maskMove557)]⟩,
     ⟨(blockIndex 14), (blockIndex 105), mark14, mark105, template68, [
       (EN.Certificate.SharedKeys.v17346, maskMove194), (EN.Certificate.SharedKeys.v20488,
       maskMove557)]⟩,
     ⟨(blockIndex 14), (blockIndex 106), mark14, mark106, template68, [
       (EN.Certificate.SharedKeys.v17350, maskMove194), (EN.Certificate.SharedKeys.v20497,
       maskMove557)]⟩,
     ⟨(blockIndex 14), (blockIndex 107), mark14, mark107, template69, [
       (EN.Certificate.SharedKeys.v17403, maskMove196), (EN.Certificate.SharedKeys.v20578,
       maskMove559)]⟩,
     ⟨(blockIndex 14), (blockIndex 108), mark14, mark108, template69, [
       (EN.Certificate.SharedKeys.v17397, maskMove196), (EN.Certificate.SharedKeys.v20564,
       maskMove559)]⟩,
     ⟨(blockIndex 14), (blockIndex 109), mark14, mark109, template69, [
       (EN.Certificate.SharedKeys.v17404, maskMove198), (EN.Certificate.SharedKeys.v20579,
       maskMove560)]⟩,
     ⟨(blockIndex 14), (blockIndex 110), mark14, mark110, template69, [
       (EN.Certificate.SharedKeys.v17397, maskMove197), (EN.Certificate.SharedKeys.v20556,
       maskMove559)]⟩,
     ⟨(blockIndex 14), (blockIndex 111), mark14, mark111, template69, [
       (EN.Certificate.SharedKeys.v17414, maskMove196), (EN.Certificate.SharedKeys.v20591,
       maskMove559)]⟩,
     ⟨(blockIndex 14), (blockIndex 112), mark14, mark112, template69, [
       (EN.Certificate.SharedKeys.v17412, maskMove196), (EN.Certificate.SharedKeys.v20588,
       maskMove559)]⟩,
     ⟨(blockIndex 14), (blockIndex 113), mark14, mark113, template69, [
       (EN.Certificate.SharedKeys.v17415, maskMove196), (EN.Certificate.SharedKeys.v20592,
       maskMove559)]⟩,
     ⟨(blockIndex 14), (blockIndex 114), mark14, mark114, template69, [
       (EN.Certificate.SharedKeys.v17412, maskMove197), (EN.Certificate.SharedKeys.v20584,
       maskMove559)]⟩,
     ⟨(blockIndex 14), (blockIndex 115), mark14, mark115, template69, [
       (EN.Certificate.SharedKeys.v17416, maskMove196), (EN.Certificate.SharedKeys.v20593,
       maskMove559)]⟩,
     ⟨(blockIndex 14), (blockIndex 116), mark14, mark116, template70, [
       (EN.Certificate.SharedKeys.v19202, maskMove224), (EN.Certificate.SharedKeys.v21170,
       maskMove579)]⟩,
     ⟨(blockIndex 14), (blockIndex 117), mark14, mark117, template70, [
       (EN.Certificate.SharedKeys.v19203, maskMove225), (EN.Certificate.SharedKeys.v21171,
       maskMove580)]⟩,
     ⟨(blockIndex 14), (blockIndex 118), mark14, mark118, template70, [
       (EN.Certificate.SharedKeys.v19209, maskMove224), (EN.Certificate.SharedKeys.v21177,
       maskMove581)]⟩,
     ⟨(blockIndex 14), (blockIndex 119), mark14, mark119, template70, [
       (EN.Certificate.SharedKeys.v19216, maskMove224), (EN.Certificate.SharedKeys.v21179,
       maskMove579)]⟩,
     ⟨(blockIndex 14), (blockIndex 120), mark14, mark120, template70, [
       (EN.Certificate.SharedKeys.v19217, maskMove224), (EN.Certificate.SharedKeys.v21180,
       maskMove579)]⟩,
     ⟨(blockIndex 14), (blockIndex 121), mark14, mark121, template70, [
       (EN.Certificate.SharedKeys.v19218, maskMove224), (EN.Certificate.SharedKeys.v21181,
       maskMove579)]⟩,
     ⟨(blockIndex 14), (blockIndex 122), mark14, mark122, template70, [
       (EN.Certificate.SharedKeys.v19219, maskMove224), (EN.Certificate.SharedKeys.v21182,
       maskMove579)]⟩,
     ⟨(blockIndex 14), (blockIndex 123), mark14, mark123, template70, [
       (EN.Certificate.SharedKeys.v19220, maskMove224), (EN.Certificate.SharedKeys.v21183,
       maskMove579)]⟩] (by checked_rfl)

end Representatives0832

namespace Representatives0864


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 124), mark14, mark124, template71, [
      (EN.Certificate.SharedKeys.v19270, maskMove226), (EN.Certificate.SharedKeys.v21202,
      maskMove582)]⟩,
     ⟨(blockIndex 14), (blockIndex 125), mark14, mark125, template71, [
       (EN.Certificate.SharedKeys.v19271, maskMove227), (EN.Certificate.SharedKeys.v21203,
       maskMove583)]⟩,
     ⟨(blockIndex 14), (blockIndex 126), mark14, mark126, template71, [
       (EN.Certificate.SharedKeys.v19277, maskMove226), (EN.Certificate.SharedKeys.v21209,
       maskMove582)]⟩,
     ⟨(blockIndex 14), (blockIndex 127), mark14, mark127, template71, [
       (EN.Certificate.SharedKeys.v19263, maskMove226), (EN.Certificate.SharedKeys.v21193,
       maskMove582)]⟩,
     ⟨(blockIndex 14), (blockIndex 128), mark14, mark128, template71, [
       (EN.Certificate.SharedKeys.v19284, maskMove226), (EN.Certificate.SharedKeys.v21225,
       maskMove582)]⟩,
     ⟨(blockIndex 14), (blockIndex 129), mark14, mark129, template71, [
       (EN.Certificate.SharedKeys.v19285, maskMove226), (EN.Certificate.SharedKeys.v21226,
       maskMove582)]⟩,
     ⟨(blockIndex 14), (blockIndex 130), mark14, mark130, template71, [
       (EN.Certificate.SharedKeys.v19286, maskMove226), (EN.Certificate.SharedKeys.v21227,
       maskMove582)]⟩,
     ⟨(blockIndex 14), (blockIndex 131), mark14, mark131, template71, [
       (EN.Certificate.SharedKeys.v19287, maskMove226), (EN.Certificate.SharedKeys.v21219,
       maskMove582)]⟩,
     ⟨(blockIndex 14), (blockIndex 132), mark14, mark132, template71, [
       (EN.Certificate.SharedKeys.v19288, maskMove226), (EN.Certificate.SharedKeys.v21220,
       maskMove583)]⟩,
     ⟨(blockIndex 14), (blockIndex 133), mark14, mark133, template72, [
       (EN.Certificate.SharedKeys.v19731, maskMove233), (EN.Certificate.SharedKeys.v21279,
       maskMove590)]⟩,
     ⟨(blockIndex 14), (blockIndex 134), mark14, mark134, template72, [
       (EN.Certificate.SharedKeys.v19732, maskMove234), (EN.Certificate.SharedKeys.v21280,
       maskMove591)]⟩,
     ⟨(blockIndex 14), (blockIndex 135), mark14, mark135, template72, [
       (EN.Certificate.SharedKeys.v19739, maskMove233), (EN.Certificate.SharedKeys.v21287,
       maskMove592)]⟩,
     ⟨(blockIndex 14), (blockIndex 136), mark14, mark136, template72, [
       (EN.Certificate.SharedKeys.v19751, maskMove233), (EN.Certificate.SharedKeys.v21292,
       maskMove590)]⟩,
     ⟨(blockIndex 14), (blockIndex 137), mark14, mark137, template72, [
       (EN.Certificate.SharedKeys.v19752, maskMove233), (EN.Certificate.SharedKeys.v21293,
       maskMove590)]⟩,
     ⟨(blockIndex 14), (blockIndex 138), mark14, mark138, template72, [
       (EN.Certificate.SharedKeys.v19753, maskMove233), (EN.Certificate.SharedKeys.v21294,
       maskMove590)]⟩,
     ⟨(blockIndex 14), (blockIndex 139), mark14, mark139, template72, [
       (EN.Certificate.SharedKeys.v19748, maskMove233), (EN.Certificate.SharedKeys.v21290,
       maskMove590)]⟩,
     ⟨(blockIndex 14), (blockIndex 140), mark14, mark140, template72, [
       (EN.Certificate.SharedKeys.v19754, maskMove233), (EN.Certificate.SharedKeys.v21295,
       maskMove590)]⟩,
     ⟨(blockIndex 14), (blockIndex 141), mark14, mark141, template72, [
       (EN.Certificate.SharedKeys.v19755, maskMove233), (EN.Certificate.SharedKeys.v21296,
       maskMove590)]⟩,
     ⟨(blockIndex 14), (blockIndex 142), mark14, mark142, template73, [
       (EN.Certificate.SharedKeys.v19815, maskMove235), (EN.Certificate.SharedKeys.v21317,
       maskMove593)]⟩,
     ⟨(blockIndex 14), (blockIndex 143), mark14, mark143, template73, [
       (EN.Certificate.SharedKeys.v19816, maskMove236), (EN.Certificate.SharedKeys.v21318,
       maskMove594)]⟩,
     ⟨(blockIndex 14), (blockIndex 144), mark14, mark144, template73, [
       (EN.Certificate.SharedKeys.v19823, maskMove235), (EN.Certificate.SharedKeys.v21325,
       maskMove593)]⟩,
     ⟨(blockIndex 14), (blockIndex 145), mark14, mark145, template73, [
       (EN.Certificate.SharedKeys.v19807, maskMove235), (EN.Certificate.SharedKeys.v21307,
       maskMove593)]⟩,
     ⟨(blockIndex 14), (blockIndex 146), mark14, mark146, template73, [
       (EN.Certificate.SharedKeys.v19835, maskMove235), (EN.Certificate.SharedKeys.v21347,
       maskMove593)]⟩,
     ⟨(blockIndex 14), (blockIndex 147), mark14, mark147, template73, [
       (EN.Certificate.SharedKeys.v19836, maskMove235), (EN.Certificate.SharedKeys.v21348,
       maskMove593)]⟩,
     ⟨(blockIndex 14), (blockIndex 148), mark14, mark148, template73, [
       (EN.Certificate.SharedKeys.v19837, maskMove235), (EN.Certificate.SharedKeys.v21349,
       maskMove593)]⟩,
     ⟨(blockIndex 14), (blockIndex 149), mark14, mark149, template73, [
       (EN.Certificate.SharedKeys.v19832, maskMove235), (EN.Certificate.SharedKeys.v21336,
       maskMove593)]⟩,
     ⟨(blockIndex 14), (blockIndex 150), mark14, mark150, template73, [
       (EN.Certificate.SharedKeys.v19838, maskMove235), (EN.Certificate.SharedKeys.v21341,
       maskMove593)]⟩,
     ⟨(blockIndex 14), (blockIndex 151), mark14, mark151, template73, [
       (EN.Certificate.SharedKeys.v19839, maskMove235), (EN.Certificate.SharedKeys.v21342,
       maskMove594)]⟩,
     ⟨(blockIndex 14), (blockIndex 226), mark14, mark226, template74, [
       (EN.Certificate.SharedKeys.v19210, maskMove336), (EN.Certificate.SharedKeys.v21178,
       maskMove693)]⟩,
     ⟨(blockIndex 14), (blockIndex 227), mark14, mark227, template74, [
       (EN.Certificate.SharedKeys.v19204, maskMove336), (EN.Certificate.SharedKeys.v21172,
       maskMove692)]⟩,
     ⟨(blockIndex 14), (blockIndex 229), mark14, mark229, template74, [
       (EN.Certificate.SharedKeys.v19221, maskMove336), (EN.Certificate.SharedKeys.v21185,
       maskMove692)]⟩,
     ⟨(blockIndex 14), (blockIndex 230), mark14, mark230, template74, [
       (EN.Certificate.SharedKeys.v19218, maskMove336), (EN.Certificate.SharedKeys.v21181,
       maskMove692)]⟩] (by checked_rfl)

end Representatives0864

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0896


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 232), mark14, mark232, template74, [
      (EN.Certificate.SharedKeys.v19222, maskMove336), (EN.Certificate.SharedKeys.v21184,
      maskMove693)]⟩,
     ⟨(blockIndex 14), (blockIndex 234), mark14, mark234, template75, [
       (EN.Certificate.SharedKeys.v19278, maskMove337), (EN.Certificate.SharedKeys.v21210,
       maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 235), mark14, mark235, template75, [
       (EN.Certificate.SharedKeys.v19272, maskMove337), (EN.Certificate.SharedKeys.v21204,
       maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 237), mark14, mark237, template75, [
       (EN.Certificate.SharedKeys.v19264, maskMove337), (EN.Certificate.SharedKeys.v21194,
       maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 238), mark14, mark238, template75, [
       (EN.Certificate.SharedKeys.v19289, maskMove337), (EN.Certificate.SharedKeys.v21228,
       maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 239), mark14, mark239, template75, [
       (EN.Certificate.SharedKeys.v19286, maskMove337), (EN.Certificate.SharedKeys.v21227,
       maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 241), mark14, mark241, template75, [
       (EN.Certificate.SharedKeys.v19290, maskMove337), (EN.Certificate.SharedKeys.v21221,
       maskMove694)]⟩,
     ⟨(blockIndex 14), (blockIndex 243), mark14, mark243, template76, [
       (EN.Certificate.SharedKeys.v19740, maskMove341), (EN.Certificate.SharedKeys.v21288,
       maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 244), mark14, mark244, template76, [
       (EN.Certificate.SharedKeys.v19733, maskMove341), (EN.Certificate.SharedKeys.v21281,
       maskMove698)]⟩,
     ⟨(blockIndex 14), (blockIndex 246), mark14, mark246, template76, [
       (EN.Certificate.SharedKeys.v19756, maskMove341), (EN.Certificate.SharedKeys.v21298,
       maskMove698)]⟩,
     ⟨(blockIndex 14), (blockIndex 247), mark14, mark247, template76, [
       (EN.Certificate.SharedKeys.v19753, maskMove341), (EN.Certificate.SharedKeys.v21294,
       maskMove698)]⟩,
     ⟨(blockIndex 14), (blockIndex 249), mark14, mark249, template76, [
       (EN.Certificate.SharedKeys.v19749, maskMove341), (EN.Certificate.SharedKeys.v21291,
       maskMove698)]⟩,
     ⟨(blockIndex 14), (blockIndex 250), mark14, mark250, template76, [
       (EN.Certificate.SharedKeys.v19757, maskMove341), (EN.Certificate.SharedKeys.v21297,
       maskMove699)]⟩,
     ⟨(blockIndex 14), (blockIndex 252), mark14, mark252, template77, [
       (EN.Certificate.SharedKeys.v19824, maskMove342), (EN.Certificate.SharedKeys.v21326,
       maskMove700)]⟩,
     ⟨(blockIndex 14), (blockIndex 253), mark14, mark253, template77, [
       (EN.Certificate.SharedKeys.v19817, maskMove342), (EN.Certificate.SharedKeys.v21319,
       maskMove700)]⟩,
     ⟨(blockIndex 14), (blockIndex 255), mark14, mark255, template77, [
       (EN.Certificate.SharedKeys.v19808, maskMove342), (EN.Certificate.SharedKeys.v21308,
       maskMove700)]⟩,
     ⟨(blockIndex 14), (blockIndex 256), mark14, mark256, template77, [
       (EN.Certificate.SharedKeys.v19840, maskMove342), (EN.Certificate.SharedKeys.v21350,
       maskMove700)]⟩,
     ⟨(blockIndex 14), (blockIndex 257), mark14, mark257, template77, [
       (EN.Certificate.SharedKeys.v19837, maskMove342), (EN.Certificate.SharedKeys.v21349,
       maskMove700)]⟩,
     ⟨(blockIndex 14), (blockIndex 259), mark14, mark259, template77, [
       (EN.Certificate.SharedKeys.v19833, maskMove342), (EN.Certificate.SharedKeys.v21337,
       maskMove700)]⟩,
     ⟨(blockIndex 14), (blockIndex 260), mark14, mark260, template77, [
       (EN.Certificate.SharedKeys.v19841, maskMove342), (EN.Certificate.SharedKeys.v21343,
       maskMove700)]⟩,
     ⟨(blockIndex 14), (blockIndex 262), mark14, mark262, template78, [
       (EN.Certificate.SharedKeys.v20885, maskMove373), (EN.Certificate.SharedKeys.v21392,
       maskMove732)]⟩,
     ⟨(blockIndex 14), (blockIndex 263), mark14, mark263, template78, [
       (EN.Certificate.SharedKeys.v20886, maskMove374), (EN.Certificate.SharedKeys.v21393,
       maskMove733)]⟩,
     ⟨(blockIndex 14), (blockIndex 265), mark14, mark265, template78, [
       (EN.Certificate.SharedKeys.v20889, maskMove373), (EN.Certificate.SharedKeys.v21397,
       maskMove732)]⟩,
     ⟨(blockIndex 14), (blockIndex 266), mark14, mark266, template78, [
       (EN.Certificate.SharedKeys.v20890, maskMove373), (EN.Certificate.SharedKeys.v21398,
       maskMove732)]⟩,
     ⟨(blockIndex 14), (blockIndex 268), mark14, mark268, template78, [
       (EN.Certificate.SharedKeys.v20891, maskMove373), (EN.Certificate.SharedKeys.v21392,
       maskMove734)]⟩,
     ⟨(blockIndex 14), (blockIndex 269), mark14, mark269, template78, [
       (EN.Certificate.SharedKeys.v20892, maskMove373), (EN.Certificate.SharedKeys.v21393,
       maskMove735)]⟩,
     ⟨(blockIndex 14), (blockIndex 271), mark14, mark271, template79, [
       (EN.Certificate.SharedKeys.v20903, maskMove376), (EN.Certificate.SharedKeys.v21409,
       maskMove736)]⟩,
     ⟨(blockIndex 14), (blockIndex 272), mark14, mark272, template79, [
       (EN.Certificate.SharedKeys.v20904, maskMove377), (EN.Certificate.SharedKeys.v21410,
       maskMove737)]⟩,
     ⟨(blockIndex 14), (blockIndex 274), mark14, mark274, template79, [
       (EN.Certificate.SharedKeys.v20897, maskMove376), (EN.Certificate.SharedKeys.v21402,
       maskMove736)]⟩,
     ⟨(blockIndex 14), (blockIndex 275), mark14, mark275, template79, [
       (EN.Certificate.SharedKeys.v20912, maskMove376), (EN.Certificate.SharedKeys.v21414,
       maskMove736)]⟩,
     ⟨(blockIndex 14), (blockIndex 276), mark14, mark276, template79, [
       (EN.Certificate.SharedKeys.v20913, maskMove376), (EN.Certificate.SharedKeys.v21415,
       maskMove736)]⟩,
     ⟨(blockIndex 14), (blockIndex 278), mark14, mark278, template79, [
       (EN.Certificate.SharedKeys.v20910, maskMove376), (EN.Certificate.SharedKeys.v21409,
       maskMove738)]⟩] (by checked_rfl)

end Representatives0896

namespace Representatives0928


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 279), mark14, mark279, template79, [
      (EN.Certificate.SharedKeys.v20911, maskMove377), (EN.Certificate.SharedKeys.v21410,
      maskMove739)]⟩,
     ⟨(blockIndex 14), (blockIndex 281), mark14, mark281, template80, [
       (EN.Certificate.SharedKeys.v21030, maskMove381), (EN.Certificate.SharedKeys.v21437,
       maskMove748)]⟩,
     ⟨(blockIndex 14), (blockIndex 282), mark14, mark282, template80, [
       (EN.Certificate.SharedKeys.v21031, maskMove382), (EN.Certificate.SharedKeys.v21438,
       maskMove749)]⟩,
     ⟨(blockIndex 14), (blockIndex 284), mark14, mark284, template80, [
       (EN.Certificate.SharedKeys.v21037, maskMove381), (EN.Certificate.SharedKeys.v21441,
       maskMove748)]⟩,
     ⟨(blockIndex 14), (blockIndex 285), mark14, mark285, template80, [
       (EN.Certificate.SharedKeys.v21038, maskMove381), (EN.Certificate.SharedKeys.v21442,
       maskMove748)]⟩,
     ⟨(blockIndex 14), (blockIndex 287), mark14, mark287, template80, [
       (EN.Certificate.SharedKeys.v21036, maskMove381), (EN.Certificate.SharedKeys.v21421,
       maskMove748)]⟩,
     ⟨(blockIndex 14), (blockIndex 288), mark14, mark288, template80, [
       (EN.Certificate.SharedKeys.v21039, maskMove381), (EN.Certificate.SharedKeys.v21428,
       maskMove748)]⟩,
     ⟨(blockIndex 14), (blockIndex 289), mark14, mark289, template80, [
       (EN.Certificate.SharedKeys.v21040, maskMove381), (EN.Certificate.SharedKeys.v21429,
       maskMove749)]⟩,
     ⟨(blockIndex 14), (blockIndex 291), mark14, mark291, template81, [
       (EN.Certificate.SharedKeys.v21053, maskMove384), (EN.Certificate.SharedKeys.v21471,
       maskMove750)]⟩,
     ⟨(blockIndex 14), (blockIndex 292), mark14, mark292, template81, [
       (EN.Certificate.SharedKeys.v21054, maskMove385), (EN.Certificate.SharedKeys.v21472,
       maskMove751)]⟩,
     ⟨(blockIndex 14), (blockIndex 294), mark14, mark294, template81, [
       (EN.Certificate.SharedKeys.v21046, maskMove384), (EN.Certificate.SharedKeys.v21449,
       maskMove750)]⟩,
     ⟨(blockIndex 14), (blockIndex 295), mark14, mark295, template81, [
       (EN.Certificate.SharedKeys.v21066, maskMove384), (EN.Certificate.SharedKeys.v21475,
       maskMove750)]⟩,
     ⟨(blockIndex 14), (blockIndex 296), mark14, mark296, template81, [
       (EN.Certificate.SharedKeys.v21067, maskMove384), (EN.Certificate.SharedKeys.v21476,
       maskMove750)]⟩,
     ⟨(blockIndex 14), (blockIndex 298), mark14, mark298, template81, [
       (EN.Certificate.SharedKeys.v21061, maskMove384), (EN.Certificate.SharedKeys.v21455,
       maskMove750)]⟩,
     ⟨(blockIndex 14), (blockIndex 299), mark14, mark299, template81, [
       (EN.Certificate.SharedKeys.v21064, maskMove384), (EN.Certificate.SharedKeys.v21462,
       maskMove750)]⟩,
     ⟨(blockIndex 14), (blockIndex 300), mark14, mark300, template81, [
       (EN.Certificate.SharedKeys.v21065, maskMove385), (EN.Certificate.SharedKeys.v21463,
       maskMove751)]⟩,
     ⟨(blockIndex 32), (blockIndex 32), mark32, mark32, template82, [
       (EN.Certificate.SharedKeys.v16130, maskMove145), (EN.Certificate.SharedKeys.v17630,
       maskMove509)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), mark32, mark33, template82, [
       (EN.Certificate.SharedKeys.v16131, maskMove145), (EN.Certificate.SharedKeys.v17631,
       maskMove509)]⟩,
     ⟨(blockIndex 32), (blockIndex 35), mark32, mark35, template82, [
       (EN.Certificate.SharedKeys.v16131, maskMove146), (EN.Certificate.SharedKeys.v17625,
       maskMove510)]⟩,
     ⟨(blockIndex 32), (blockIndex 36), mark32, mark36, template82, [
       (EN.Certificate.SharedKeys.v16132, maskMove145), (EN.Certificate.SharedKeys.v17632,
       maskMove509)]⟩,
     ⟨(blockIndex 32), (blockIndex 37), mark32, mark37, template82, [
       (EN.Certificate.SharedKeys.v16133, maskMove145), (EN.Certificate.SharedKeys.v17633,
       maskMove509)]⟩,
     ⟨(blockIndex 32), (blockIndex 39), mark32, mark39, template82, [
       (EN.Certificate.SharedKeys.v16133, maskMove146), (EN.Certificate.SharedKeys.v17628,
       maskMove511)]⟩,
     ⟨(blockIndex 32), (blockIndex 40), mark32, mark40, template83, [
       (EN.Certificate.SharedKeys.v04450, maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 41), mark32, mark41, template84, [
       (EN.Certificate.SharedKeys.v17516, maskMove151), (EN.Certificate.SharedKeys.v20656,
       maskMove514)]⟩,
     ⟨(blockIndex 32), (blockIndex 42), mark32, mark42, template83, [
       (EN.Certificate.SharedKeys.v04455, maskMove22)]⟩,
     ⟨(blockIndex 32), (blockIndex 43), mark32, mark43, template84, [
       (EN.Certificate.SharedKeys.v17517, maskMove151), (EN.Certificate.SharedKeys.v20658,
       maskMove514)]⟩,
     ⟨(blockIndex 32), (blockIndex 46), mark32, mark46, template83, [
       (EN.Certificate.SharedKeys.v04460, maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 47), mark32, mark47, template84, [
       (EN.Certificate.SharedKeys.v17518, maskMove151), (EN.Certificate.SharedKeys.v20659,
       maskMove514)]⟩,
     ⟨(blockIndex 32), (blockIndex 48), mark32, mark48, template83, [
       (EN.Certificate.SharedKeys.v04464, maskMove27)]⟩,
     ⟨(blockIndex 32), (blockIndex 49), mark32, mark49, template84, [
       (EN.Certificate.SharedKeys.v17519, maskMove151), (EN.Certificate.SharedKeys.v20661,
       maskMove514)]⟩,
     ⟨(blockIndex 32), (blockIndex 52), mark32, mark52, template84, [
       (EN.Certificate.SharedKeys.v17520, maskMove151), (EN.Certificate.SharedKeys.v20662,
       maskMove514)]⟩,
     ⟨(blockIndex 32), (blockIndex 53), mark32, mark53, template85, [
       (EN.Certificate.SharedKeys.v17568, maskMove155), (EN.Certificate.SharedKeys.v20696,
       maskMove516)]⟩] (by checked_rfl)

end Representatives0928

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives0960


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 54), mark32, mark54, template85, [
      (EN.Certificate.SharedKeys.v17570, maskMove155), (EN.Certificate.SharedKeys.v20698,
      maskMove516)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), mark32, mark56, template85, [
       (EN.Certificate.SharedKeys.v17569, maskMove155), (EN.Certificate.SharedKeys.v20691,
       maskMove516)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), mark32, mark57, template85, [
       (EN.Certificate.SharedKeys.v17571, maskMove155), (EN.Certificate.SharedKeys.v20699,
       maskMove516)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), mark32, mark58, template85, [
       (EN.Certificate.SharedKeys.v17572, maskMove155), (EN.Certificate.SharedKeys.v20701,
       maskMove516)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), mark32, mark60, template85, [
       (EN.Certificate.SharedKeys.v17573, maskMove155), (EN.Certificate.SharedKeys.v20702,
       maskMove516)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), mark32, mark61, template86, [
       (EN.Certificate.SharedKeys.v17585, maskMove161), (EN.Certificate.SharedKeys.v20710,
       maskMove520)]⟩,
     ⟨(blockIndex 32), (blockIndex 62), mark32, mark62, template86, [
       (EN.Certificate.SharedKeys.v17586, maskMove161), (EN.Certificate.SharedKeys.v20712,
       maskMove520)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), mark32, mark64, template86, [
       (EN.Certificate.SharedKeys.v17571, maskMove161), (EN.Certificate.SharedKeys.v20699,
       maskMove520)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), mark32, mark65, template86, [
       (EN.Certificate.SharedKeys.v17581, maskMove161), (EN.Certificate.SharedKeys.v20706,
       maskMove520)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), mark32, mark67, template86, [
       (EN.Certificate.SharedKeys.v17576, maskMove161), (EN.Certificate.SharedKeys.v20693,
       maskMove520)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), mark32, mark68, template86, [
       (EN.Certificate.SharedKeys.v17587, maskMove161), (EN.Certificate.SharedKeys.v20713,
       maskMove520)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), mark32, mark69, template87, [
       (EN.Certificate.SharedKeys.v17623, maskMove164), (EN.Certificate.SharedKeys.v20764,
       maskMove522)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), mark32, mark70, template87, [
       (EN.Certificate.SharedKeys.v17625, maskMove164), (EN.Certificate.SharedKeys.v20766,
       maskMove522)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), mark32, mark72, template87, [
       (EN.Certificate.SharedKeys.v17624, maskMove164), (EN.Certificate.SharedKeys.v20758,
       maskMove522)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), mark32, mark73, template87, [
       (EN.Certificate.SharedKeys.v17626, maskMove164), (EN.Certificate.SharedKeys.v20767,
       maskMove522)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), mark32, mark74, template87, [
       (EN.Certificate.SharedKeys.v17628, maskMove164), (EN.Certificate.SharedKeys.v20769,
       maskMove522)]⟩,
     ⟨(blockIndex 32), (blockIndex 76), mark32, mark76, template87, [
       (EN.Certificate.SharedKeys.v17627, maskMove164), (EN.Certificate.SharedKeys.v20761,
       maskMove524)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), mark32, mark77, template87, [
       (EN.Certificate.SharedKeys.v17629, maskMove164), (EN.Certificate.SharedKeys.v20770,
       maskMove522)]⟩,
     ⟨(blockIndex 32), (blockIndex 78), mark32, mark78, template88, [
       (EN.Certificate.SharedKeys.v04449, maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 79), mark32, mark79, template89, [
       (EN.Certificate.SharedKeys.v17521, maskMove191), (EN.Certificate.SharedKeys.v20664,
       maskMove554)]⟩,
     ⟨(blockIndex 32), (blockIndex 80), mark32, mark80, template88, [
       (EN.Certificate.SharedKeys.v04455, maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 81), mark32, mark81, template89, [
       (EN.Certificate.SharedKeys.v17517, maskMove191), (EN.Certificate.SharedKeys.v20658,
       maskMove554)]⟩,
     ⟨(blockIndex 32), (blockIndex 82), mark32, mark82, template88, [
       (EN.Certificate.SharedKeys.v04454, maskMove20)]⟩,
     ⟨(blockIndex 32), (blockIndex 83), mark32, mark83, template89, [
       (EN.Certificate.SharedKeys.v17522, maskMove191), (EN.Certificate.SharedKeys.v20665,
       maskMove554)]⟩,
     ⟨(blockIndex 32), (blockIndex 84), mark32, mark84, template88, [
       (EN.Certificate.SharedKeys.v04459, maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 85), mark32, mark85, template89, [
       (EN.Certificate.SharedKeys.v17523, maskMove191), (EN.Certificate.SharedKeys.v20666,
       maskMove554)]⟩,
     ⟨(blockIndex 32), (blockIndex 86), mark32, mark86, template88, [
       (EN.Certificate.SharedKeys.v04464, maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 87), mark32, mark87, template89, [
       (EN.Certificate.SharedKeys.v17519, maskMove192), (EN.Certificate.SharedKeys.v20661,
       maskMove555)]⟩,
     ⟨(blockIndex 32), (blockIndex 88), mark32, mark88, template88, [
       (EN.Certificate.SharedKeys.v04463, maskMove20)]⟩,
     ⟨(blockIndex 32), (blockIndex 89), mark32, mark89, template89, [
       (EN.Certificate.SharedKeys.v17524, maskMove191), (EN.Certificate.SharedKeys.v20667,
       maskMove554)]⟩,
     ⟨(blockIndex 32), (blockIndex 90), mark32, mark90, template89, [
       (EN.Certificate.SharedKeys.v17525, maskMove191), (EN.Certificate.SharedKeys.v20668,
       maskMove554)]⟩,
     ⟨(blockIndex 32), (blockIndex 91), mark32, mark91, template90, [
       (EN.Certificate.SharedKeys.v17579, maskMove193), (EN.Certificate.SharedKeys.v20704,
       maskMove556)]⟩] (by checked_rfl)

end Representatives0960

namespace Representatives0992


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 92), mark32, mark92, template90, [
      (EN.Certificate.SharedKeys.v17570, maskMove193), (EN.Certificate.SharedKeys.v20698,
      maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 93), mark32, mark93, template90, [
       (EN.Certificate.SharedKeys.v17580, maskMove193), (EN.Certificate.SharedKeys.v20705,
       maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 94), mark32, mark94, template90, [
       (EN.Certificate.SharedKeys.v17575, maskMove193), (EN.Certificate.SharedKeys.v20692,
       maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 95), mark32, mark95, template90, [
       (EN.Certificate.SharedKeys.v17582, maskMove193), (EN.Certificate.SharedKeys.v20707,
       maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 96), mark32, mark96, template90, [
       (EN.Certificate.SharedKeys.v17581, maskMove193), (EN.Certificate.SharedKeys.v20706,
       maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 97), mark32, mark97, template90, [
       (EN.Certificate.SharedKeys.v17583, maskMove193), (EN.Certificate.SharedKeys.v20708,
       maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 98), mark32, mark98, template90, [
       (EN.Certificate.SharedKeys.v17584, maskMove193), (EN.Certificate.SharedKeys.v20709,
       maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 99), mark32, mark99, template91, [
       (EN.Certificate.SharedKeys.v17588, maskMove199), (EN.Certificate.SharedKeys.v20715,
       maskMove561)]⟩,
     ⟨(blockIndex 32), (blockIndex 100), mark32, mark100, template91, [
       (EN.Certificate.SharedKeys.v17586, maskMove199), (EN.Certificate.SharedKeys.v20712,
       maskMove561)]⟩,
     ⟨(blockIndex 32), (blockIndex 101), mark32, mark101, template91, [
       (EN.Certificate.SharedKeys.v17589, maskMove199), (EN.Certificate.SharedKeys.v20716,
       maskMove561)]⟩,
     ⟨(blockIndex 32), (blockIndex 102), mark32, mark102, template91, [
       (EN.Certificate.SharedKeys.v17582, maskMove199), (EN.Certificate.SharedKeys.v20707,
       maskMove561)]⟩,
     ⟨(blockIndex 32), (blockIndex 103), mark32, mark103, template91, [
       (EN.Certificate.SharedKeys.v17572, maskMove199), (EN.Certificate.SharedKeys.v20701,
       maskMove561)]⟩,
     ⟨(blockIndex 32), (blockIndex 104), mark32, mark104, template91, [
       (EN.Certificate.SharedKeys.v17583, maskMove200), (EN.Certificate.SharedKeys.v20708,
       maskMove562)]⟩,
     ⟨(blockIndex 32), (blockIndex 105), mark32, mark105, template91, [
       (EN.Certificate.SharedKeys.v17577, maskMove199), (EN.Certificate.SharedKeys.v20694,
       maskMove561)]⟩,
     ⟨(blockIndex 32), (blockIndex 106), mark32, mark106, template91, [
       (EN.Certificate.SharedKeys.v17590, maskMove199), (EN.Certificate.SharedKeys.v20717,
       maskMove561)]⟩,
     ⟨(blockIndex 32), (blockIndex 107), mark32, mark107, template92, [
       (EN.Certificate.SharedKeys.v17630, maskMove201), (EN.Certificate.SharedKeys.v20772,
       maskMove563)]⟩,
     ⟨(blockIndex 32), (blockIndex 108), mark32, mark108, template92, [
       (EN.Certificate.SharedKeys.v17625, maskMove201), (EN.Certificate.SharedKeys.v20766,
       maskMove563)]⟩,
     ⟨(blockIndex 32), (blockIndex 109), mark32, mark109, template92, [
       (EN.Certificate.SharedKeys.v17631, maskMove201), (EN.Certificate.SharedKeys.v20773,
       maskMove563)]⟩,
     ⟨(blockIndex 32), (blockIndex 110), mark32, mark110, template92, [
       (EN.Certificate.SharedKeys.v17625, maskMove202), (EN.Certificate.SharedKeys.v20759,
       maskMove563)]⟩,
     ⟨(blockIndex 32), (blockIndex 111), mark32, mark111, template92, [
       (EN.Certificate.SharedKeys.v17632, maskMove201), (EN.Certificate.SharedKeys.v20774,
       maskMove563)]⟩,
     ⟨(blockIndex 32), (blockIndex 112), mark32, mark112, template92, [
       (EN.Certificate.SharedKeys.v17628, maskMove203), (EN.Certificate.SharedKeys.v20769,
       maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 113), mark32, mark113, template92, [
       (EN.Certificate.SharedKeys.v17633, maskMove201), (EN.Certificate.SharedKeys.v20775,
       maskMove563)]⟩,
     ⟨(blockIndex 32), (blockIndex 114), mark32, mark114, template92, [
       (EN.Certificate.SharedKeys.v17628, maskMove204), (EN.Certificate.SharedKeys.v20762,
       maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 115), mark32, mark115, template92, [
       (EN.Certificate.SharedKeys.v17634, maskMove201), (EN.Certificate.SharedKeys.v20776,
       maskMove563)]⟩,
     ⟨(blockIndex 32), (blockIndex 116), mark32, mark116, template93, [
       (EN.Certificate.SharedKeys.v20656, maskMove228), (EN.Certificate.SharedKeys.v21386,
       maskMove584)]⟩,
     ⟨(blockIndex 32), (blockIndex 117), mark32, mark117, template93, [
       (EN.Certificate.SharedKeys.v20657, maskMove228), (EN.Certificate.SharedKeys.v21387,
       maskMove584)]⟩,
     ⟨(blockIndex 32), (blockIndex 118), mark32, mark118, template93, [
       (EN.Certificate.SharedKeys.v20658, maskMove228), (EN.Certificate.SharedKeys.v21388,
       maskMove584)]⟩,
     ⟨(blockIndex 32), (blockIndex 119), mark32, mark119, template93, [
       (EN.Certificate.SharedKeys.v20659, maskMove228), (EN.Certificate.SharedKeys.v21389,
       maskMove584)]⟩,
     ⟨(blockIndex 32), (blockIndex 120), mark32, mark120, template93, [
       (EN.Certificate.SharedKeys.v20660, maskMove228), (EN.Certificate.SharedKeys.v21390,
       maskMove584)]⟩,
     ⟨(blockIndex 32), (blockIndex 121), mark32, mark121, template93, [
       (EN.Certificate.SharedKeys.v20661, maskMove228), (EN.Certificate.SharedKeys.v21391,
       maskMove584)]⟩,
     ⟨(blockIndex 32), (blockIndex 122), mark32, mark122, template93, [
       (EN.Certificate.SharedKeys.v20662, maskMove228), (EN.Certificate.SharedKeys.v21392,
       maskMove584)]⟩,
     ⟨(blockIndex 32), (blockIndex 123), mark32, mark123, template93, [
       (EN.Certificate.SharedKeys.v20663, maskMove228), (EN.Certificate.SharedKeys.v21393,
       maskMove584)]⟩] (by checked_rfl)

end Representatives0992

end EN.Certificate.ReplayFlagActions.Block333
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1024


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 124), mark32, mark124, template94, [
      (EN.Certificate.SharedKeys.v20696, maskMove231), (EN.Certificate.SharedKeys.v21422,
      maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 125), mark32, mark125, template94, [
       (EN.Certificate.SharedKeys.v20697, maskMove231), (EN.Certificate.SharedKeys.v21423,
       maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 126), mark32, mark126, template94, [
       (EN.Certificate.SharedKeys.v20698, maskMove231), (EN.Certificate.SharedKeys.v21424,
       maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 127), mark32, mark127, template94, [
       (EN.Certificate.SharedKeys.v20691, maskMove231), (EN.Certificate.SharedKeys.v21417,
       maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 128), mark32, mark128, template94, [
       (EN.Certificate.SharedKeys.v20699, maskMove231), (EN.Certificate.SharedKeys.v21425,
       maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 129), mark32, mark129, template94, [
       (EN.Certificate.SharedKeys.v20700, maskMove231), (EN.Certificate.SharedKeys.v21426,
       maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 130), mark32, mark130, template94, [
       (EN.Certificate.SharedKeys.v20701, maskMove231), (EN.Certificate.SharedKeys.v21427,
       maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 131), mark32, mark131, template94, [
       (EN.Certificate.SharedKeys.v20702, maskMove231), (EN.Certificate.SharedKeys.v21428,
       maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 132), mark32, mark132, template94, [
       (EN.Certificate.SharedKeys.v20703, maskMove231), (EN.Certificate.SharedKeys.v21429,
       maskMove587)]⟩,
     ⟨(blockIndex 32), (blockIndex 133), mark32, mark133, template95, [
       (EN.Certificate.SharedKeys.v20710, maskMove237), (EN.Certificate.SharedKeys.v21434,
       maskMove595)]⟩,
     ⟨(blockIndex 32), (blockIndex 134), mark32, mark134, template95, [
       (EN.Certificate.SharedKeys.v20711, maskMove237), (EN.Certificate.SharedKeys.v21435,
       maskMove595)]⟩,
     ⟨(blockIndex 32), (blockIndex 135), mark32, mark135, template95, [
       (EN.Certificate.SharedKeys.v20712, maskMove237), (EN.Certificate.SharedKeys.v21436,
       maskMove595)]⟩,
     ⟨(blockIndex 32), (blockIndex 136), mark32, mark136, template95, [
       (EN.Certificate.SharedKeys.v20699, maskMove237), (EN.Certificate.SharedKeys.v21425,
       maskMove595)]⟩,
     ⟨(blockIndex 32), (blockIndex 137), mark32, mark137, template95, [
       (EN.Certificate.SharedKeys.v20700, maskMove239), (EN.Certificate.SharedKeys.v21426,
       maskMove597)]⟩,
     ⟨(blockIndex 32), (blockIndex 138), mark32, mark138, template95, [
       (EN.Certificate.SharedKeys.v20706, maskMove237), (EN.Certificate.SharedKeys.v21431,
       maskMove595)]⟩,
     ⟨(blockIndex 32), (blockIndex 139), mark32, mark139, template95, [
       (EN.Certificate.SharedKeys.v20693, maskMove237), (EN.Certificate.SharedKeys.v21419,
       maskMove595)]⟩,
     ⟨(blockIndex 32), (blockIndex 140), mark32, mark140, template95, [
       (EN.Certificate.SharedKeys.v20713, maskMove237), (EN.Certificate.SharedKeys.v21437,
       maskMove595)]⟩,
     ⟨(blockIndex 32), (blockIndex 141), mark32, mark141, template95, [
       (EN.Certificate.SharedKeys.v20714, maskMove237), (EN.Certificate.SharedKeys.v21438,
       maskMove595)]⟩,
     ⟨(blockIndex 32), (blockIndex 142), mark32, mark142, template96, [
       (EN.Certificate.SharedKeys.v20764, maskMove240), (EN.Certificate.SharedKeys.v21484,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 143), mark32, mark143, template96, [
       (EN.Certificate.SharedKeys.v20765, maskMove240), (EN.Certificate.SharedKeys.v21485,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 144), mark32, mark144, template96, [
       (EN.Certificate.SharedKeys.v20766, maskMove240), (EN.Certificate.SharedKeys.v21486,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 145), mark32, mark145, template96, [
       (EN.Certificate.SharedKeys.v20758, maskMove240), (EN.Certificate.SharedKeys.v21478,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 146), mark32, mark146, template96, [
       (EN.Certificate.SharedKeys.v20767, maskMove240), (EN.Certificate.SharedKeys.v21487,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 147), mark32, mark147, template96, [
       (EN.Certificate.SharedKeys.v20768, maskMove240), (EN.Certificate.SharedKeys.v21488,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 148), mark32, mark148, template96, [
       (EN.Certificate.SharedKeys.v20769, maskMove240), (EN.Certificate.SharedKeys.v21489,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 149), mark32, mark149, template96, [
       (EN.Certificate.SharedKeys.v20761, maskMove242), (EN.Certificate.SharedKeys.v21481,
       maskMove602)]⟩,
     ⟨(blockIndex 32), (blockIndex 150), mark32, mark150, template96, [
       (EN.Certificate.SharedKeys.v20770, maskMove240), (EN.Certificate.SharedKeys.v21490,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 151), mark32, mark151, template96, [
       (EN.Certificate.SharedKeys.v20771, maskMove240), (EN.Certificate.SharedKeys.v21491,
       maskMove599)]⟩,
     ⟨(blockIndex 32), (blockIndex 226), mark32, mark226, template97, [
       (EN.Certificate.SharedKeys.v20664, maskMove338), (EN.Certificate.SharedKeys.v21394,
       maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 227), mark32, mark227, template97, [
       (EN.Certificate.SharedKeys.v20658, maskMove338), (EN.Certificate.SharedKeys.v21388,
       maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 229), mark32, mark229, template97, [
       (EN.Certificate.SharedKeys.v20666, maskMove338), (EN.Certificate.SharedKeys.v21395,
       maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 230), mark32, mark230, template97, [
       (EN.Certificate.SharedKeys.v20661, maskMove339), (EN.Certificate.SharedKeys.v21391,
       maskMove696)]⟩] (by checked_rfl)

end Representatives1024

namespace Representatives1056


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 232), mark32, mark232, template97, [
      (EN.Certificate.SharedKeys.v20668, maskMove338), (EN.Certificate.SharedKeys.v21396,
      maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 234), mark32, mark234, template98, [
       (EN.Certificate.SharedKeys.v20704, maskMove340), (EN.Certificate.SharedKeys.v21430,
       maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 235), mark32, mark235, template98, [
       (EN.Certificate.SharedKeys.v20698, maskMove340), (EN.Certificate.SharedKeys.v21424,
       maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 237), mark32, mark237, template98, [
       (EN.Certificate.SharedKeys.v20692, maskMove340), (EN.Certificate.SharedKeys.v21418,
       maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 238), mark32, mark238, template98, [
       (EN.Certificate.SharedKeys.v20707, maskMove340), (EN.Certificate.SharedKeys.v21432,
       maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 239), mark32, mark239, template98, [
       (EN.Certificate.SharedKeys.v20706, maskMove340), (EN.Certificate.SharedKeys.v21431,
       maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 241), mark32, mark241, template98, [
       (EN.Certificate.SharedKeys.v20709, maskMove340), (EN.Certificate.SharedKeys.v21433,
       maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 243), mark32, mark243, template99, [
       (EN.Certificate.SharedKeys.v20715, maskMove343), (EN.Certificate.SharedKeys.v21439,
       maskMove701)]⟩,
     ⟨(blockIndex 32), (blockIndex 244), mark32, mark244, template99, [
       (EN.Certificate.SharedKeys.v20712, maskMove343), (EN.Certificate.SharedKeys.v21436,
       maskMove701)]⟩,
     ⟨(blockIndex 32), (blockIndex 246), mark32, mark246, template99, [
       (EN.Certificate.SharedKeys.v20707, maskMove343), (EN.Certificate.SharedKeys.v21432,
       maskMove701)]⟩,
     ⟨(blockIndex 32), (blockIndex 247), mark32, mark247, template99, [
       (EN.Certificate.SharedKeys.v20701, maskMove343), (EN.Certificate.SharedKeys.v21427,
       maskMove701)]⟩,
     ⟨(blockIndex 32), (blockIndex 249), mark32, mark249, template99, [
       (EN.Certificate.SharedKeys.v20694, maskMove343), (EN.Certificate.SharedKeys.v21420,
       maskMove701)]⟩,
     ⟨(blockIndex 32), (blockIndex 250), mark32, mark250, template99, [
       (EN.Certificate.SharedKeys.v20717, maskMove343), (EN.Certificate.SharedKeys.v21440,
       maskMove701)]⟩,
     ⟨(blockIndex 32), (blockIndex 252), mark32, mark252, template100, [
       (EN.Certificate.SharedKeys.v20772, maskMove344), (EN.Certificate.SharedKeys.v21492,
       maskMove702)]⟩,
     ⟨(blockIndex 32), (blockIndex 253), mark32, mark253, template100, [
       (EN.Certificate.SharedKeys.v20766, maskMove344), (EN.Certificate.SharedKeys.v21486,
       maskMove702)]⟩,
     ⟨(blockIndex 32), (blockIndex 255), mark32, mark255, template100, [
       (EN.Certificate.SharedKeys.v20759, maskMove344), (EN.Certificate.SharedKeys.v21479,
       maskMove702)]⟩,
     ⟨(blockIndex 32), (blockIndex 256), mark32, mark256, template100, [
       (EN.Certificate.SharedKeys.v20774, maskMove344), (EN.Certificate.SharedKeys.v21493,
       maskMove702)]⟩,
     ⟨(blockIndex 32), (blockIndex 257), mark32, mark257, template100, [
       (EN.Certificate.SharedKeys.v20769, maskMove345), (EN.Certificate.SharedKeys.v21489,
       maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 259), mark32, mark259, template100, [
       (EN.Certificate.SharedKeys.v20762, maskMove345), (EN.Certificate.SharedKeys.v21482,
       maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 260), mark32, mark260, template100, [
       (EN.Certificate.SharedKeys.v20776, maskMove344), (EN.Certificate.SharedKeys.v21494,
       maskMove702)]⟩,
     ⟨(blockIndex 32), (blockIndex 262), mark32, mark262, template101, [
       (EN.Certificate.SharedKeys.v21386, maskMove378), (EN.Certificate.SharedKeys.v21522,
       maskMove740)]⟩,
     ⟨(blockIndex 32), (blockIndex 263), mark32, mark263, template101, [
       (EN.Certificate.SharedKeys.v21387, maskMove378), (EN.Certificate.SharedKeys.v21523,
       maskMove740)]⟩,
     ⟨(blockIndex 32), (blockIndex 265), mark32, mark265, template101, [
       (EN.Certificate.SharedKeys.v21389, maskMove378), (EN.Certificate.SharedKeys.v21524,
       maskMove740)]⟩,
     ⟨(blockIndex 32), (blockIndex 266), mark32, mark266, template101, [
       (EN.Certificate.SharedKeys.v21390, maskMove378), (EN.Certificate.SharedKeys.v21525,
       maskMove740)]⟩,
     ⟨(blockIndex 32), (blockIndex 268), mark32, mark268, template101, [
       (EN.Certificate.SharedKeys.v21392, maskMove378), (EN.Certificate.SharedKeys.v21524,
       maskMove743)]⟩,
     ⟨(blockIndex 32), (blockIndex 269), mark32, mark269, template101, [
       (EN.Certificate.SharedKeys.v21393, maskMove378), (EN.Certificate.SharedKeys.v21525,
       maskMove743)]⟩,
     ⟨(blockIndex 32), (blockIndex 271), mark32, mark271, template102, [
       (EN.Certificate.SharedKeys.v21422, maskMove380), (EN.Certificate.SharedKeys.v21529,
       maskMove745)]⟩,
     ⟨(blockIndex 32), (blockIndex 272), mark32, mark272, template102, [
       (EN.Certificate.SharedKeys.v21423, maskMove380), (EN.Certificate.SharedKeys.v21530,
       maskMove745)]⟩,
     ⟨(blockIndex 32), (blockIndex 274), mark32, mark274, template102, [
       (EN.Certificate.SharedKeys.v21417, maskMove380), (EN.Certificate.SharedKeys.v21527,
       maskMove745)]⟩,
     ⟨(blockIndex 32), (blockIndex 275), mark32, mark275, template102, [
       (EN.Certificate.SharedKeys.v21425, maskMove380), (EN.Certificate.SharedKeys.v21533,
       maskMove745)]⟩,
     ⟨(blockIndex 32), (blockIndex 276), mark32, mark276, template102, [
       (EN.Certificate.SharedKeys.v21426, maskMove380), (EN.Certificate.SharedKeys.v21534,
       maskMove745)]⟩,
     ⟨(blockIndex 32), (blockIndex 278), mark32, mark278, template102, [
       (EN.Certificate.SharedKeys.v21428, maskMove380), (EN.Certificate.SharedKeys.v21531,
       maskMove745)]⟩] (by checked_rfl)

end Representatives1056

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1088


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 279), mark32, mark279, template102, [
      (EN.Certificate.SharedKeys.v21429, maskMove380), (EN.Certificate.SharedKeys.v21532,
      maskMove745)]⟩,
     ⟨(blockIndex 32), (blockIndex 281), mark32, mark281, template103, [
       (EN.Certificate.SharedKeys.v21434, maskMove386), (EN.Certificate.SharedKeys.v21535,
       maskMove752)]⟩,
     ⟨(blockIndex 32), (blockIndex 282), mark32, mark282, template103, [
       (EN.Certificate.SharedKeys.v21435, maskMove386), (EN.Certificate.SharedKeys.v21536,
       maskMove752)]⟩,
     ⟨(blockIndex 32), (blockIndex 284), mark32, mark284, template103, [
       (EN.Certificate.SharedKeys.v21425, maskMove386), (EN.Certificate.SharedKeys.v21533,
       maskMove752)]⟩,
     ⟨(blockIndex 32), (blockIndex 285), mark32, mark285, template103, [
       (EN.Certificate.SharedKeys.v21426, maskMove387), (EN.Certificate.SharedKeys.v21534,
       maskMove754)]⟩,
     ⟨(blockIndex 32), (blockIndex 287), mark32, mark287, template103, [
       (EN.Certificate.SharedKeys.v21419, maskMove386), (EN.Certificate.SharedKeys.v21528,
       maskMove752)]⟩,
     ⟨(blockIndex 32), (blockIndex 288), mark32, mark288, template103, [
       (EN.Certificate.SharedKeys.v21437, maskMove386), (EN.Certificate.SharedKeys.v21533,
       maskMove756)]⟩,
     ⟨(blockIndex 32), (blockIndex 289), mark32, mark289, template103, [
       (EN.Certificate.SharedKeys.v21438, maskMove386), (EN.Certificate.SharedKeys.v21534,
       maskMove758)]⟩,
     ⟨(blockIndex 32), (blockIndex 291), mark32, mark291, template104, [
       (EN.Certificate.SharedKeys.v21484, maskMove388), (EN.Certificate.SharedKeys.v21546,
       maskMove759)]⟩,
     ⟨(blockIndex 32), (blockIndex 292), mark32, mark292, template104, [
       (EN.Certificate.SharedKeys.v21485, maskMove388), (EN.Certificate.SharedKeys.v21547,
       maskMove759)]⟩,
     ⟨(blockIndex 32), (blockIndex 294), mark32, mark294, template104, [
       (EN.Certificate.SharedKeys.v21478, maskMove388), (EN.Certificate.SharedKeys.v21540,
       maskMove759)]⟩,
     ⟨(blockIndex 32), (blockIndex 295), mark32, mark295, template104, [
       (EN.Certificate.SharedKeys.v21487, maskMove388), (EN.Certificate.SharedKeys.v21548,
       maskMove759)]⟩,
     ⟨(blockIndex 32), (blockIndex 296), mark32, mark296, template104, [
       (EN.Certificate.SharedKeys.v21488, maskMove388), (EN.Certificate.SharedKeys.v21549,
       maskMove759)]⟩,
     ⟨(blockIndex 32), (blockIndex 298), mark32, mark298, template104, [
       (EN.Certificate.SharedKeys.v21481, maskMove389), (EN.Certificate.SharedKeys.v21541,
       maskMove763)]⟩,
     ⟨(blockIndex 32), (blockIndex 299), mark32, mark299, template104, [
       (EN.Certificate.SharedKeys.v21490, maskMove388), (EN.Certificate.SharedKeys.v21544,
       maskMove759)]⟩,
     ⟨(blockIndex 32), (blockIndex 300), mark32, mark300, template104, [
       (EN.Certificate.SharedKeys.v21491, maskMove388), (EN.Certificate.SharedKeys.v21545,
       maskMove761)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), mark35, mark35, template82, [
       (EN.Certificate.SharedKeys.v16131, maskMove148), (EN.Certificate.SharedKeys.v17624,
       maskMove509)]⟩,
     ⟨(blockIndex 35), (blockIndex 39), mark35, mark39, template82, [
       (EN.Certificate.SharedKeys.v16133, maskMove147), (EN.Certificate.SharedKeys.v17627,
       maskMove509)]⟩,
     ⟨(blockIndex 35), (blockIndex 40), mark35, mark40, template83, [
       (EN.Certificate.SharedKeys.v04455, maskMove23)]⟩,
     ⟨(blockIndex 35), (blockIndex 41), mark35, mark41, template84, [
       (EN.Certificate.SharedKeys.v17517, maskMove153), (EN.Certificate.SharedKeys.v20657,
       maskMove514)]⟩,
     ⟨(blockIndex 35), (blockIndex 42), mark35, mark42, template83, [
       (EN.Certificate.SharedKeys.v04454, maskMove24)]⟩,
     ⟨(blockIndex 35), (blockIndex 43), mark35, mark43, template84, [
       (EN.Certificate.SharedKeys.v17522, maskMove152), (EN.Certificate.SharedKeys.v20658,
       maskMove515)]⟩,
     ⟨(blockIndex 35), (blockIndex 46), mark35, mark46, template83, [
       (EN.Certificate.SharedKeys.v04464, maskMove23)]⟩,
     ⟨(blockIndex 35), (blockIndex 47), mark35, mark47, template84, [
       (EN.Certificate.SharedKeys.v17519, maskMove154), (EN.Certificate.SharedKeys.v20660,
       maskMove515)]⟩,
     ⟨(blockIndex 35), (blockIndex 48), mark35, mark48, template83, [
       (EN.Certificate.SharedKeys.v04463, maskMove24)]⟩,
     ⟨(blockIndex 35), (blockIndex 49), mark35, mark49, template84, [
       (EN.Certificate.SharedKeys.v17524, maskMove153), (EN.Certificate.SharedKeys.v20661,
       maskMove515)]⟩,
     ⟨(blockIndex 35), (blockIndex 52), mark35, mark52, template84, [
       (EN.Certificate.SharedKeys.v17525, maskMove153), (EN.Certificate.SharedKeys.v20663,
       maskMove515)]⟩,
     ⟨(blockIndex 35), (blockIndex 53), mark35, mark53, template85, [
       (EN.Certificate.SharedKeys.v17570, maskMove157), (EN.Certificate.SharedKeys.v20697,
       maskMove516)]⟩,
     ⟨(blockIndex 35), (blockIndex 54), mark35, mark54, template85, [
       (EN.Certificate.SharedKeys.v17580, maskMove156), (EN.Certificate.SharedKeys.v20698,
       maskMove517)]⟩,
     ⟨(blockIndex 35), (blockIndex 56), mark35, mark56, template85, [
       (EN.Certificate.SharedKeys.v17575, maskMove157), (EN.Certificate.SharedKeys.v20691,
       maskMove517)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), mark35, mark57, template85, [
       (EN.Certificate.SharedKeys.v17581, maskMove157), (EN.Certificate.SharedKeys.v20700,
       maskMove517)]⟩,
     ⟨(blockIndex 35), (blockIndex 58), mark35, mark58, template85, [
       (EN.Certificate.SharedKeys.v17583, maskMove157), (EN.Certificate.SharedKeys.v20701,
       maskMove517)]⟩] (by checked_rfl)

end Representatives1088

namespace Representatives1120


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 60), mark35, mark60, template85, [
      (EN.Certificate.SharedKeys.v17584, maskMove157), (EN.Certificate.SharedKeys.v20703,
      maskMove517)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), mark35, mark61, template86, [
       (EN.Certificate.SharedKeys.v17586, maskMove163), (EN.Certificate.SharedKeys.v20711,
       maskMove520)]⟩,
     ⟨(blockIndex 35), (blockIndex 62), mark35, mark62, template86, [
       (EN.Certificate.SharedKeys.v17589, maskMove162), (EN.Certificate.SharedKeys.v20712,
       maskMove521)]⟩,
     ⟨(blockIndex 35), (blockIndex 64), mark35, mark64, template86, [
       (EN.Certificate.SharedKeys.v17572, maskMove163), (EN.Certificate.SharedKeys.v20700,
       maskMove520)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), mark35, mark65, template86, [
       (EN.Certificate.SharedKeys.v17583, maskMove162), (EN.Certificate.SharedKeys.v20706,
       maskMove521)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), mark35, mark67, template86, [
       (EN.Certificate.SharedKeys.v17577, maskMove163), (EN.Certificate.SharedKeys.v20693,
       maskMove521)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), mark35, mark68, template86, [
       (EN.Certificate.SharedKeys.v17590, maskMove163), (EN.Certificate.SharedKeys.v20714,
       maskMove521)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), mark35, mark69, template87, [
       (EN.Certificate.SharedKeys.v17625, maskMove166), (EN.Certificate.SharedKeys.v20765,
       maskMove522)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), mark35, mark70, template87, [
       (EN.Certificate.SharedKeys.v17631, maskMove165), (EN.Certificate.SharedKeys.v20766,
       maskMove523)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), mark35, mark72, template87, [
       (EN.Certificate.SharedKeys.v17625, maskMove167), (EN.Certificate.SharedKeys.v20758,
       maskMove523)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), mark35, mark73, template87, [
       (EN.Certificate.SharedKeys.v17628, maskMove168), (EN.Certificate.SharedKeys.v20768,
       maskMove523)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), mark35, mark74, template87, [
       (EN.Certificate.SharedKeys.v17633, maskMove166), (EN.Certificate.SharedKeys.v20769,
       maskMove523)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), mark35, mark76, template87, [
       (EN.Certificate.SharedKeys.v17628, maskMove169), (EN.Certificate.SharedKeys.v20761,
       maskMove525)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), mark35, mark77, template87, [
       (EN.Certificate.SharedKeys.v17634, maskMove166), (EN.Certificate.SharedKeys.v20771,
       maskMove523)]⟩,
     ⟨(blockIndex 35), (blockIndex 116), mark35, mark116, template93, [
       (EN.Certificate.SharedKeys.v20658, maskMove229), (EN.Certificate.SharedKeys.v21387,
       maskMove585)]⟩,
     ⟨(blockIndex 35), (blockIndex 118), mark35, mark118, template93, [
       (EN.Certificate.SharedKeys.v20665, maskMove228), (EN.Certificate.SharedKeys.v21388,
       maskMove586)]⟩,
     ⟨(blockIndex 35), (blockIndex 119), mark35, mark119, template93, [
       (EN.Certificate.SharedKeys.v20661, maskMove230), (EN.Certificate.SharedKeys.v21390,
       maskMove586)]⟩,
     ⟨(blockIndex 35), (blockIndex 121), mark35, mark121, template93, [
       (EN.Certificate.SharedKeys.v20667, maskMove229), (EN.Certificate.SharedKeys.v21391,
       maskMove586)]⟩,
     ⟨(blockIndex 35), (blockIndex 122), mark35, mark122, template93, [
       (EN.Certificate.SharedKeys.v20668, maskMove229), (EN.Certificate.SharedKeys.v21393,
       maskMove586)]⟩,
     ⟨(blockIndex 35), (blockIndex 124), mark35, mark124, template94, [
       (EN.Certificate.SharedKeys.v20698, maskMove232), (EN.Certificate.SharedKeys.v21423,
       maskMove588)]⟩,
     ⟨(blockIndex 35), (blockIndex 126), mark35, mark126, template94, [
       (EN.Certificate.SharedKeys.v20705, maskMove231), (EN.Certificate.SharedKeys.v21424,
       maskMove589)]⟩,
     ⟨(blockIndex 35), (blockIndex 127), mark35, mark127, template94, [
       (EN.Certificate.SharedKeys.v20692, maskMove232), (EN.Certificate.SharedKeys.v21417,
       maskMove589)]⟩,
     ⟨(blockIndex 35), (blockIndex 128), mark35, mark128, template94, [
       (EN.Certificate.SharedKeys.v20706, maskMove232), (EN.Certificate.SharedKeys.v21426,
       maskMove589)]⟩,
     ⟨(blockIndex 35), (blockIndex 130), mark35, mark130, template94, [
       (EN.Certificate.SharedKeys.v20708, maskMove232), (EN.Certificate.SharedKeys.v21427,
       maskMove589)]⟩,
     ⟨(blockIndex 35), (blockIndex 131), mark35, mark131, template94, [
       (EN.Certificate.SharedKeys.v20709, maskMove232), (EN.Certificate.SharedKeys.v21429,
       maskMove589)]⟩,
     ⟨(blockIndex 35), (blockIndex 133), mark35, mark133, template95, [
       (EN.Certificate.SharedKeys.v20712, maskMove238), (EN.Certificate.SharedKeys.v21435,
       maskMove596)]⟩,
     ⟨(blockIndex 35), (blockIndex 135), mark35, mark135, template95, [
       (EN.Certificate.SharedKeys.v20716, maskMove237), (EN.Certificate.SharedKeys.v21436,
       maskMove598)]⟩,
     ⟨(blockIndex 35), (blockIndex 136), mark35, mark136, template95, [
       (EN.Certificate.SharedKeys.v20701, maskMove238), (EN.Certificate.SharedKeys.v21426,
       maskMove596)]⟩,
     ⟨(blockIndex 35), (blockIndex 138), mark35, mark138, template95, [
       (EN.Certificate.SharedKeys.v20708, maskMove237), (EN.Certificate.SharedKeys.v21431,
       maskMove598)]⟩,
     ⟨(blockIndex 35), (blockIndex 139), mark35, mark139, template95, [
       (EN.Certificate.SharedKeys.v20694, maskMove238), (EN.Certificate.SharedKeys.v21419,
       maskMove598)]⟩,
     ⟨(blockIndex 35), (blockIndex 140), mark35, mark140, template95, [
       (EN.Certificate.SharedKeys.v20717, maskMove238), (EN.Certificate.SharedKeys.v21438,
       maskMove598)]⟩,
     ⟨(blockIndex 35), (blockIndex 142), mark35, mark142, template96, [
       (EN.Certificate.SharedKeys.v20766, maskMove241), (EN.Certificate.SharedKeys.v21485,
       maskMove600)]⟩] (by checked_rfl)

end Representatives1120

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1152


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 144), mark35, mark144, template96, [
      (EN.Certificate.SharedKeys.v20773, maskMove240), (EN.Certificate.SharedKeys.v21486,
      maskMove601)]⟩,
     ⟨(blockIndex 35), (blockIndex 145), mark35, mark145, template96, [
       (EN.Certificate.SharedKeys.v20759, maskMove241), (EN.Certificate.SharedKeys.v21478,
       maskMove601)]⟩,
     ⟨(blockIndex 35), (blockIndex 146), mark35, mark146, template96, [
       (EN.Certificate.SharedKeys.v20769, maskMove243), (EN.Certificate.SharedKeys.v21488,
       maskMove601)]⟩,
     ⟨(blockIndex 35), (blockIndex 148), mark35, mark148, template96, [
       (EN.Certificate.SharedKeys.v20775, maskMove241), (EN.Certificate.SharedKeys.v21489,
       maskMove601)]⟩,
     ⟨(blockIndex 35), (blockIndex 149), mark35, mark149, template96, [
       (EN.Certificate.SharedKeys.v20762, maskMove243), (EN.Certificate.SharedKeys.v21481,
       maskMove603)]⟩,
     ⟨(blockIndex 35), (blockIndex 150), mark35, mark150, template96, [
       (EN.Certificate.SharedKeys.v20776, maskMove241), (EN.Certificate.SharedKeys.v21491,
       maskMove601)]⟩,
     ⟨(blockIndex 35), (blockIndex 262), mark35, mark262, template101, [
       (EN.Certificate.SharedKeys.v21388, maskMove378), (EN.Certificate.SharedKeys.v21523,
       maskMove741)]⟩,
     ⟨(blockIndex 35), (blockIndex 265), mark35, mark265, template101, [
       (EN.Certificate.SharedKeys.v21391, maskMove379), (EN.Certificate.SharedKeys.v21525,
       maskMove742)]⟩,
     ⟨(blockIndex 35), (blockIndex 268), mark35, mark268, template101, [
       (EN.Certificate.SharedKeys.v21396, maskMove378), (EN.Certificate.SharedKeys.v21525,
       maskMove744)]⟩,
     ⟨(blockIndex 35), (blockIndex 271), mark35, mark271, template102, [
       (EN.Certificate.SharedKeys.v21424, maskMove380), (EN.Certificate.SharedKeys.v21530,
       maskMove746)]⟩,
     ⟨(blockIndex 35), (blockIndex 274), mark35, mark274, template102, [
       (EN.Certificate.SharedKeys.v21418, maskMove380), (EN.Certificate.SharedKeys.v21527,
       maskMove747)]⟩,
     ⟨(blockIndex 35), (blockIndex 275), mark35, mark275, template102, [
       (EN.Certificate.SharedKeys.v21431, maskMove380), (EN.Certificate.SharedKeys.v21534,
       maskMove747)]⟩,
     ⟨(blockIndex 35), (blockIndex 278), mark35, mark278, template102, [
       (EN.Certificate.SharedKeys.v21433, maskMove380), (EN.Certificate.SharedKeys.v21532,
       maskMove747)]⟩,
     ⟨(blockIndex 35), (blockIndex 281), mark35, mark281, template103, [
       (EN.Certificate.SharedKeys.v21436, maskMove386), (EN.Certificate.SharedKeys.v21536,
       maskMove753)]⟩,
     ⟨(blockIndex 35), (blockIndex 284), mark35, mark284, template103, [
       (EN.Certificate.SharedKeys.v21427, maskMove386), (EN.Certificate.SharedKeys.v21534,
       maskMove753)]⟩,
     ⟨(blockIndex 35), (blockIndex 287), mark35, mark287, template103, [
       (EN.Certificate.SharedKeys.v21420, maskMove386), (EN.Certificate.SharedKeys.v21528,
       maskMove755)]⟩,
     ⟨(blockIndex 35), (blockIndex 288), mark35, mark288, template103, [
       (EN.Certificate.SharedKeys.v21440, maskMove386), (EN.Certificate.SharedKeys.v21534,
       maskMove757)]⟩,
     ⟨(blockIndex 35), (blockIndex 291), mark35, mark291, template104, [
       (EN.Certificate.SharedKeys.v21486, maskMove388), (EN.Certificate.SharedKeys.v21547,
       maskMove760)]⟩,
     ⟨(blockIndex 35), (blockIndex 294), mark35, mark294, template104, [
       (EN.Certificate.SharedKeys.v21479, maskMove388), (EN.Certificate.SharedKeys.v21540,
       maskMove762)]⟩,
     ⟨(blockIndex 35), (blockIndex 295), mark35, mark295, template104, [
       (EN.Certificate.SharedKeys.v21489, maskMove389), (EN.Certificate.SharedKeys.v21549,
       maskMove762)]⟩,
     ⟨(blockIndex 35), (blockIndex 298), mark35, mark298, template104, [
       (EN.Certificate.SharedKeys.v21482, maskMove389), (EN.Certificate.SharedKeys.v21541,
       maskMove764)]⟩,
     ⟨(blockIndex 35), (blockIndex 299), mark35, mark299, template104, [
       (EN.Certificate.SharedKeys.v21494, maskMove388), (EN.Certificate.SharedKeys.v21545,
       maskMove760)]⟩,
     ⟨(blockIndex 40), (blockIndex 40), mark40, mark40, template105, [
       (EN.Certificate.SharedKeys.v01700, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 41), mark40, mark41, template106, [
       (EN.Certificate.SharedKeys.v07410, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 42), mark40, mark42, template105, [
       (EN.Certificate.SharedKeys.v01715, maskMove2)]⟩,
     ⟨(blockIndex 40), (blockIndex 43), mark40, mark43, template106, [
       (EN.Certificate.SharedKeys.v07417, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 46), mark40, mark46, template105, [
       (EN.Certificate.SharedKeys.v01732, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 47), mark40, mark47, template106, [
       (EN.Certificate.SharedKeys.v07423, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 48), mark40, mark48, template105, [
       (EN.Certificate.SharedKeys.v01743, maskMove8)]⟩,
     ⟨(blockIndex 40), (blockIndex 49), mark40, mark49, template106, [
       (EN.Certificate.SharedKeys.v07429, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 52), mark40, mark52, template106, [
       (EN.Certificate.SharedKeys.v07435, maskMove29)]⟩,
     ⟨(blockIndex 40), (blockIndex 53), mark40, mark53, template107, [
       (EN.Certificate.SharedKeys.v07714, maskMove32)]⟩] (by checked_rfl)

end Representatives1152

namespace Representatives1184


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 54), mark40, mark54, template107, [
      (EN.Certificate.SharedKeys.v07727, maskMove32)]⟩,
     ⟨(blockIndex 40), (blockIndex 56), mark40, mark56, template107, [
       (EN.Certificate.SharedKeys.v07720, maskMove32)]⟩,
     ⟨(blockIndex 40), (blockIndex 57), mark40, mark57, template107, [
       (EN.Certificate.SharedKeys.v07733, maskMove32)]⟩,
     ⟨(blockIndex 40), (blockIndex 58), mark40, mark58, template107, [
       (EN.Certificate.SharedKeys.v07740, maskMove32)]⟩,
     ⟨(blockIndex 40), (blockIndex 60), mark40, mark60, template107, [
       (EN.Certificate.SharedKeys.v07746, maskMove32)]⟩,
     ⟨(blockIndex 40), (blockIndex 61), mark40, mark61, template108, [
       (EN.Certificate.SharedKeys.v07825, maskMove33)]⟩,
     ⟨(blockIndex 40), (blockIndex 62), mark40, mark62, template108, [
       (EN.Certificate.SharedKeys.v07832, maskMove33)]⟩,
     ⟨(blockIndex 40), (blockIndex 64), mark40, mark64, template108, [
       (EN.Certificate.SharedKeys.v07733, maskMove33)]⟩,
     ⟨(blockIndex 40), (blockIndex 65), mark40, mark65, template108, [
       (EN.Certificate.SharedKeys.v07798, maskMove33)]⟩,
     ⟨(blockIndex 40), (blockIndex 67), mark40, mark67, template108, [
       (EN.Certificate.SharedKeys.v07765, maskMove33)]⟩,
     ⟨(blockIndex 40), (blockIndex 68), mark40, mark68, template108, [
       (EN.Certificate.SharedKeys.v07838, maskMove33)]⟩,
     ⟨(blockIndex 40), (blockIndex 69), mark40, mark69, template109, [
       (EN.Certificate.SharedKeys.v08070, maskMove35)]⟩,
     ⟨(blockIndex 40), (blockIndex 70), mark40, mark70, template109, [
       (EN.Certificate.SharedKeys.v08082, maskMove35)]⟩,
     ⟨(blockIndex 40), (blockIndex 72), mark40, mark72, template109, [
       (EN.Certificate.SharedKeys.v08075, maskMove36)]⟩,
     ⟨(blockIndex 40), (blockIndex 73), mark40, mark73, template109, [
       (EN.Certificate.SharedKeys.v08088, maskMove35)]⟩,
     ⟨(blockIndex 40), (blockIndex 74), mark40, mark74, template109, [
       (EN.Certificate.SharedKeys.v08098, maskMove35)]⟩,
     ⟨(blockIndex 40), (blockIndex 76), mark40, mark76, template109, [
       (EN.Certificate.SharedKeys.v08092, maskMove38)]⟩,
     ⟨(blockIndex 40), (blockIndex 77), mark40, mark77, template109, [
       (EN.Certificate.SharedKeys.v08104, maskMove35)]⟩,
     ⟨(blockIndex 40), (blockIndex 78), mark40, mark78, template110, [
       (EN.Certificate.SharedKeys.v01699, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 79), mark40, mark79, template111, [
       (EN.Certificate.SharedKeys.v07440, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 80), mark40, mark80, template110, [
       (EN.Certificate.SharedKeys.v01716, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 81), mark40, mark81, template111, [
       (EN.Certificate.SharedKeys.v07415, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 82), mark40, mark82, template110, [
       (EN.Certificate.SharedKeys.v01714, maskMove3)]⟩,
     ⟨(blockIndex 40), (blockIndex 83), mark40, mark83, template111, [
       (EN.Certificate.SharedKeys.v07446, maskMove40)]⟩,
     ⟨(blockIndex 40), (blockIndex 84), mark40, mark84, template110, [
       (EN.Certificate.SharedKeys.v01731, maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 85), mark40, mark85, template111, [
       (EN.Certificate.SharedKeys.v07453, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 86), mark40, mark86, template110, [
       (EN.Certificate.SharedKeys.v01744, maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 87), mark40, mark87, template111, [
       (EN.Certificate.SharedKeys.v07427, maskMove41)]⟩,
     ⟨(blockIndex 40), (blockIndex 88), mark40, mark88, template110, [
       (EN.Certificate.SharedKeys.v01742, maskMove9)]⟩,
     ⟨(blockIndex 40), (blockIndex 89), mark40, mark89, template111, [
       (EN.Certificate.SharedKeys.v07458, maskMove42)]⟩,
     ⟨(blockIndex 40), (blockIndex 90), mark40, mark90, template111, [
       (EN.Certificate.SharedKeys.v07464, maskMove39)]⟩,
     ⟨(blockIndex 40), (blockIndex 91), mark40, mark91, template112, [
       (EN.Certificate.SharedKeys.v07783, maskMove43)]⟩] (by checked_rfl)

end Representatives1184

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1216


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 92), mark40, mark92, template112, [
      (EN.Certificate.SharedKeys.v07725, maskMove43)]⟩,
     ⟨(blockIndex 40), (blockIndex 93), mark40, mark93, template112, [
       (EN.Certificate.SharedKeys.v07789, maskMove44)]⟩,
     ⟨(blockIndex 40), (blockIndex 94), mark40, mark94, template112, [
       (EN.Certificate.SharedKeys.v07757, maskMove43)]⟩,
     ⟨(blockIndex 40), (blockIndex 95), mark40, mark95, template112, [
       (EN.Certificate.SharedKeys.v07803, maskMove43)]⟩,
     ⟨(blockIndex 40), (blockIndex 96), mark40, mark96, template112, [
       (EN.Certificate.SharedKeys.v07796, maskMove43)]⟩,
     ⟨(blockIndex 40), (blockIndex 97), mark40, mark97, template112, [
       (EN.Certificate.SharedKeys.v07810, maskMove43)]⟩,
     ⟨(blockIndex 40), (blockIndex 98), mark40, mark98, template112, [
       (EN.Certificate.SharedKeys.v07817, maskMove43)]⟩,
     ⟨(blockIndex 40), (blockIndex 99), mark40, mark99, template113, [
       (EN.Certificate.SharedKeys.v07843, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 100), mark40, mark100, template113, [
       (EN.Certificate.SharedKeys.v07830, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 101), mark40, mark101, template113, [
       (EN.Certificate.SharedKeys.v07849, maskMove46)]⟩,
     ⟨(blockIndex 40), (blockIndex 102), mark40, mark102, template113, [
       (EN.Certificate.SharedKeys.v07803, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 103), mark40, mark103, template113, [
       (EN.Certificate.SharedKeys.v07738, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 104), mark40, mark104, template113, [
       (EN.Certificate.SharedKeys.v07809, maskMove46)]⟩,
     ⟨(blockIndex 40), (blockIndex 105), mark40, mark105, template113, [
       (EN.Certificate.SharedKeys.v07770, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 106), mark40, mark106, template113, [
       (EN.Certificate.SharedKeys.v07856, maskMove45)]⟩,
     ⟨(blockIndex 40), (blockIndex 107), mark40, mark107, template114, [
       (EN.Certificate.SharedKeys.v08109, maskMove47)]⟩,
     ⟨(blockIndex 40), (blockIndex 108), mark40, mark108, template114, [
       (EN.Certificate.SharedKeys.v08080, maskMove47)]⟩,
     ⟨(blockIndex 40), (blockIndex 109), mark40, mark109, template114, [
       (EN.Certificate.SharedKeys.v08114, maskMove49)]⟩,
     ⟨(blockIndex 40), (blockIndex 110), mark40, mark110, template114, [
       (EN.Certificate.SharedKeys.v08080, maskMove48)]⟩,
     ⟨(blockIndex 40), (blockIndex 111), mark40, mark111, template114, [
       (EN.Certificate.SharedKeys.v08120, maskMove47)]⟩,
     ⟨(blockIndex 40), (blockIndex 112), mark40, mark112, template114, [
       (EN.Certificate.SharedKeys.v08096, maskMove50)]⟩,
     ⟨(blockIndex 40), (blockIndex 113), mark40, mark113, template114, [
       (EN.Certificate.SharedKeys.v08124, maskMove52)]⟩,
     ⟨(blockIndex 40), (blockIndex 114), mark40, mark114, template114, [
       (EN.Certificate.SharedKeys.v08096, maskMove51)]⟩,
     ⟨(blockIndex 40), (blockIndex 115), mark40, mark115, template114, [
       (EN.Certificate.SharedKeys.v08129, maskMove47)]⟩,
     ⟨(blockIndex 40), (blockIndex 116), mark40, mark116, template115, [
       (EN.Certificate.SharedKeys.v10932, maskMove53)]⟩,
     ⟨(blockIndex 40), (blockIndex 117), mark40, mark117, template115, [
       (EN.Certificate.SharedKeys.v10935, maskMove54)]⟩,
     ⟨(blockIndex 40), (blockIndex 118), mark40, mark118, template115, [
       (EN.Certificate.SharedKeys.v10942, maskMove53)]⟩,
     ⟨(blockIndex 40), (blockIndex 119), mark40, mark119, template115, [
       (EN.Certificate.SharedKeys.v10938, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 120), mark40, mark120, template115, [
       (EN.Certificate.SharedKeys.v10948, maskMove56)]⟩,
     ⟨(blockIndex 40), (blockIndex 121), mark40, mark121, template115, [
       (EN.Certificate.SharedKeys.v10952, maskMove53)]⟩,
     ⟨(blockIndex 40), (blockIndex 122), mark40, mark122, template115, [
       (EN.Certificate.SharedKeys.v10945, maskMove57)]⟩,
     ⟨(blockIndex 40), (blockIndex 123), mark40, mark123, template115, [
       (EN.Certificate.SharedKeys.v10955, maskMove57)]⟩] (by checked_rfl)

end Representatives1216

namespace Representatives1248


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 124), mark40, mark124, template116, [
      (EN.Certificate.SharedKeys.v11118, maskMove61)]⟩,
     ⟨(blockIndex 40), (blockIndex 125), mark40, mark125, template116, [
       (EN.Certificate.SharedKeys.v11124, maskMove62)]⟩,
     ⟨(blockIndex 40), (blockIndex 126), mark40, mark126, template116, [
       (EN.Certificate.SharedKeys.v11131, maskMove61)]⟩,
     ⟨(blockIndex 40), (blockIndex 127), mark40, mark127, template116, [
       (EN.Certificate.SharedKeys.v11085, maskMove61)]⟩,
     ⟨(blockIndex 40), (blockIndex 128), mark40, mark128, template116, [
       (EN.Certificate.SharedKeys.v11138, maskMove61)]⟩,
     ⟨(blockIndex 40), (blockIndex 129), mark40, mark129, template116, [
       (EN.Certificate.SharedKeys.v11145, maskMove61)]⟩,
     ⟨(blockIndex 40), (blockIndex 130), mark40, mark130, template116, [
       (EN.Certificate.SharedKeys.v11152, maskMove61)]⟩,
     ⟨(blockIndex 40), (blockIndex 131), mark40, mark131, template116, [
       (EN.Certificate.SharedKeys.v11159, maskMove61)]⟩,
     ⟨(blockIndex 40), (blockIndex 132), mark40, mark132, template116, [
       (EN.Certificate.SharedKeys.v11166, maskMove61)]⟩,
     ⟨(blockIndex 40), (blockIndex 133), mark40, mark133, template117, [
       (EN.Certificate.SharedKeys.v11199, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 134), mark40, mark134, template117, [
       (EN.Certificate.SharedKeys.v11205, maskMove64)]⟩,
     ⟨(blockIndex 40), (blockIndex 135), mark40, mark135, template117, [
       (EN.Certificate.SharedKeys.v11212, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 136), mark40, mark136, template117, [
       (EN.Certificate.SharedKeys.v11138, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 137), mark40, mark137, template117, [
       (EN.Certificate.SharedKeys.v11144, maskMove64)]⟩,
     ⟨(blockIndex 40), (blockIndex 138), mark40, mark138, template117, [
       (EN.Certificate.SharedKeys.v11179, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 139), mark40, mark139, template117, [
       (EN.Certificate.SharedKeys.v11098, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 140), mark40, mark140, template117, [
       (EN.Certificate.SharedKeys.v11219, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 141), mark40, mark141, template117, [
       (EN.Certificate.SharedKeys.v11226, maskMove63)]⟩,
     ⟨(blockIndex 40), (blockIndex 142), mark40, mark142, template118, [
       (EN.Certificate.SharedKeys.v11528, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 143), mark40, mark143, template118, [
       (EN.Certificate.SharedKeys.v11534, maskMove66)]⟩,
     ⟨(blockIndex 40), (blockIndex 144), mark40, mark144, template118, [
       (EN.Certificate.SharedKeys.v11541, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 145), mark40, mark145, template118, [
       (EN.Certificate.SharedKeys.v11490, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 146), mark40, mark146, template118, [
       (EN.Certificate.SharedKeys.v11548, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 147), mark40, mark147, template118, [
       (EN.Certificate.SharedKeys.v11553, maskMove68)]⟩,
     ⟨(blockIndex 40), (blockIndex 148), mark40, mark148, template118, [
       (EN.Certificate.SharedKeys.v11559, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 149), mark40, mark149, template118, [
       (EN.Certificate.SharedKeys.v11508, maskMove67)]⟩,
     ⟨(blockIndex 40), (blockIndex 150), mark40, mark150, template118, [
       (EN.Certificate.SharedKeys.v11566, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 151), mark40, mark151, template118, [
       (EN.Certificate.SharedKeys.v11573, maskMove65)]⟩,
     ⟨(blockIndex 40), (blockIndex 226), mark40, mark226, template119, [
       (EN.Certificate.SharedKeys.v10957, maskMove89)]⟩,
     ⟨(blockIndex 40), (blockIndex 227), mark40, mark227, template119, [
       (EN.Certificate.SharedKeys.v10940, maskMove89)]⟩,
     ⟨(blockIndex 40), (blockIndex 229), mark40, mark229, template119, [
       (EN.Certificate.SharedKeys.v10963, maskMove89)]⟩,
     ⟨(blockIndex 40), (blockIndex 230), mark40, mark230, template119, [
       (EN.Certificate.SharedKeys.v10950, maskMove90)]⟩] (by checked_rfl)

end Representatives1248

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1280


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 232), mark40, mark232, template119, [
      (EN.Certificate.SharedKeys.v10968, maskMove89)]⟩,
     ⟨(blockIndex 40), (blockIndex 234), mark40, mark234, template120, [
       (EN.Certificate.SharedKeys.v11171, maskMove93)]⟩,
     ⟨(blockIndex 40), (blockIndex 235), mark40, mark235, template120, [
       (EN.Certificate.SharedKeys.v11129, maskMove93)]⟩,
     ⟨(blockIndex 40), (blockIndex 237), mark40, mark237, template120, [
       (EN.Certificate.SharedKeys.v11090, maskMove93)]⟩,
     ⟨(blockIndex 40), (blockIndex 238), mark40, mark238, template120, [
       (EN.Certificate.SharedKeys.v11184, maskMove93)]⟩,
     ⟨(blockIndex 40), (blockIndex 239), mark40, mark239, template120, [
       (EN.Certificate.SharedKeys.v11177, maskMove93)]⟩,
     ⟨(blockIndex 40), (blockIndex 241), mark40, mark241, template120, [
       (EN.Certificate.SharedKeys.v11190, maskMove93)]⟩,
     ⟨(blockIndex 40), (blockIndex 243), mark40, mark243, template121, [
       (EN.Certificate.SharedKeys.v11231, maskMove94)]⟩,
     ⟨(blockIndex 40), (blockIndex 244), mark40, mark244, template121, [
       (EN.Certificate.SharedKeys.v11210, maskMove94)]⟩,
     ⟨(blockIndex 40), (blockIndex 246), mark40, mark246, template121, [
       (EN.Certificate.SharedKeys.v11184, maskMove94)]⟩,
     ⟨(blockIndex 40), (blockIndex 247), mark40, mark247, template121, [
       (EN.Certificate.SharedKeys.v11150, maskMove94)]⟩,
     ⟨(blockIndex 40), (blockIndex 249), mark40, mark249, template121, [
       (EN.Certificate.SharedKeys.v11103, maskMove94)]⟩,
     ⟨(blockIndex 40), (blockIndex 250), mark40, mark250, template121, [
       (EN.Certificate.SharedKeys.v11237, maskMove94)]⟩,
     ⟨(blockIndex 40), (blockIndex 252), mark40, mark252, template122, [
       (EN.Certificate.SharedKeys.v11578, maskMove96)]⟩,
     ⟨(blockIndex 40), (blockIndex 253), mark40, mark253, template122, [
       (EN.Certificate.SharedKeys.v11539, maskMove96)]⟩,
     ⟨(blockIndex 40), (blockIndex 255), mark40, mark255, template122, [
       (EN.Certificate.SharedKeys.v11495, maskMove96)]⟩,
     ⟨(blockIndex 40), (blockIndex 256), mark40, mark256, template122, [
       (EN.Certificate.SharedKeys.v11584, maskMove96)]⟩,
     ⟨(blockIndex 40), (blockIndex 257), mark40, mark257, template122, [
       (EN.Certificate.SharedKeys.v11557, maskMove97)]⟩,
     ⟨(blockIndex 40), (blockIndex 259), mark40, mark259, template122, [
       (EN.Certificate.SharedKeys.v11513, maskMove97)]⟩,
     ⟨(blockIndex 40), (blockIndex 260), mark40, mark260, template122, [
       (EN.Certificate.SharedKeys.v11589, maskMove96)]⟩,
     ⟨(blockIndex 40), (blockIndex 262), mark40, mark262, template123, [
       (EN.Certificate.SharedKeys.v11763, maskMove98)]⟩,
     ⟨(blockIndex 40), (blockIndex 263), mark40, mark263, template123, [
       (EN.Certificate.SharedKeys.v11766, maskMove99)]⟩,
     ⟨(blockIndex 40), (blockIndex 265), mark40, mark265, template123, [
       (EN.Certificate.SharedKeys.v11768, maskMove106)]⟩,
     ⟨(blockIndex 40), (blockIndex 266), mark40, mark266, template123, [
       (EN.Certificate.SharedKeys.v11771, maskMove103)]⟩,
     ⟨(blockIndex 40), (blockIndex 268), mark40, mark268, template123, [
       (EN.Certificate.SharedKeys.v11768, maskMove108)]⟩,
     ⟨(blockIndex 40), (blockIndex 269), mark40, mark269, template123, [
       (EN.Certificate.SharedKeys.v11771, maskMove104)]⟩,
     ⟨(blockIndex 40), (blockIndex 271), mark40, mark271, template124, [
       (EN.Certificate.SharedKeys.v11789, maskMove116)]⟩,
     ⟨(blockIndex 40), (blockIndex 272), mark40, mark272, template124, [
       (EN.Certificate.SharedKeys.v11795, maskMove117)]⟩,
     ⟨(blockIndex 40), (blockIndex 274), mark40, mark274, template124, [
       (EN.Certificate.SharedKeys.v11778, maskMove116)]⟩,
     ⟨(blockIndex 40), (blockIndex 275), mark40, mark275, template124, [
       (EN.Certificate.SharedKeys.v11811, maskMove116)]⟩,
     ⟨(blockIndex 40), (blockIndex 276), mark40, mark276, template124, [
       (EN.Certificate.SharedKeys.v11818, maskMove116)]⟩,
     ⟨(blockIndex 40), (blockIndex 278), mark40, mark278, template124, [
       (EN.Certificate.SharedKeys.v11801, maskMove116)]⟩] (by checked_rfl)

end Representatives1280

namespace Representatives1312


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 279), mark40, mark279, template124, [
      (EN.Certificate.SharedKeys.v11806, maskMove121)]⟩,
     ⟨(blockIndex 40), (blockIndex 281), mark40, mark281, template125, [
       (EN.Certificate.SharedKeys.v11824, maskMove122)]⟩,
     ⟨(blockIndex 40), (blockIndex 282), mark40, mark282, template125, [
       (EN.Certificate.SharedKeys.v11829, maskMove123)]⟩,
     ⟨(blockIndex 40), (blockIndex 284), mark40, mark284, template125, [
       (EN.Certificate.SharedKeys.v11811, maskMove122)]⟩,
     ⟨(blockIndex 40), (blockIndex 285), mark40, mark285, template125, [
       (EN.Certificate.SharedKeys.v11817, maskMove123)]⟩,
     ⟨(blockIndex 40), (blockIndex 287), mark40, mark287, template125, [
       (EN.Certificate.SharedKeys.v11784, maskMove122)]⟩,
     ⟨(blockIndex 40), (blockIndex 288), mark40, mark288, template125, [
       (EN.Certificate.SharedKeys.v11811, maskMove126)]⟩,
     ⟨(blockIndex 40), (blockIndex 289), mark40, mark289, template125, [
       (EN.Certificate.SharedKeys.v11817, maskMove127)]⟩,
     ⟨(blockIndex 40), (blockIndex 291), mark40, mark291, template126, [
       (EN.Certificate.SharedKeys.v11884, maskMove130)]⟩,
     ⟨(blockIndex 40), (blockIndex 292), mark40, mark292, template126, [
       (EN.Certificate.SharedKeys.v11890, maskMove131)]⟩,
     ⟨(blockIndex 40), (blockIndex 294), mark40, mark294, template126, [
       (EN.Certificate.SharedKeys.v11849, maskMove130)]⟩,
     ⟨(blockIndex 40), (blockIndex 295), mark40, mark295, template126, [
       (EN.Certificate.SharedKeys.v11896, maskMove130)]⟩,
     ⟨(blockIndex 40), (blockIndex 296), mark40, mark296, template126, [
       (EN.Certificate.SharedKeys.v11901, maskMove135)]⟩,
     ⟨(blockIndex 40), (blockIndex 298), mark40, mark298, template126, [
       (EN.Certificate.SharedKeys.v11855, maskMove134)]⟩,
     ⟨(blockIndex 40), (blockIndex 299), mark40, mark299, template126, [
       (EN.Certificate.SharedKeys.v11871, maskMove130)]⟩,
     ⟨(blockIndex 40), (blockIndex 300), mark40, mark300, template126, [
       (EN.Certificate.SharedKeys.v11877, maskMove131)]⟩,
     ⟨(blockIndex 41), (blockIndex 41), mark41, mark41, template127, [
       (EN.Certificate.SharedKeys.v17667, maskMove170), (EN.Certificate.SharedKeys.v23611,
       maskMove526)]⟩,
     ⟨(blockIndex 41), (blockIndex 42), mark41, mark42, template128, [
       (EN.Certificate.SharedKeys.v07417, maskMove29)]⟩,
     ⟨(blockIndex 41), (blockIndex 43), mark41, mark43, template127, [
       (EN.Certificate.SharedKeys.v17670, maskMove170), (EN.Certificate.SharedKeys.v23612,
       maskMove526)]⟩,
     ⟨(blockIndex 41), (blockIndex 47), mark41, mark47, template127, [
       (EN.Certificate.SharedKeys.v17668, maskMove170), (EN.Certificate.SharedKeys.v23613,
       maskMove526)]⟩,
     ⟨(blockIndex 41), (blockIndex 48), mark41, mark48, template128, [
       (EN.Certificate.SharedKeys.v07429, maskMove29)]⟩,
     ⟨(blockIndex 41), (blockIndex 49), mark41, mark49, template127, [
       (EN.Certificate.SharedKeys.v17671, maskMove170), (EN.Certificate.SharedKeys.v23614,
       maskMove526)]⟩,
     ⟨(blockIndex 41), (blockIndex 52), mark41, mark52, template127, [
       (EN.Certificate.SharedKeys.v17669, maskMove171), (EN.Certificate.SharedKeys.v23615,
       maskMove527)]⟩,
     ⟨(blockIndex 41), (blockIndex 53), mark41, mark53, template129, [
       (EN.Certificate.SharedKeys.v18986, maskMove172), (EN.Certificate.SharedKeys.v23689,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 54), mark41, mark54, template129, [
       (EN.Certificate.SharedKeys.v18990, maskMove172), (EN.Certificate.SharedKeys.v23691,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 56), mark41, mark56, template129, [
       (EN.Certificate.SharedKeys.v18991, maskMove172), (EN.Certificate.SharedKeys.v23690,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 57), mark41, mark57, template129, [
       (EN.Certificate.SharedKeys.v18987, maskMove172), (EN.Certificate.SharedKeys.v23692,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 58), mark41, mark58, template129, [
       (EN.Certificate.SharedKeys.v18992, maskMove172), (EN.Certificate.SharedKeys.v23693,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 60), mark41, mark60, template129, [
       (EN.Certificate.SharedKeys.v18988, maskMove172), (EN.Certificate.SharedKeys.v23694,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 61), mark41, mark61, template130, [
       (EN.Certificate.SharedKeys.v18993, maskMove175), (EN.Certificate.SharedKeys.v23712,
       maskMove531)]⟩,
     ⟨(blockIndex 41), (blockIndex 62), mark41, mark62, template130, [
       (EN.Certificate.SharedKeys.v18998, maskMove175), (EN.Certificate.SharedKeys.v23713,
       maskMove531)]⟩,
     ⟨(blockIndex 41), (blockIndex 64), mark41, mark64, template130, [
       (EN.Certificate.SharedKeys.v18987, maskMove175), (EN.Certificate.SharedKeys.v23692,
       maskMove531)]⟩] (by checked_rfl)

end Representatives1312

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1344


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 65), mark41, mark65, template130, [
      (EN.Certificate.SharedKeys.v18996, maskMove175), (EN.Certificate.SharedKeys.v23706,
      maskMove531)]⟩,
     ⟨(blockIndex 41), (blockIndex 67), mark41, mark67, template130, [
       (EN.Certificate.SharedKeys.v18997, maskMove175), (EN.Certificate.SharedKeys.v23699,
       maskMove531)]⟩,
     ⟨(blockIndex 41), (blockIndex 68), mark41, mark68, template130, [
       (EN.Certificate.SharedKeys.v18994, maskMove175), (EN.Certificate.SharedKeys.v23714,
       maskMove531)]⟩,
     ⟨(blockIndex 41), (blockIndex 69), mark41, mark69, template131, [
       (EN.Certificate.SharedKeys.v20362, maskMove180), (EN.Certificate.SharedKeys.v23913,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 70), mark41, mark70, template131, [
       (EN.Certificate.SharedKeys.v20364, maskMove180), (EN.Certificate.SharedKeys.v23915,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 72), mark41, mark72, template131, [
       (EN.Certificate.SharedKeys.v20363, maskMove180), (EN.Certificate.SharedKeys.v23914,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 73), mark41, mark73, template131, [
       (EN.Certificate.SharedKeys.v20365, maskMove180), (EN.Certificate.SharedKeys.v23916,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 74), mark41, mark74, template131, [
       (EN.Certificate.SharedKeys.v20367, maskMove180), (EN.Certificate.SharedKeys.v23918,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 76), mark41, mark76, template131, [
       (EN.Certificate.SharedKeys.v20366, maskMove180), (EN.Certificate.SharedKeys.v23917,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 77), mark41, mark77, template131, [
       (EN.Certificate.SharedKeys.v20368, maskMove180), (EN.Certificate.SharedKeys.v23919,
       maskMove536)]⟩,
     ⟨(blockIndex 41), (blockIndex 78), mark41, mark78, template132, [
       (EN.Certificate.SharedKeys.v07408, maskMove30)]⟩,
     ⟨(blockIndex 41), (blockIndex 79), mark41, mark79, template133, [
       (EN.Certificate.SharedKeys.v18829, maskMove205), (EN.Certificate.SharedKeys.v29660,
       maskMove565)]⟩,
     ⟨(blockIndex 41), (blockIndex 81), mark41, mark81, template133, [
       (EN.Certificate.SharedKeys.v18832, maskMove205), (EN.Certificate.SharedKeys.v29661,
       maskMove566)]⟩,
     ⟨(blockIndex 41), (blockIndex 82), mark41, mark82, template132, [
       (EN.Certificate.SharedKeys.v07414, maskMove30)]⟩,
     ⟨(blockIndex 41), (blockIndex 83), mark41, mark83, template133, [
       (EN.Certificate.SharedKeys.v18835, maskMove205), (EN.Certificate.SharedKeys.v29662,
       maskMove565)]⟩,
     ⟨(blockIndex 41), (blockIndex 84), mark41, mark84, template132, [
       (EN.Certificate.SharedKeys.v07421, maskMove30)]⟩,
     ⟨(blockIndex 41), (blockIndex 85), mark41, mark85, template133, [
       (EN.Certificate.SharedKeys.v18830, maskMove205), (EN.Certificate.SharedKeys.v29663,
       maskMove565)]⟩,
     ⟨(blockIndex 41), (blockIndex 87), mark41, mark87, template133, [
       (EN.Certificate.SharedKeys.v18833, maskMove205), (EN.Certificate.SharedKeys.v29664,
       maskMove565)]⟩,
     ⟨(blockIndex 41), (blockIndex 88), mark41, mark88, template132, [
       (EN.Certificate.SharedKeys.v07426, maskMove30)]⟩,
     ⟨(blockIndex 41), (blockIndex 89), mark41, mark89, template133, [
       (EN.Certificate.SharedKeys.v18836, maskMove205), (EN.Certificate.SharedKeys.v29665,
       maskMove565)]⟩,
     ⟨(blockIndex 41), (blockIndex 90), mark41, mark90, template133, [
       (EN.Certificate.SharedKeys.v18834, maskMove205), (EN.Certificate.SharedKeys.v29667,
       maskMove565)]⟩,
     ⟨(blockIndex 41), (blockIndex 91), mark41, mark91, template134, [
       (EN.Certificate.SharedKeys.v24756, maskMove208), (EN.Certificate.SharedKeys.v29709,
       maskMove567)]⟩,
     ⟨(blockIndex 41), (blockIndex 92), mark41, mark92, template134, [
       (EN.Certificate.SharedKeys.v24757, maskMove208), (EN.Certificate.SharedKeys.v29710,
       maskMove567)]⟩,
     ⟨(blockIndex 41), (blockIndex 93), mark41, mark93, template134, [
       (EN.Certificate.SharedKeys.v24759, maskMove208), (EN.Certificate.SharedKeys.v29711,
       maskMove567)]⟩,
     ⟨(blockIndex 41), (blockIndex 94), mark41, mark94, template134, [
       (EN.Certificate.SharedKeys.v24758, maskMove208), (EN.Certificate.SharedKeys.v29700,
       maskMove567)]⟩,
     ⟨(blockIndex 41), (blockIndex 95), mark41, mark95, template134, [
       (EN.Certificate.SharedKeys.v24760, maskMove208), (EN.Certificate.SharedKeys.v29712,
       maskMove567)]⟩,
     ⟨(blockIndex 41), (blockIndex 96), mark41, mark96, template134, [
       (EN.Certificate.SharedKeys.v24761, maskMove208), (EN.Certificate.SharedKeys.v29713,
       maskMove567)]⟩,
     ⟨(blockIndex 41), (blockIndex 97), mark41, mark97, template134, [
       (EN.Certificate.SharedKeys.v24762, maskMove208), (EN.Certificate.SharedKeys.v29714,
       maskMove567)]⟩,
     ⟨(blockIndex 41), (blockIndex 98), mark41, mark98, template134, [
       (EN.Certificate.SharedKeys.v24764, maskMove208), (EN.Certificate.SharedKeys.v29716,
       maskMove567)]⟩,
     ⟨(blockIndex 41), (blockIndex 99), mark41, mark99, template135, [
       (EN.Certificate.SharedKeys.v24786, maskMove211), (EN.Certificate.SharedKeys.v29733,
       maskMove570)]⟩,
     ⟨(blockIndex 41), (blockIndex 100), mark41, mark100, template135, [
       (EN.Certificate.SharedKeys.v24787, maskMove211), (EN.Certificate.SharedKeys.v29734,
       maskMove570)]⟩,
     ⟨(blockIndex 41), (blockIndex 101), mark41, mark101, template135, [
       (EN.Certificate.SharedKeys.v24788, maskMove211), (EN.Certificate.SharedKeys.v29735,
       maskMove570)]⟩] (by checked_rfl)

end Representatives1344

namespace Representatives1376


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 102), mark41, mark102, template135, [
      (EN.Certificate.SharedKeys.v24760, maskMove211), (EN.Certificate.SharedKeys.v29712,
      maskMove570)]⟩,
     ⟨(blockIndex 41), (blockIndex 103), mark41, mark103, template135, [
       (EN.Certificate.SharedKeys.v24768, maskMove211), (EN.Certificate.SharedKeys.v29720,
       maskMove570)]⟩,
     ⟨(blockIndex 41), (blockIndex 104), mark41, mark104, template135, [
       (EN.Certificate.SharedKeys.v24781, maskMove211), (EN.Certificate.SharedKeys.v29727,
       maskMove570)]⟩,
     ⟨(blockIndex 41), (blockIndex 105), mark41, mark105, template135, [
       (EN.Certificate.SharedKeys.v24775, maskMove211), (EN.Certificate.SharedKeys.v29703,
       maskMove570)]⟩,
     ⟨(blockIndex 41), (blockIndex 106), mark41, mark106, template135, [
       (EN.Certificate.SharedKeys.v24790, maskMove211), (EN.Certificate.SharedKeys.v29737,
       maskMove570)]⟩,
     ⟨(blockIndex 41), (blockIndex 107), mark41, mark107, template136, [
       (EN.Certificate.SharedKeys.v25310, maskMove214), (EN.Certificate.SharedKeys.v29915,
       maskMove573)]⟩,
     ⟨(blockIndex 41), (blockIndex 108), mark41, mark108, template136, [
       (EN.Certificate.SharedKeys.v25311, maskMove214), (EN.Certificate.SharedKeys.v29916,
       maskMove573)]⟩,
     ⟨(blockIndex 41), (blockIndex 109), mark41, mark109, template136, [
       (EN.Certificate.SharedKeys.v25312, maskMove214), (EN.Certificate.SharedKeys.v29917,
       maskMove573)]⟩,
     ⟨(blockIndex 41), (blockIndex 110), mark41, mark110, template136, [
       (EN.Certificate.SharedKeys.v25311, maskMove215), (EN.Certificate.SharedKeys.v29905,
       maskMove573)]⟩,
     ⟨(blockIndex 41), (blockIndex 111), mark41, mark111, template136, [
       (EN.Certificate.SharedKeys.v25313, maskMove214), (EN.Certificate.SharedKeys.v29918,
       maskMove573)]⟩,
     ⟨(blockIndex 41), (blockIndex 112), mark41, mark112, template136, [
       (EN.Certificate.SharedKeys.v25314, maskMove214), (EN.Certificate.SharedKeys.v29919,
       maskMove573)]⟩,
     ⟨(blockIndex 41), (blockIndex 113), mark41, mark113, template136, [
       (EN.Certificate.SharedKeys.v25315, maskMove214), (EN.Certificate.SharedKeys.v29920,
       maskMove573)]⟩,
     ⟨(blockIndex 41), (blockIndex 114), mark41, mark114, template136, [
       (EN.Certificate.SharedKeys.v25314, maskMove215), (EN.Certificate.SharedKeys.v29909,
       maskMove574)]⟩,
     ⟨(blockIndex 41), (blockIndex 115), mark41, mark115, template136, [
       (EN.Certificate.SharedKeys.v25317, maskMove214), (EN.Certificate.SharedKeys.v29922,
       maskMove573)]⟩,
     ⟨(blockIndex 41), (blockIndex 116), mark41, mark116, template137, [
       (EN.Certificate.SharedKeys.v19198, maskMove244), (EN.Certificate.SharedKeys.v33085,
       maskMove604)]⟩,
     ⟨(blockIndex 41), (blockIndex 117), mark41, mark117, template137, [
       (EN.Certificate.SharedKeys.v19202, maskMove244), (EN.Certificate.SharedKeys.v33086,
       maskMove604)]⟩,
     ⟨(blockIndex 41), (blockIndex 118), mark41, mark118, template137, [
       (EN.Certificate.SharedKeys.v19205, maskMove244), (EN.Certificate.SharedKeys.v33087,
       maskMove604)]⟩,
     ⟨(blockIndex 41), (blockIndex 119), mark41, mark119, template137, [
       (EN.Certificate.SharedKeys.v19199, maskMove244), (EN.Certificate.SharedKeys.v33088,
       maskMove604)]⟩,
     ⟨(blockIndex 41), (blockIndex 120), mark41, mark120, template137, [
       (EN.Certificate.SharedKeys.v19203, maskMove244), (EN.Certificate.SharedKeys.v33089,
       maskMove604)]⟩,
     ⟨(blockIndex 41), (blockIndex 121), mark41, mark121, template137, [
       (EN.Certificate.SharedKeys.v19206, maskMove244), (EN.Certificate.SharedKeys.v33090,
       maskMove604)]⟩,
     ⟨(blockIndex 41), (blockIndex 122), mark41, mark122, template137, [
       (EN.Certificate.SharedKeys.v19200, maskMove244), (EN.Certificate.SharedKeys.v33091,
       maskMove604)]⟩,
     ⟨(blockIndex 41), (blockIndex 123), mark41, mark123, template137, [
       (EN.Certificate.SharedKeys.v19204, maskMove244), (EN.Certificate.SharedKeys.v33093,
       maskMove604)]⟩,
     ⟨(blockIndex 41), (blockIndex 124), mark41, mark124, template138, [
       (EN.Certificate.SharedKeys.v26106, maskMove248), (EN.Certificate.SharedKeys.v33172,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 125), mark41, mark125, template138, [
       (EN.Certificate.SharedKeys.v26110, maskMove248), (EN.Certificate.SharedKeys.v33173,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 126), mark41, mark126, template138, [
       (EN.Certificate.SharedKeys.v26111, maskMove248), (EN.Certificate.SharedKeys.v33174,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 127), mark41, mark127, template138, [
       (EN.Certificate.SharedKeys.v26112, maskMove248), (EN.Certificate.SharedKeys.v33162,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 128), mark41, mark128, template138, [
       (EN.Certificate.SharedKeys.v26107, maskMove248), (EN.Certificate.SharedKeys.v33175,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 129), mark41, mark129, template138, [
       (EN.Certificate.SharedKeys.v26113, maskMove248), (EN.Certificate.SharedKeys.v33176,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 130), mark41, mark130, template138, [
       (EN.Certificate.SharedKeys.v26115, maskMove248), (EN.Certificate.SharedKeys.v33177,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 131), mark41, mark131, template138, [
       (EN.Certificate.SharedKeys.v26108, maskMove248), (EN.Certificate.SharedKeys.v33178,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 132), mark41, mark132, template138, [
       (EN.Certificate.SharedKeys.v26114, maskMove248), (EN.Certificate.SharedKeys.v33180,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 133), mark41, mark133, template139, [
       (EN.Certificate.SharedKeys.v26116, maskMove253), (EN.Certificate.SharedKeys.v33199,
       maskMove614)]⟩] (by checked_rfl)

end Representatives1376

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1408


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 134), mark41, mark134, template139, [
      (EN.Certificate.SharedKeys.v26122, maskMove253), (EN.Certificate.SharedKeys.v33200,
      maskMove614)]⟩,
     ⟨(blockIndex 41), (blockIndex 135), mark41, mark135, template139, [
       (EN.Certificate.SharedKeys.v26124, maskMove253), (EN.Certificate.SharedKeys.v33201,
       maskMove614)]⟩,
     ⟨(blockIndex 41), (blockIndex 136), mark41, mark136, template139, [
       (EN.Certificate.SharedKeys.v26107, maskMove253), (EN.Certificate.SharedKeys.v33175,
       maskMove614)]⟩,
     ⟨(blockIndex 41), (blockIndex 137), mark41, mark137, template139, [
       (EN.Certificate.SharedKeys.v26119, maskMove253), (EN.Certificate.SharedKeys.v33184,
       maskMove614)]⟩,
     ⟨(blockIndex 41), (blockIndex 138), mark41, mark138, template139, [
       (EN.Certificate.SharedKeys.v26120, maskMove253), (EN.Certificate.SharedKeys.v33192,
       maskMove614)]⟩,
     ⟨(blockIndex 41), (blockIndex 139), mark41, mark139, template139, [
       (EN.Certificate.SharedKeys.v26121, maskMove253), (EN.Certificate.SharedKeys.v33165,
       maskMove614)]⟩,
     ⟨(blockIndex 41), (blockIndex 140), mark41, mark140, template139, [
       (EN.Certificate.SharedKeys.v26117, maskMove253), (EN.Certificate.SharedKeys.v33202,
       maskMove614)]⟩,
     ⟨(blockIndex 41), (blockIndex 141), mark41, mark141, template139, [
       (EN.Certificate.SharedKeys.v26123, maskMove253), (EN.Certificate.SharedKeys.v33204,
       maskMove614)]⟩,
     ⟨(blockIndex 41), (blockIndex 142), mark41, mark142, template140, [
       (EN.Certificate.SharedKeys.v28919, maskMove255), (EN.Certificate.SharedKeys.v33843,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 143), mark41, mark143, template140, [
       (EN.Certificate.SharedKeys.v28921, maskMove255), (EN.Certificate.SharedKeys.v33844,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 144), mark41, mark144, template140, [
       (EN.Certificate.SharedKeys.v28922, maskMove255), (EN.Certificate.SharedKeys.v33845,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 145), mark41, mark145, template140, [
       (EN.Certificate.SharedKeys.v28920, maskMove255), (EN.Certificate.SharedKeys.v33832,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 146), mark41, mark146, template140, [
       (EN.Certificate.SharedKeys.v28923, maskMove255), (EN.Certificate.SharedKeys.v33846,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 147), mark41, mark147, template140, [
       (EN.Certificate.SharedKeys.v28925, maskMove255), (EN.Certificate.SharedKeys.v33847,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 148), mark41, mark148, template140, [
       (EN.Certificate.SharedKeys.v28926, maskMove255), (EN.Certificate.SharedKeys.v33848,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 149), mark41, mark149, template140, [
       (EN.Certificate.SharedKeys.v28924, maskMove255), (EN.Certificate.SharedKeys.v33836,
       maskMove617)]⟩,
     ⟨(blockIndex 41), (blockIndex 150), mark41, mark150, template140, [
       (EN.Certificate.SharedKeys.v28927, maskMove255), (EN.Certificate.SharedKeys.v33849,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 151), mark41, mark151, template140, [
       (EN.Certificate.SharedKeys.v28929, maskMove255), (EN.Certificate.SharedKeys.v33851,
       maskMove616)]⟩,
     ⟨(blockIndex 41), (blockIndex 226), mark41, mark226, template141, [
       (EN.Certificate.SharedKeys.v20806, maskMove346), (EN.Certificate.SharedKeys.v35676,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 227), mark41, mark227, template141, [
       (EN.Certificate.SharedKeys.v20809, maskMove346), (EN.Certificate.SharedKeys.v35679,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 229), mark41, mark229, template141, [
       (EN.Certificate.SharedKeys.v20807, maskMove346), (EN.Certificate.SharedKeys.v35677,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 230), mark41, mark230, template141, [
       (EN.Certificate.SharedKeys.v20810, maskMove346), (EN.Certificate.SharedKeys.v35680,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 232), mark41, mark232, template141, [
       (EN.Certificate.SharedKeys.v20811, maskMove346), (EN.Certificate.SharedKeys.v35678,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 234), mark41, mark234, template142, [
       (EN.Certificate.SharedKeys.v30485, maskMove350), (EN.Certificate.SharedKeys.v35708,
       maskMove711)]⟩,
     ⟨(blockIndex 41), (blockIndex 235), mark41, mark235, template142, [
       (EN.Certificate.SharedKeys.v30488, maskMove350), (EN.Certificate.SharedKeys.v35709,
       maskMove711)]⟩,
     ⟨(blockIndex 41), (blockIndex 237), mark41, mark237, template142, [
       (EN.Certificate.SharedKeys.v30491, maskMove350), (EN.Certificate.SharedKeys.v35687,
       maskMove711)]⟩,
     ⟨(blockIndex 41), (blockIndex 238), mark41, mark238, template142, [
       (EN.Certificate.SharedKeys.v30486, maskMove350), (EN.Certificate.SharedKeys.v35710,
       maskMove711)]⟩,
     ⟨(blockIndex 41), (blockIndex 239), mark41, mark239, template142, [
       (EN.Certificate.SharedKeys.v30490, maskMove350), (EN.Certificate.SharedKeys.v35711,
       maskMove711)]⟩,
     ⟨(blockIndex 41), (blockIndex 241), mark41, mark241, template142, [
       (EN.Certificate.SharedKeys.v30489, maskMove350), (EN.Certificate.SharedKeys.v35701,
       maskMove711)]⟩,
     ⟨(blockIndex 41), (blockIndex 243), mark41, mark243, template143, [
       (EN.Certificate.SharedKeys.v30492, maskMove358), (EN.Certificate.SharedKeys.v35719,
       maskMove718)]⟩,
     ⟨(blockIndex 41), (blockIndex 244), mark41, mark244, template143, [
       (EN.Certificate.SharedKeys.v30496, maskMove358), (EN.Certificate.SharedKeys.v35720,
       maskMove718)]⟩,
     ⟨(blockIndex 41), (blockIndex 246), mark41, mark246, template143, [
       (EN.Certificate.SharedKeys.v30486, maskMove358), (EN.Certificate.SharedKeys.v35710,
       maskMove718)]⟩] (by checked_rfl)

end Representatives1408

namespace Representatives1440


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 247), mark41, mark247, template143, [
      (EN.Certificate.SharedKeys.v30494, maskMove358), (EN.Certificate.SharedKeys.v35715,
      maskMove718)]⟩,
     ⟨(blockIndex 41), (blockIndex 249), mark41, mark249, template143, [
       (EN.Certificate.SharedKeys.v30497, maskMove358), (EN.Certificate.SharedKeys.v35689,
       maskMove718)]⟩,
     ⟨(blockIndex 41), (blockIndex 250), mark41, mark250, template143, [
       (EN.Certificate.SharedKeys.v30495, maskMove358), (EN.Certificate.SharedKeys.v35704,
       maskMove718)]⟩,
     ⟨(blockIndex 41), (blockIndex 252), mark41, mark252, template144, [
       (EN.Certificate.SharedKeys.v35146, maskMove362), (EN.Certificate.SharedKeys.v35746,
       maskMove723)]⟩,
     ⟨(blockIndex 41), (blockIndex 253), mark41, mark253, template144, [
       (EN.Certificate.SharedKeys.v35147, maskMove362), (EN.Certificate.SharedKeys.v35747,
       maskMove723)]⟩,
     ⟨(blockIndex 41), (blockIndex 255), mark41, mark255, template144, [
       (EN.Certificate.SharedKeys.v35139, maskMove362), (EN.Certificate.SharedKeys.v35730,
       maskMove723)]⟩,
     ⟨(blockIndex 41), (blockIndex 256), mark41, mark256, template144, [
       (EN.Certificate.SharedKeys.v35148, maskMove362), (EN.Certificate.SharedKeys.v35748,
       maskMove723)]⟩,
     ⟨(blockIndex 41), (blockIndex 257), mark41, mark257, template144, [
       (EN.Certificate.SharedKeys.v35149, maskMove362), (EN.Certificate.SharedKeys.v35749,
       maskMove723)]⟩,
     ⟨(blockIndex 41), (blockIndex 259), mark41, mark259, template144, [
       (EN.Certificate.SharedKeys.v35142, maskMove363), (EN.Certificate.SharedKeys.v35732,
       maskMove725)]⟩,
     ⟨(blockIndex 41), (blockIndex 260), mark41, mark260, template144, [
       (EN.Certificate.SharedKeys.v35150, maskMove362), (EN.Certificate.SharedKeys.v35742,
       maskMove723)]⟩,
     ⟨(blockIndex 41), (blockIndex 262), mark41, mark262, template145, [
       (EN.Certificate.SharedKeys.v20882, maskMove390), (EN.Certificate.SharedKeys.v35766,
       maskMove767)]⟩,
     ⟨(blockIndex 41), (blockIndex 263), mark41, mark263, template145, [
       (EN.Certificate.SharedKeys.v20885, maskMove390), (EN.Certificate.SharedKeys.v35769,
       maskMove767)]⟩,
     ⟨(blockIndex 41), (blockIndex 265), mark41, mark265, template145, [
       (EN.Certificate.SharedKeys.v20883, maskMove390), (EN.Certificate.SharedKeys.v35767,
       maskMove767)]⟩,
     ⟨(blockIndex 41), (blockIndex 266), mark41, mark266, template145, [
       (EN.Certificate.SharedKeys.v20886, maskMove390), (EN.Certificate.SharedKeys.v35770,
       maskMove767)]⟩,
     ⟨(blockIndex 41), (blockIndex 268), mark41, mark268, template145, [
       (EN.Certificate.SharedKeys.v20883, maskMove391), (EN.Certificate.SharedKeys.v35759,
       maskMove767)]⟩,
     ⟨(blockIndex 41), (blockIndex 269), mark41, mark269, template145, [
       (EN.Certificate.SharedKeys.v20886, maskMove391), (EN.Certificate.SharedKeys.v35768,
       maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 271), mark41, mark271, template146, [
       (EN.Certificate.SharedKeys.v30631, maskMove399), (EN.Certificate.SharedKeys.v35807,
       maskMove773)]⟩,
     ⟨(blockIndex 41), (blockIndex 272), mark41, mark272, template146, [
       (EN.Certificate.SharedKeys.v30635, maskMove399), (EN.Certificate.SharedKeys.v35808,
       maskMove773)]⟩,
     ⟨(blockIndex 41), (blockIndex 274), mark41, mark274, template146, [
       (EN.Certificate.SharedKeys.v30638, maskMove399), (EN.Certificate.SharedKeys.v35778,
       maskMove773)]⟩,
     ⟨(blockIndex 41), (blockIndex 275), mark41, mark275, template146, [
       (EN.Certificate.SharedKeys.v30633, maskMove399), (EN.Certificate.SharedKeys.v35809,
       maskMove773)]⟩,
     ⟨(blockIndex 41), (blockIndex 276), mark41, mark276, template146, [
       (EN.Certificate.SharedKeys.v30637, maskMove399), (EN.Certificate.SharedKeys.v35810,
       maskMove773)]⟩,
     ⟨(blockIndex 41), (blockIndex 278), mark41, mark278, template146, [
       (EN.Certificate.SharedKeys.v30632, maskMove399), (EN.Certificate.SharedKeys.v35786,
       maskMove773)]⟩,
     ⟨(blockIndex 41), (blockIndex 279), mark41, mark279, template146, [
       (EN.Certificate.SharedKeys.v30636, maskMove399), (EN.Certificate.SharedKeys.v35800,
       maskMove773)]⟩,
     ⟨(blockIndex 41), (blockIndex 281), mark41, mark281, template147, [
       (EN.Certificate.SharedKeys.v30639, maskMove406), (EN.Certificate.SharedKeys.v35818,
       maskMove788)]⟩,
     ⟨(blockIndex 41), (blockIndex 282), mark41, mark282, template147, [
       (EN.Certificate.SharedKeys.v30642, maskMove406), (EN.Certificate.SharedKeys.v35819,
       maskMove788)]⟩,
     ⟨(blockIndex 41), (blockIndex 284), mark41, mark284, template147, [
       (EN.Certificate.SharedKeys.v30633, maskMove406), (EN.Certificate.SharedKeys.v35809,
       maskMove788)]⟩,
     ⟨(blockIndex 41), (blockIndex 285), mark41, mark285, template147, [
       (EN.Certificate.SharedKeys.v30641, maskMove406), (EN.Certificate.SharedKeys.v35814,
       maskMove788)]⟩,
     ⟨(blockIndex 41), (blockIndex 287), mark41, mark287, template147, [
       (EN.Certificate.SharedKeys.v30643, maskMove406), (EN.Certificate.SharedKeys.v35780,
       maskMove788)]⟩,
     ⟨(blockIndex 41), (blockIndex 288), mark41, mark288, template147, [
       (EN.Certificate.SharedKeys.v30633, maskMove408), (EN.Certificate.SharedKeys.v35788,
       maskMove788)]⟩,
     ⟨(blockIndex 41), (blockIndex 289), mark41, mark289, template147, [
       (EN.Certificate.SharedKeys.v30641, maskMove408), (EN.Certificate.SharedKeys.v35803,
       maskMove788)]⟩,
     ⟨(blockIndex 41), (blockIndex 291), mark41, mark291, template148, [
       (EN.Certificate.SharedKeys.v35660, maskMove413), (EN.Certificate.SharedKeys.v35852,
       maskMove792)]⟩,
     ⟨(blockIndex 41), (blockIndex 292), mark41, mark292, template148, [
       (EN.Certificate.SharedKeys.v35661, maskMove413), (EN.Certificate.SharedKeys.v35853,
       maskMove792)]⟩] (by checked_rfl)

end Representatives1440

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1472


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 294), mark41, mark294, template148, [
      (EN.Certificate.SharedKeys.v35644, maskMove413), (EN.Certificate.SharedKeys.v35830,
      maskMove792)]⟩,
     ⟨(blockIndex 41), (blockIndex 295), mark41, mark295, template148, [
       (EN.Certificate.SharedKeys.v35662, maskMove413), (EN.Certificate.SharedKeys.v35854,
       maskMove792)]⟩,
     ⟨(blockIndex 41), (blockIndex 296), mark41, mark296, template148, [
       (EN.Certificate.SharedKeys.v35663, maskMove413), (EN.Certificate.SharedKeys.v35855,
       maskMove792)]⟩,
     ⟨(blockIndex 41), (blockIndex 298), mark41, mark298, template148, [
       (EN.Certificate.SharedKeys.v35646, maskMove415), (EN.Certificate.SharedKeys.v35832,
       maskMove794)]⟩,
     ⟨(blockIndex 41), (blockIndex 299), mark41, mark299, template148, [
       (EN.Certificate.SharedKeys.v35651, maskMove413), (EN.Certificate.SharedKeys.v35838,
       maskMove792)]⟩,
     ⟨(blockIndex 41), (blockIndex 300), mark41, mark300, template148, [
       (EN.Certificate.SharedKeys.v35656, maskMove413), (EN.Certificate.SharedKeys.v35848,
       maskMove792)]⟩,
     ⟨(blockIndex 42), (blockIndex 42), mark42, mark42, template105, [
       (EN.Certificate.SharedKeys.v01696, maskMove4)]⟩,
     ⟨(blockIndex 42), (blockIndex 43), mark42, mark43, template106, [
       (EN.Certificate.SharedKeys.v07442, maskMove29)]⟩,
     ⟨(blockIndex 42), (blockIndex 44), mark42, mark44, template105, [
       (EN.Certificate.SharedKeys.v01712, maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 45), mark42, mark45, template106, [
       (EN.Certificate.SharedKeys.v07448, maskMove29)]⟩,
     ⟨(blockIndex 42), (blockIndex 48), mark42, mark48, template105, [
       (EN.Certificate.SharedKeys.v01728, maskMove4)]⟩,
     ⟨(blockIndex 42), (blockIndex 49), mark42, mark49, template106, [
       (EN.Certificate.SharedKeys.v07455, maskMove29)]⟩,
     ⟨(blockIndex 42), (blockIndex 50), mark42, mark50, template105, [
       (EN.Certificate.SharedKeys.v01740, maskMove4)]⟩,
     ⟨(blockIndex 42), (blockIndex 51), mark42, mark51, template106, [
       (EN.Certificate.SharedKeys.v07460, maskMove29)]⟩,
     ⟨(blockIndex 42), (blockIndex 52), mark42, mark52, template106, [
       (EN.Certificate.SharedKeys.v07466, maskMove29)]⟩,
     ⟨(blockIndex 42), (blockIndex 53), mark42, mark53, template107, [
       (EN.Certificate.SharedKeys.v07727, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 54), mark42, mark54, template107, [
       (EN.Certificate.SharedKeys.v07785, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 55), mark42, mark55, template107, [
       (EN.Certificate.SharedKeys.v07791, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 56), mark42, mark56, template107, [
       (EN.Certificate.SharedKeys.v07759, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 57), mark42, mark57, template107, [
       (EN.Certificate.SharedKeys.v07798, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 58), mark42, mark58, template107, [
       (EN.Certificate.SharedKeys.v07805, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 59), mark42, mark59, template107, [
       (EN.Certificate.SharedKeys.v07812, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 60), mark42, mark60, template107, [
       (EN.Certificate.SharedKeys.v07819, maskMove32)]⟩,
     ⟨(blockIndex 42), (blockIndex 61), mark42, mark61, template108, [
       (EN.Certificate.SharedKeys.v07832, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 62), mark42, mark62, template108, [
       (EN.Certificate.SharedKeys.v07845, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 63), mark42, mark63, template108, [
       (EN.Certificate.SharedKeys.v07851, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 64), mark42, mark64, template108, [
       (EN.Certificate.SharedKeys.v07740, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 65), mark42, mark65, template108, [
       (EN.Certificate.SharedKeys.v07805, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 66), mark42, mark66, template108, [
       (EN.Certificate.SharedKeys.v07812, maskMove34)]⟩,
     ⟨(blockIndex 42), (blockIndex 67), mark42, mark67, template108, [
       (EN.Certificate.SharedKeys.v07772, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 68), mark42, mark68, template108, [
       (EN.Certificate.SharedKeys.v07858, maskMove33)]⟩,
     ⟨(blockIndex 42), (blockIndex 69), mark42, mark69, template109, [
       (EN.Certificate.SharedKeys.v08082, maskMove35)]⟩] (by checked_rfl)

end Representatives1472

namespace Representatives1504


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 70), mark42, mark70, template109, [
      (EN.Certificate.SharedKeys.v08110, maskMove36)]⟩,
     ⟨(blockIndex 42), (blockIndex 71), mark42, mark71, template109, [
       (EN.Certificate.SharedKeys.v08115, maskMove36)]⟩,
     ⟨(blockIndex 42), (blockIndex 72), mark42, mark72, template109, [
       (EN.Certificate.SharedKeys.v08081, maskMove36)]⟩,
     ⟨(blockIndex 42), (blockIndex 73), mark42, mark73, template109, [
       (EN.Certificate.SharedKeys.v08098, maskMove37)]⟩,
     ⟨(blockIndex 42), (blockIndex 74), mark42, mark74, template109, [
       (EN.Certificate.SharedKeys.v08121, maskMove36)]⟩,
     ⟨(blockIndex 42), (blockIndex 75), mark42, mark75, template109, [
       (EN.Certificate.SharedKeys.v08125, maskMove36)]⟩,
     ⟨(blockIndex 42), (blockIndex 76), mark42, mark76, template109, [
       (EN.Certificate.SharedKeys.v08097, maskMove38)]⟩,
     ⟨(blockIndex 42), (blockIndex 77), mark42, mark77, template109, [
       (EN.Certificate.SharedKeys.v08130, maskMove36)]⟩,
     ⟨(blockIndex 42), (blockIndex 78), mark42, mark78, template110, [
       (EN.Certificate.SharedKeys.v01716, maskMove0)]⟩,
     ⟨(blockIndex 42), (blockIndex 79), mark42, mark79, template111, [
       (EN.Certificate.SharedKeys.v07415, maskMove39)]⟩,
     ⟨(blockIndex 42), (blockIndex 82), mark42, mark82, template110, [
       (EN.Certificate.SharedKeys.v01714, maskMove5)]⟩,
     ⟨(blockIndex 42), (blockIndex 83), mark42, mark83, template111, [
       (EN.Certificate.SharedKeys.v07414, maskMove40)]⟩,
     ⟨(blockIndex 42), (blockIndex 84), mark42, mark84, template110, [
       (EN.Certificate.SharedKeys.v01744, maskMove2)]⟩,
     ⟨(blockIndex 42), (blockIndex 85), mark42, mark85, template111, [
       (EN.Certificate.SharedKeys.v07427, maskMove39)]⟩,
     ⟨(blockIndex 42), (blockIndex 88), mark42, mark88, template110, [
       (EN.Certificate.SharedKeys.v01742, maskMove10)]⟩,
     ⟨(blockIndex 42), (blockIndex 89), mark42, mark89, template111, [
       (EN.Certificate.SharedKeys.v07426, maskMove40)]⟩,
     ⟨(blockIndex 42), (blockIndex 90), mark42, mark90, template111, [
       (EN.Certificate.SharedKeys.v07433, maskMove40)]⟩,
     ⟨(blockIndex 42), (blockIndex 91), mark42, mark91, template112, [
       (EN.Certificate.SharedKeys.v07725, maskMove43)]⟩,
     ⟨(blockIndex 42), (blockIndex 92), mark42, mark92, template112, [
       (EN.Certificate.SharedKeys.v07712, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 93), mark42, mark93, template112, [
       (EN.Certificate.SharedKeys.v07724, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 94), mark42, mark94, template112, [
       (EN.Certificate.SharedKeys.v07718, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 95), mark42, mark95, template112, [
       (EN.Certificate.SharedKeys.v07738, maskMove43)]⟩,
     ⟨(blockIndex 42), (blockIndex 96), mark42, mark96, template112, [
       (EN.Certificate.SharedKeys.v07731, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 97), mark42, mark97, template112, [
       (EN.Certificate.SharedKeys.v07737, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 98), mark42, mark98, template112, [
       (EN.Certificate.SharedKeys.v07744, maskMove44)]⟩,
     ⟨(blockIndex 42), (blockIndex 99), mark42, mark99, template113, [
       (EN.Certificate.SharedKeys.v07830, maskMove45)]⟩,
     ⟨(blockIndex 42), (blockIndex 100), mark42, mark100, template113, [
       (EN.Certificate.SharedKeys.v07823, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 101), mark42, mark101, template113, [
       (EN.Certificate.SharedKeys.v07829, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 102), mark42, mark102, template113, [
       (EN.Certificate.SharedKeys.v07796, maskMove45)]⟩,
     ⟨(blockIndex 42), (blockIndex 103), mark42, mark103, template113, [
       (EN.Certificate.SharedKeys.v07731, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 104), mark42, mark104, template113, [
       (EN.Certificate.SharedKeys.v07795, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 105), mark42, mark105, template113, [
       (EN.Certificate.SharedKeys.v07763, maskMove46)]⟩] (by checked_rfl)

end Representatives1504

end EN.Certificate.ReplayFlagActions.Block333
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock333.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1536


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 106), mark42, mark106, template113, [
      (EN.Certificate.SharedKeys.v07836, maskMove46)]⟩,
     ⟨(blockIndex 42), (blockIndex 107), mark42, mark107, template114, [
       (EN.Certificate.SharedKeys.v08080, maskMove47)]⟩,
     ⟨(blockIndex 42), (blockIndex 108), mark42, mark108, template114, [
       (EN.Certificate.SharedKeys.v08068, maskMove49)]⟩,
     ⟨(blockIndex 42), (blockIndex 109), mark42, mark109, template114, [
       (EN.Certificate.SharedKeys.v08079, maskMove49)]⟩,
     ⟨(blockIndex 42), (blockIndex 110), mark42, mark110, template114, [
       (EN.Certificate.SharedKeys.v08074, maskMove49)]⟩,
     ⟨(blockIndex 42), (blockIndex 111), mark42, mark111, template114, [
       (EN.Certificate.SharedKeys.v08096, maskMove47)]⟩,
     ⟨(blockIndex 42), (blockIndex 112), mark42, mark112, template114, [
       (EN.Certificate.SharedKeys.v08086, maskMove49)]⟩,
     ⟨(blockIndex 42), (blockIndex 113), mark42, mark113, template114, [
       (EN.Certificate.SharedKeys.v08095, maskMove49)]⟩,
     ⟨(blockIndex 42), (blockIndex 114), mark42, mark114, template114, [
       (EN.Certificate.SharedKeys.v08091, maskMove49)]⟩,
     ⟨(blockIndex 42), (blockIndex 115), mark42, mark115, template114, [
       (EN.Certificate.SharedKeys.v08102, maskMove49)]⟩,
     ⟨(blockIndex 42), (blockIndex 116), mark42, mark116, template115, [
       (EN.Certificate.SharedKeys.v10935, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 117), mark42, mark117, template115, [
       (EN.Certificate.SharedKeys.v10931, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 118), mark42, mark118, template115, [
       (EN.Certificate.SharedKeys.v10941, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 119), mark42, mark119, template115, [
       (EN.Certificate.SharedKeys.v10948, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 120), mark42, mark120, template115, [
       (EN.Certificate.SharedKeys.v10937, maskMove58)]⟩,
     ⟨(blockIndex 42), (blockIndex 121), mark42, mark121, template115, [
       (EN.Certificate.SharedKeys.v10951, maskMove54)]⟩,
     ⟨(blockIndex 42), (blockIndex 122), mark42, mark122, template115, [
       (EN.Certificate.SharedKeys.v10954, maskMove58)]⟩,
     ⟨(blockIndex 42), (blockIndex 123), mark42, mark123, template115, [
       (EN.Certificate.SharedKeys.v10944, maskMove58)]⟩,
     ⟨(blockIndex 42), (blockIndex 124), mark42, mark124, template116, [
       (EN.Certificate.SharedKeys.v11124, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 125), mark42, mark125, template116, [
       (EN.Certificate.SharedKeys.v11117, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 126), mark42, mark126, template116, [
       (EN.Certificate.SharedKeys.v11130, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 127), mark42, mark127, template116, [
       (EN.Certificate.SharedKeys.v11084, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 128), mark42, mark128, template116, [
       (EN.Certificate.SharedKeys.v11144, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 129), mark42, mark129, template116, [
       (EN.Certificate.SharedKeys.v11137, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 130), mark42, mark130, template116, [
       (EN.Certificate.SharedKeys.v11151, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 131), mark42, mark131, template116, [
       (EN.Certificate.SharedKeys.v11165, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 132), mark42, mark132, template116, [
       (EN.Certificate.SharedKeys.v11158, maskMove62)]⟩,
     ⟨(blockIndex 42), (blockIndex 133), mark42, mark133, template117, [
       (EN.Certificate.SharedKeys.v11205, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 134), mark42, mark134, template117, [
       (EN.Certificate.SharedKeys.v11198, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 135), mark42, mark135, template117, [
       (EN.Certificate.SharedKeys.v11211, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 136), mark42, mark136, template117, [
       (EN.Certificate.SharedKeys.v11145, maskMove63)]⟩,
     ⟨(blockIndex 42), (blockIndex 137), mark42, mark137, template117, [
       (EN.Certificate.SharedKeys.v11137, maskMove64)]⟩] (by checked_rfl)

end Representatives1536

namespace Representatives1568


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 138), mark42, mark138, template117, [
      (EN.Certificate.SharedKeys.v11178, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 139), mark42, mark139, template117, [
       (EN.Certificate.SharedKeys.v11097, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 140), mark42, mark140, template117, [
       (EN.Certificate.SharedKeys.v11225, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 141), mark42, mark141, template117, [
       (EN.Certificate.SharedKeys.v11218, maskMove64)]⟩,
     ⟨(blockIndex 42), (blockIndex 142), mark42, mark142, template118, [
       (EN.Certificate.SharedKeys.v11534, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 143), mark42, mark143, template118, [
       (EN.Certificate.SharedKeys.v11527, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 144), mark42, mark144, template118, [
       (EN.Certificate.SharedKeys.v11540, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 145), mark42, mark145, template118, [
       (EN.Certificate.SharedKeys.v11489, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 146), mark42, mark146, template118, [
       (EN.Certificate.SharedKeys.v11553, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 147), mark42, mark147, template118, [
       (EN.Certificate.SharedKeys.v11547, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 148), mark42, mark148, template118, [
       (EN.Certificate.SharedKeys.v11558, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 149), mark42, mark149, template118, [
       (EN.Certificate.SharedKeys.v11507, maskMove68)]⟩,
     ⟨(blockIndex 42), (blockIndex 150), mark42, mark150, template118, [
       (EN.Certificate.SharedKeys.v11572, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 151), mark42, mark151, template118, [
       (EN.Certificate.SharedKeys.v11565, maskMove66)]⟩,
     ⟨(blockIndex 42), (blockIndex 153), mark42, mark153, template149, [
       (EN.Certificate.SharedKeys.v07446, maskMove69)]⟩,
     ⟨(blockIndex 42), (blockIndex 154), mark42, mark154, template150, [
       (EN.Certificate.SharedKeys.v01697, maskMove2)]⟩,
     ⟨(blockIndex 42), (blockIndex 155), mark42, mark155, template149, [
       (EN.Certificate.SharedKeys.v07439, maskMove69)]⟩,
     ⟨(blockIndex 42), (blockIndex 159), mark42, mark159, template149, [
       (EN.Certificate.SharedKeys.v07458, maskMove69)]⟩,
     ⟨(blockIndex 42), (blockIndex 160), mark42, mark160, template150, [
       (EN.Certificate.SharedKeys.v01729, maskMove2)]⟩,
     ⟨(blockIndex 42), (blockIndex 161), mark42, mark161, template149, [
       (EN.Certificate.SharedKeys.v07452, maskMove69)]⟩,
     ⟨(blockIndex 42), (blockIndex 164), mark42, mark164, template149, [
       (EN.Certificate.SharedKeys.v07463, maskMove69)]⟩,
     ⟨(blockIndex 42), (blockIndex 165), mark42, mark165, template151, [
       (EN.Certificate.SharedKeys.v07789, maskMove70)]⟩,
     ⟨(blockIndex 42), (blockIndex 166), mark42, mark166, template151, [
       (EN.Certificate.SharedKeys.v07782, maskMove70)]⟩,
     ⟨(blockIndex 42), (blockIndex 167), mark42, mark167, template151, [
       (EN.Certificate.SharedKeys.v07724, maskMove70)]⟩,
     ⟨(blockIndex 42), (blockIndex 168), mark42, mark168, template151, [
       (EN.Certificate.SharedKeys.v07756, maskMove70)]⟩,
     ⟨(blockIndex 42), (blockIndex 169), mark42, mark169, template151, [
       (EN.Certificate.SharedKeys.v07809, maskMove70)]⟩,
     ⟨(blockIndex 42), (blockIndex 170), mark42, mark170, template151, [
       (EN.Certificate.SharedKeys.v07802, maskMove70)]⟩,
     ⟨(blockIndex 42), (blockIndex 171), mark42, mark171, template151, [
       (EN.Certificate.SharedKeys.v07795, maskMove70)]⟩,
     ⟨(blockIndex 42), (blockIndex 172), mark42, mark172, template151, [
       (EN.Certificate.SharedKeys.v07816, maskMove70)]⟩,
     ⟨(blockIndex 42), (blockIndex 173), mark42, mark173, template152, [
       (EN.Certificate.SharedKeys.v07849, maskMove72)]⟩,
     ⟨(blockIndex 42), (blockIndex 174), mark42, mark174, template152, [
       (EN.Certificate.SharedKeys.v07842, maskMove72)]⟩,
     ⟨(blockIndex 42), (blockIndex 175), mark42, mark175, template152, [
       (EN.Certificate.SharedKeys.v07829, maskMove72)]⟩] (by checked_rfl)

end Representatives1568

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1600


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 176), mark42, mark176, template152, [
      (EN.Certificate.SharedKeys.v07810, maskMove71)]⟩,
     ⟨(blockIndex 42), (blockIndex 177), mark42, mark177, template152, [
       (EN.Certificate.SharedKeys.v07802, maskMove72)]⟩,
     ⟨(blockIndex 42), (blockIndex 178), mark42, mark178, template152, [
       (EN.Certificate.SharedKeys.v07737, maskMove72)]⟩,
     ⟨(blockIndex 42), (blockIndex 179), mark42, mark179, template152, [
       (EN.Certificate.SharedKeys.v07769, maskMove72)]⟩,
     ⟨(blockIndex 42), (blockIndex 180), mark42, mark180, template152, [
       (EN.Certificate.SharedKeys.v07855, maskMove72)]⟩,
     ⟨(blockIndex 42), (blockIndex 181), mark42, mark181, template153, [
       (EN.Certificate.SharedKeys.v08114, maskMove73)]⟩,
     ⟨(blockIndex 42), (blockIndex 182), mark42, mark182, template153, [
       (EN.Certificate.SharedKeys.v08108, maskMove73)]⟩,
     ⟨(blockIndex 42), (blockIndex 183), mark42, mark183, template153, [
       (EN.Certificate.SharedKeys.v08079, maskMove73)]⟩,
     ⟨(blockIndex 42), (blockIndex 184), mark42, mark184, template153, [
       (EN.Certificate.SharedKeys.v08079, maskMove74)]⟩,
     ⟨(blockIndex 42), (blockIndex 185), mark42, mark185, template153, [
       (EN.Certificate.SharedKeys.v08124, maskMove73)]⟩,
     ⟨(blockIndex 42), (blockIndex 186), mark42, mark186, template153, [
       (EN.Certificate.SharedKeys.v08119, maskMove73)]⟩,
     ⟨(blockIndex 42), (blockIndex 187), mark42, mark187, template153, [
       (EN.Certificate.SharedKeys.v08095, maskMove75)]⟩,
     ⟨(blockIndex 42), (blockIndex 188), mark42, mark188, template153, [
       (EN.Certificate.SharedKeys.v08095, maskMove76)]⟩,
     ⟨(blockIndex 42), (blockIndex 189), mark42, mark189, template153, [
       (EN.Certificate.SharedKeys.v08128, maskMove73)]⟩,
     ⟨(blockIndex 42), (blockIndex 190), mark42, mark190, template154, [
       (EN.Certificate.SharedKeys.v10942, maskMove77)]⟩,
     ⟨(blockIndex 42), (blockIndex 191), mark42, mark191, template154, [
       (EN.Certificate.SharedKeys.v10958, maskMove78)]⟩,
     ⟨(blockIndex 42), (blockIndex 192), mark42, mark192, template154, [
       (EN.Certificate.SharedKeys.v10941, maskMove78)]⟩,
     ⟨(blockIndex 42), (blockIndex 193), mark42, mark193, template154, [
       (EN.Certificate.SharedKeys.v10952, maskMove79)]⟩,
     ⟨(blockIndex 42), (blockIndex 194), mark42, mark194, template154, [
       (EN.Certificate.SharedKeys.v10964, maskMove78)]⟩,
     ⟨(blockIndex 42), (blockIndex 195), mark42, mark195, template154, [
       (EN.Certificate.SharedKeys.v10951, maskMove80)]⟩,
     ⟨(blockIndex 42), (blockIndex 196), mark42, mark196, template154, [
       (EN.Certificate.SharedKeys.v10970, maskMove77)]⟩,
     ⟨(blockIndex 42), (blockIndex 197), mark42, mark197, template154, [
       (EN.Certificate.SharedKeys.v10969, maskMove78)]⟩,
     ⟨(blockIndex 42), (blockIndex 198), mark42, mark198, template155, [
       (EN.Certificate.SharedKeys.v11131, maskMove81)]⟩,
     ⟨(blockIndex 42), (blockIndex 199), mark42, mark199, template155, [
       (EN.Certificate.SharedKeys.v11172, maskMove82)]⟩,
     ⟨(blockIndex 42), (blockIndex 200), mark42, mark200, template155, [
       (EN.Certificate.SharedKeys.v11130, maskMove82)]⟩,
     ⟨(blockIndex 42), (blockIndex 201), mark42, mark201, template155, [
       (EN.Certificate.SharedKeys.v11091, maskMove82)]⟩,
     ⟨(blockIndex 42), (blockIndex 202), mark42, mark202, template155, [
       (EN.Certificate.SharedKeys.v11179, maskMove81)]⟩,
     ⟨(blockIndex 42), (blockIndex 203), mark42, mark203, template155, [
       (EN.Certificate.SharedKeys.v11185, maskMove82)]⟩,
     ⟨(blockIndex 42), (blockIndex 204), mark42, mark204, template155, [
       (EN.Certificate.SharedKeys.v11178, maskMove82)]⟩,
     ⟨(blockIndex 42), (blockIndex 205), mark42, mark205, template155, [
       (EN.Certificate.SharedKeys.v11192, maskMove81)]⟩,
     ⟨(blockIndex 42), (blockIndex 206), mark42, mark206, template155, [
       (EN.Certificate.SharedKeys.v11191, maskMove82)]⟩,
     ⟨(blockIndex 42), (blockIndex 207), mark42, mark207, template156, [
       (EN.Certificate.SharedKeys.v11212, maskMove83)]⟩] (by checked_rfl)

end Representatives1600

namespace Representatives1632


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 208), mark42, mark208, template156, [
      (EN.Certificate.SharedKeys.v11232, maskMove84)]⟩,
     ⟨(blockIndex 42), (blockIndex 209), mark42, mark209, template156, [
       (EN.Certificate.SharedKeys.v11211, maskMove84)]⟩,
     ⟨(blockIndex 42), (blockIndex 210), mark42, mark210, template156, [
       (EN.Certificate.SharedKeys.v11152, maskMove83)]⟩,
     ⟨(blockIndex 42), (blockIndex 211), mark42, mark211, template156, [
       (EN.Certificate.SharedKeys.v11185, maskMove84)]⟩,
     ⟨(blockIndex 42), (blockIndex 212), mark42, mark212, template156, [
       (EN.Certificate.SharedKeys.v11151, maskMove84)]⟩,
     ⟨(blockIndex 42), (blockIndex 213), mark42, mark213, template156, [
       (EN.Certificate.SharedKeys.v11104, maskMove84)]⟩,
     ⟨(blockIndex 42), (blockIndex 214), mark42, mark214, template156, [
       (EN.Certificate.SharedKeys.v11239, maskMove83)]⟩,
     ⟨(blockIndex 42), (blockIndex 215), mark42, mark215, template156, [
       (EN.Certificate.SharedKeys.v11238, maskMove84)]⟩,
     ⟨(blockIndex 42), (blockIndex 216), mark42, mark216, template157, [
       (EN.Certificate.SharedKeys.v11541, maskMove85)]⟩,
     ⟨(blockIndex 42), (blockIndex 217), mark42, mark217, template157, [
       (EN.Certificate.SharedKeys.v11579, maskMove86)]⟩,
     ⟨(blockIndex 42), (blockIndex 218), mark42, mark218, template157, [
       (EN.Certificate.SharedKeys.v11540, maskMove86)]⟩,
     ⟨(blockIndex 42), (blockIndex 219), mark42, mark219, template157, [
       (EN.Certificate.SharedKeys.v11496, maskMove86)]⟩,
     ⟨(blockIndex 42), (blockIndex 220), mark42, mark220, template157, [
       (EN.Certificate.SharedKeys.v11559, maskMove87)]⟩,
     ⟨(blockIndex 42), (blockIndex 221), mark42, mark221, template157, [
       (EN.Certificate.SharedKeys.v11585, maskMove86)]⟩,
     ⟨(blockIndex 42), (blockIndex 222), mark42, mark222, template157, [
       (EN.Certificate.SharedKeys.v11558, maskMove88)]⟩,
     ⟨(blockIndex 42), (blockIndex 223), mark42, mark223, template157, [
       (EN.Certificate.SharedKeys.v11514, maskMove88)]⟩,
     ⟨(blockIndex 42), (blockIndex 224), mark42, mark224, template157, [
       (EN.Certificate.SharedKeys.v11591, maskMove85)]⟩,
     ⟨(blockIndex 42), (blockIndex 225), mark42, mark225, template157, [
       (EN.Certificate.SharedKeys.v11590, maskMove86)]⟩,
     ⟨(blockIndex 42), (blockIndex 226), mark42, mark226, template119, [
       (EN.Certificate.SharedKeys.v10940, maskMove89)]⟩,
     ⟨(blockIndex 42), (blockIndex 227), mark42, mark227, template119, [
       (EN.Certificate.SharedKeys.v10930, maskMove89)]⟩,
     ⟨(blockIndex 42), (blockIndex 228), mark42, mark228, template119, [
       (EN.Certificate.SharedKeys.v10934, maskMove89)]⟩,
     ⟨(blockIndex 42), (blockIndex 229), mark42, mark229, template119, [
       (EN.Certificate.SharedKeys.v10950, maskMove89)]⟩,
     ⟨(blockIndex 42), (blockIndex 230), mark42, mark230, template119, [
       (EN.Certificate.SharedKeys.v10936, maskMove91)]⟩,
     ⟨(blockIndex 42), (blockIndex 231), mark42, mark231, template119, [
       (EN.Certificate.SharedKeys.v10947, maskMove89)]⟩,
     ⟨(blockIndex 42), (blockIndex 232), mark42, mark232, template119, [
       (EN.Certificate.SharedKeys.v10943, maskMove91)]⟩,
     ⟨(blockIndex 42), (blockIndex 233), mark42, mark233, template119, [
       (EN.Certificate.SharedKeys.v10953, maskMove91)]⟩,
     ⟨(blockIndex 42), (blockIndex 234), mark42, mark234, template120, [
       (EN.Certificate.SharedKeys.v11129, maskMove93)]⟩,
     ⟨(blockIndex 42), (blockIndex 235), mark42, mark235, template120, [
       (EN.Certificate.SharedKeys.v11116, maskMove93)]⟩,
     ⟨(blockIndex 42), (blockIndex 236), mark42, mark236, template120, [
       (EN.Certificate.SharedKeys.v11123, maskMove93)]⟩,
     ⟨(blockIndex 42), (blockIndex 237), mark42, mark237, template120, [
       (EN.Certificate.SharedKeys.v11083, maskMove93)]⟩,
     ⟨(blockIndex 42), (blockIndex 238), mark42, mark238, template120, [
       (EN.Certificate.SharedKeys.v11150, maskMove93)]⟩,
     ⟨(blockIndex 42), (blockIndex 239), mark42, mark239, template120, [
       (EN.Certificate.SharedKeys.v11136, maskMove93)]⟩] (by checked_rfl)

end Representatives1632

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1664


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 240), mark42, mark240, template120, [
      (EN.Certificate.SharedKeys.v11143, maskMove93)]⟩,
     ⟨(blockIndex 42), (blockIndex 241), mark42, mark241, template120, [
       (EN.Certificate.SharedKeys.v11157, maskMove93)]⟩,
     ⟨(blockIndex 42), (blockIndex 242), mark42, mark242, template120, [
       (EN.Certificate.SharedKeys.v11164, maskMove93)]⟩,
     ⟨(blockIndex 42), (blockIndex 243), mark42, mark243, template121, [
       (EN.Certificate.SharedKeys.v11210, maskMove94)]⟩,
     ⟨(blockIndex 42), (blockIndex 244), mark42, mark244, template121, [
       (EN.Certificate.SharedKeys.v11197, maskMove94)]⟩,
     ⟨(blockIndex 42), (blockIndex 245), mark42, mark245, template121, [
       (EN.Certificate.SharedKeys.v11204, maskMove94)]⟩,
     ⟨(blockIndex 42), (blockIndex 246), mark42, mark246, template121, [
       (EN.Certificate.SharedKeys.v11177, maskMove94)]⟩,
     ⟨(blockIndex 42), (blockIndex 247), mark42, mark247, template121, [
       (EN.Certificate.SharedKeys.v11136, maskMove94)]⟩,
     ⟨(blockIndex 42), (blockIndex 248), mark42, mark248, template121, [
       (EN.Certificate.SharedKeys.v11143, maskMove95)]⟩,
     ⟨(blockIndex 42), (blockIndex 249), mark42, mark249, template121, [
       (EN.Certificate.SharedKeys.v11096, maskMove94)]⟩,
     ⟨(blockIndex 42), (blockIndex 250), mark42, mark250, template121, [
       (EN.Certificate.SharedKeys.v11217, maskMove94)]⟩,
     ⟨(blockIndex 42), (blockIndex 251), mark42, mark251, template121, [
       (EN.Certificate.SharedKeys.v11224, maskMove94)]⟩,
     ⟨(blockIndex 42), (blockIndex 252), mark42, mark252, template122, [
       (EN.Certificate.SharedKeys.v11539, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 253), mark42, mark253, template122, [
       (EN.Certificate.SharedKeys.v11526, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 254), mark42, mark254, template122, [
       (EN.Certificate.SharedKeys.v11533, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 255), mark42, mark255, template122, [
       (EN.Certificate.SharedKeys.v11488, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 256), mark42, mark256, template122, [
       (EN.Certificate.SharedKeys.v11557, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 257), mark42, mark257, template122, [
       (EN.Certificate.SharedKeys.v11546, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 258), mark42, mark258, template122, [
       (EN.Certificate.SharedKeys.v11552, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 259), mark42, mark259, template122, [
       (EN.Certificate.SharedKeys.v11506, maskMove97)]⟩,
     ⟨(blockIndex 42), (blockIndex 260), mark42, mark260, template122, [
       (EN.Certificate.SharedKeys.v11564, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 261), mark42, mark261, template122, [
       (EN.Certificate.SharedKeys.v11571, maskMove96)]⟩,
     ⟨(blockIndex 42), (blockIndex 262), mark42, mark262, template123, [
       (EN.Certificate.SharedKeys.v11766, maskMove99)]⟩,
     ⟨(blockIndex 42), (blockIndex 263), mark42, mark263, template123, [
       (EN.Certificate.SharedKeys.v11762, maskMove102)]⟩,
     ⟨(blockIndex 42), (blockIndex 264), mark42, mark264, template123, [
       (EN.Certificate.SharedKeys.v11765, maskMove102)]⟩,
     ⟨(blockIndex 42), (blockIndex 265), mark42, mark265, template123, [
       (EN.Certificate.SharedKeys.v11771, maskMove99)]⟩,
     ⟨(blockIndex 42), (blockIndex 266), mark42, mark266, template123, [
       (EN.Certificate.SharedKeys.v11767, maskMove107)]⟩,
     ⟨(blockIndex 42), (blockIndex 267), mark42, mark267, template123, [
       (EN.Certificate.SharedKeys.v11770, maskMove100)]⟩,
     ⟨(blockIndex 42), (blockIndex 268), mark42, mark268, template123, [
       (EN.Certificate.SharedKeys.v11771, maskMove101)]⟩,
     ⟨(blockIndex 42), (blockIndex 269), mark42, mark269, template123, [
       (EN.Certificate.SharedKeys.v11767, maskMove109)]⟩,
     ⟨(blockIndex 42), (blockIndex 270), mark42, mark270, template123, [
       (EN.Certificate.SharedKeys.v11770, maskMove102)]⟩,
     ⟨(blockIndex 42), (blockIndex 271), mark42, mark271, template124, [
       (EN.Certificate.SharedKeys.v11795, maskMove117)]⟩] (by checked_rfl)

end Representatives1664

namespace Representatives1696


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 272), mark42, mark272, template124, [
      (EN.Certificate.SharedKeys.v11788, maskMove118)]⟩,
     ⟨(blockIndex 42), (blockIndex 273), mark42, mark273, template124, [
       (EN.Certificate.SharedKeys.v11794, maskMove119)]⟩,
     ⟨(blockIndex 42), (blockIndex 274), mark42, mark274, template124, [
       (EN.Certificate.SharedKeys.v11777, maskMove118)]⟩,
     ⟨(blockIndex 42), (blockIndex 275), mark42, mark275, template124, [
       (EN.Certificate.SharedKeys.v11817, maskMove117)]⟩,
     ⟨(blockIndex 42), (blockIndex 276), mark42, mark276, template124, [
       (EN.Certificate.SharedKeys.v11810, maskMove118)]⟩,
     ⟨(blockIndex 42), (blockIndex 277), mark42, mark277, template124, [
       (EN.Certificate.SharedKeys.v11816, maskMove118)]⟩,
     ⟨(blockIndex 42), (blockIndex 278), mark42, mark278, template124, [
       (EN.Certificate.SharedKeys.v11806, maskMove117)]⟩,
     ⟨(blockIndex 42), (blockIndex 279), mark42, mark279, template124, [
       (EN.Certificate.SharedKeys.v11800, maskMove118)]⟩,
     ⟨(blockIndex 42), (blockIndex 280), mark42, mark280, template124, [
       (EN.Certificate.SharedKeys.v11805, maskMove118)]⟩,
     ⟨(blockIndex 42), (blockIndex 281), mark42, mark281, template125, [
       (EN.Certificate.SharedKeys.v11829, maskMove123)]⟩,
     ⟨(blockIndex 42), (blockIndex 282), mark42, mark282, template125, [
       (EN.Certificate.SharedKeys.v11823, maskMove124)]⟩,
     ⟨(blockIndex 42), (blockIndex 283), mark42, mark283, template125, [
       (EN.Certificate.SharedKeys.v11828, maskMove125)]⟩,
     ⟨(blockIndex 42), (blockIndex 284), mark42, mark284, template125, [
       (EN.Certificate.SharedKeys.v11818, maskMove122)]⟩,
     ⟨(blockIndex 42), (blockIndex 285), mark42, mark285, template125, [
       (EN.Certificate.SharedKeys.v11810, maskMove124)]⟩,
     ⟨(blockIndex 42), (blockIndex 286), mark42, mark286, template125, [
       (EN.Certificate.SharedKeys.v11816, maskMove125)]⟩,
     ⟨(blockIndex 42), (blockIndex 287), mark42, mark287, template125, [
       (EN.Certificate.SharedKeys.v11783, maskMove124)]⟩,
     ⟨(blockIndex 42), (blockIndex 288), mark42, mark288, template125, [
       (EN.Certificate.SharedKeys.v11818, maskMove126)]⟩,
     ⟨(blockIndex 42), (blockIndex 289), mark42, mark289, template125, [
       (EN.Certificate.SharedKeys.v11810, maskMove128)]⟩,
     ⟨(blockIndex 42), (blockIndex 290), mark42, mark290, template125, [
       (EN.Certificate.SharedKeys.v11816, maskMove129)]⟩,
     ⟨(blockIndex 42), (blockIndex 291), mark42, mark291, template126, [
       (EN.Certificate.SharedKeys.v11890, maskMove131)]⟩,
     ⟨(blockIndex 42), (blockIndex 292), mark42, mark292, template126, [
       (EN.Certificate.SharedKeys.v11883, maskMove132)]⟩,
     ⟨(blockIndex 42), (blockIndex 293), mark42, mark293, template126, [
       (EN.Certificate.SharedKeys.v11889, maskMove133)]⟩,
     ⟨(blockIndex 42), (blockIndex 294), mark42, mark294, template126, [
       (EN.Certificate.SharedKeys.v11848, maskMove132)]⟩,
     ⟨(blockIndex 42), (blockIndex 295), mark42, mark295, template126, [
       (EN.Certificate.SharedKeys.v11901, maskMove131)]⟩,
     ⟨(blockIndex 42), (blockIndex 296), mark42, mark296, template126, [
       (EN.Certificate.SharedKeys.v11895, maskMove132)]⟩,
     ⟨(blockIndex 42), (blockIndex 297), mark42, mark297, template126, [
       (EN.Certificate.SharedKeys.v11900, maskMove132)]⟩,
     ⟨(blockIndex 42), (blockIndex 298), mark42, mark298, template126, [
       (EN.Certificate.SharedKeys.v11854, maskMove136)]⟩,
     ⟨(blockIndex 42), (blockIndex 299), mark42, mark299, template126, [
       (EN.Certificate.SharedKeys.v11878, maskMove130)]⟩,
     ⟨(blockIndex 42), (blockIndex 300), mark42, mark300, template126, [
       (EN.Certificate.SharedKeys.v11870, maskMove132)]⟩,
     ⟨(blockIndex 42), (blockIndex 301), mark42, mark301, template126, [
       (EN.Certificate.SharedKeys.v11876, maskMove133)]⟩,
     ⟨(blockIndex 43), (blockIndex 43), mark43, mark43, template127, [
       (EN.Certificate.SharedKeys.v17675, maskMove170), (EN.Certificate.SharedKeys.v23617,
       maskMove526)]⟩,
     ⟨(blockIndex 43), (blockIndex 45), mark43, mark45, template127, [
       (EN.Certificate.SharedKeys.v17676, maskMove170), (EN.Certificate.SharedKeys.v23618,
       maskMove526)]⟩] (by checked_rfl)

end Representatives1696

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1728


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 49), mark43, mark49, template127, [
      (EN.Certificate.SharedKeys.v17677, maskMove170), (EN.Certificate.SharedKeys.v23619,
      maskMove526)]⟩,
     ⟨(blockIndex 43), (blockIndex 51), mark43, mark51, template127, [
       (EN.Certificate.SharedKeys.v17678, maskMove170), (EN.Certificate.SharedKeys.v23620,
       maskMove526)]⟩,
     ⟨(blockIndex 43), (blockIndex 52), mark43, mark52, template127, [
       (EN.Certificate.SharedKeys.v17674, maskMove171), (EN.Certificate.SharedKeys.v23621,
       maskMove527)]⟩,
     ⟨(blockIndex 43), (blockIndex 53), mark43, mark53, template129, [
       (EN.Certificate.SharedKeys.v18990, maskMove172), (EN.Certificate.SharedKeys.v23691,
       maskMove528)]⟩,
     ⟨(blockIndex 43), (blockIndex 54), mark43, mark54, template129, [
       (EN.Certificate.SharedKeys.v19008, maskMove172), (EN.Certificate.SharedKeys.v23704,
       maskMove528)]⟩,
     ⟨(blockIndex 43), (blockIndex 55), mark43, mark55, template129, [
       (EN.Certificate.SharedKeys.v19009, maskMove172), (EN.Certificate.SharedKeys.v23705,
       maskMove528)]⟩,
     ⟨(blockIndex 43), (blockIndex 56), mark43, mark56, template129, [
       (EN.Certificate.SharedKeys.v19010, maskMove172), (EN.Certificate.SharedKeys.v23698,
       maskMove528)]⟩,
     ⟨(blockIndex 43), (blockIndex 57), mark43, mark57, template129, [
       (EN.Certificate.SharedKeys.v18996, maskMove172), (EN.Certificate.SharedKeys.v23706,
       maskMove528)]⟩,
     ⟨(blockIndex 43), (blockIndex 58), mark43, mark58, template129, [
       (EN.Certificate.SharedKeys.v19011, maskMove172), (EN.Certificate.SharedKeys.v23707,
       maskMove528)]⟩,
     ⟨(blockIndex 43), (blockIndex 59), mark43, mark59, template129, [
       (EN.Certificate.SharedKeys.v19012, maskMove172), (EN.Certificate.SharedKeys.v23708,
       maskMove528)]⟩,
     ⟨(blockIndex 43), (blockIndex 60), mark43, mark60, template129, [
       (EN.Certificate.SharedKeys.v19001, maskMove172), (EN.Certificate.SharedKeys.v23709,
       maskMove528)]⟩,
     ⟨(blockIndex 43), (blockIndex 61), mark43, mark61, template130, [
       (EN.Certificate.SharedKeys.v18998, maskMove175), (EN.Certificate.SharedKeys.v23713,
       maskMove531)]⟩,
     ⟨(blockIndex 43), (blockIndex 62), mark43, mark62, template130, [
       (EN.Certificate.SharedKeys.v19015, maskMove175), (EN.Certificate.SharedKeys.v23717,
       maskMove531)]⟩,
     ⟨(blockIndex 43), (blockIndex 63), mark43, mark63, template130, [
       (EN.Certificate.SharedKeys.v19016, maskMove175), (EN.Certificate.SharedKeys.v23718,
       maskMove531)]⟩,
     ⟨(blockIndex 43), (blockIndex 64), mark43, mark64, template130, [
       (EN.Certificate.SharedKeys.v18992, maskMove175), (EN.Certificate.SharedKeys.v23693,
       maskMove531)]⟩,
     ⟨(blockIndex 43), (blockIndex 65), mark43, mark65, template130, [
       (EN.Certificate.SharedKeys.v19011, maskMove175), (EN.Certificate.SharedKeys.v23707,
       maskMove531)]⟩,
     ⟨(blockIndex 43), (blockIndex 66), mark43, mark66, template130, [
       (EN.Certificate.SharedKeys.v19012, maskMove176), (EN.Certificate.SharedKeys.v23708,
       maskMove532)]⟩,
     ⟨(blockIndex 43), (blockIndex 67), mark43, mark67, template130, [
       (EN.Certificate.SharedKeys.v19014, maskMove175), (EN.Certificate.SharedKeys.v23700,
       maskMove531)]⟩,
     ⟨(blockIndex 43), (blockIndex 68), mark43, mark68, template130, [
       (EN.Certificate.SharedKeys.v19003, maskMove175), (EN.Certificate.SharedKeys.v23719,
       maskMove531)]⟩,
     ⟨(blockIndex 43), (blockIndex 69), mark43, mark69, template131, [
       (EN.Certificate.SharedKeys.v20364, maskMove180), (EN.Certificate.SharedKeys.v23915,
       maskMove536)]⟩,
     ⟨(blockIndex 43), (blockIndex 70), mark43, mark70, template131, [
       (EN.Certificate.SharedKeys.v20376, maskMove180), (EN.Certificate.SharedKeys.v23922,
       maskMove536)]⟩,
     ⟨(blockIndex 43), (blockIndex 71), mark43, mark71, template131, [
       (EN.Certificate.SharedKeys.v20377, maskMove180), (EN.Certificate.SharedKeys.v23923,
       maskMove536)]⟩,
     ⟨(blockIndex 43), (blockIndex 72), mark43, mark72, template131, [
       (EN.Certificate.SharedKeys.v20371, maskMove180), (EN.Certificate.SharedKeys.v23915,
       maskMove537)]⟩,
     ⟨(blockIndex 43), (blockIndex 73), mark43, mark73, template131, [
       (EN.Certificate.SharedKeys.v20367, maskMove181), (EN.Certificate.SharedKeys.v23918,
       maskMove538)]⟩,
     ⟨(blockIndex 43), (blockIndex 74), mark43, mark74, template131, [
       (EN.Certificate.SharedKeys.v20378, maskMove180), (EN.Certificate.SharedKeys.v23924,
       maskMove536)]⟩,
     ⟨(blockIndex 43), (blockIndex 75), mark43, mark75, template131, [
       (EN.Certificate.SharedKeys.v20379, maskMove180), (EN.Certificate.SharedKeys.v23925,
       maskMove536)]⟩,
     ⟨(blockIndex 43), (blockIndex 76), mark43, mark76, template131, [
       (EN.Certificate.SharedKeys.v20373, maskMove181), (EN.Certificate.SharedKeys.v23918,
       maskMove539)]⟩,
     ⟨(blockIndex 43), (blockIndex 77), mark43, mark77, template131, [
       (EN.Certificate.SharedKeys.v20380, maskMove180), (EN.Certificate.SharedKeys.v23926,
       maskMove536)]⟩,
     ⟨(blockIndex 43), (blockIndex 79), mark43, mark79, template133, [
       (EN.Certificate.SharedKeys.v18832, maskMove205), (EN.Certificate.SharedKeys.v29661,
       maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 83), mark43, mark83, template133, [
       (EN.Certificate.SharedKeys.v18835, maskMove206), (EN.Certificate.SharedKeys.v29662,
       maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 85), mark43, mark85, template133, [
       (EN.Certificate.SharedKeys.v18833, maskMove207), (EN.Certificate.SharedKeys.v29664,
       maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 89), mark43, mark89, template133, [
       (EN.Certificate.SharedKeys.v18836, maskMove206), (EN.Certificate.SharedKeys.v29665,
       maskMove566)]⟩] (by checked_rfl)

end Representatives1728

namespace Representatives1760


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 90), mark43, mark90, template133, [
      (EN.Certificate.SharedKeys.v18831, maskMove206), (EN.Certificate.SharedKeys.v29668,
      maskMove566)]⟩,
     ⟨(blockIndex 43), (blockIndex 91), mark43, mark91, template134, [
       (EN.Certificate.SharedKeys.v24757, maskMove208), (EN.Certificate.SharedKeys.v29710,
       maskMove567)]⟩,
     ⟨(blockIndex 43), (blockIndex 92), mark43, mark92, template134, [
       (EN.Certificate.SharedKeys.v24765, maskMove208), (EN.Certificate.SharedKeys.v29718,
       maskMove567)]⟩,
     ⟨(blockIndex 43), (blockIndex 93), mark43, mark93, template134, [
       (EN.Certificate.SharedKeys.v24767, maskMove208), (EN.Certificate.SharedKeys.v29719,
       maskMove567)]⟩,
     ⟨(blockIndex 43), (blockIndex 94), mark43, mark94, template134, [
       (EN.Certificate.SharedKeys.v24766, maskMove208), (EN.Certificate.SharedKeys.v29701,
       maskMove567)]⟩,
     ⟨(blockIndex 43), (blockIndex 95), mark43, mark95, template134, [
       (EN.Certificate.SharedKeys.v24768, maskMove208), (EN.Certificate.SharedKeys.v29720,
       maskMove567)]⟩,
     ⟨(blockIndex 43), (blockIndex 96), mark43, mark96, template134, [
       (EN.Certificate.SharedKeys.v24769, maskMove208), (EN.Certificate.SharedKeys.v29721,
       maskMove567)]⟩,
     ⟨(blockIndex 43), (blockIndex 97), mark43, mark97, template134, [
       (EN.Certificate.SharedKeys.v24770, maskMove208), (EN.Certificate.SharedKeys.v29722,
       maskMove567)]⟩,
     ⟨(blockIndex 43), (blockIndex 98), mark43, mark98, template134, [
       (EN.Certificate.SharedKeys.v24772, maskMove208), (EN.Certificate.SharedKeys.v29724,
       maskMove567)]⟩,
     ⟨(blockIndex 43), (blockIndex 99), mark43, mark99, template135, [
       (EN.Certificate.SharedKeys.v24787, maskMove211), (EN.Certificate.SharedKeys.v29734,
       maskMove570)]⟩,
     ⟨(blockIndex 43), (blockIndex 100), mark43, mark100, template135, [
       (EN.Certificate.SharedKeys.v24791, maskMove211), (EN.Certificate.SharedKeys.v29739,
       maskMove570)]⟩,
     ⟨(blockIndex 43), (blockIndex 101), mark43, mark101, template135, [
       (EN.Certificate.SharedKeys.v24792, maskMove211), (EN.Certificate.SharedKeys.v29740,
       maskMove570)]⟩,
     ⟨(blockIndex 43), (blockIndex 102), mark43, mark102, template135, [
       (EN.Certificate.SharedKeys.v24761, maskMove211), (EN.Certificate.SharedKeys.v29713,
       maskMove570)]⟩,
     ⟨(blockIndex 43), (blockIndex 103), mark43, mark103, template135, [
       (EN.Certificate.SharedKeys.v24769, maskMove211), (EN.Certificate.SharedKeys.v29721,
       maskMove570)]⟩,
     ⟨(blockIndex 43), (blockIndex 104), mark43, mark104, template135, [
       (EN.Certificate.SharedKeys.v24782, maskMove211), (EN.Certificate.SharedKeys.v29728,
       maskMove570)]⟩,
     ⟨(blockIndex 43), (blockIndex 105), mark43, mark105, template135, [
       (EN.Certificate.SharedKeys.v24776, maskMove211), (EN.Certificate.SharedKeys.v29704,
       maskMove570)]⟩,
     ⟨(blockIndex 43), (blockIndex 106), mark43, mark106, template135, [
       (EN.Certificate.SharedKeys.v24794, maskMove211), (EN.Certificate.SharedKeys.v29742,
       maskMove570)]⟩,
     ⟨(blockIndex 43), (blockIndex 107), mark43, mark107, template136, [
       (EN.Certificate.SharedKeys.v25311, maskMove214), (EN.Certificate.SharedKeys.v29916,
       maskMove573)]⟩,
     ⟨(blockIndex 43), (blockIndex 108), mark43, mark108, template136, [
       (EN.Certificate.SharedKeys.v25318, maskMove214), (EN.Certificate.SharedKeys.v29924,
       maskMove573)]⟩,
     ⟨(blockIndex 43), (blockIndex 109), mark43, mark109, template136, [
       (EN.Certificate.SharedKeys.v25320, maskMove214), (EN.Certificate.SharedKeys.v29925,
       maskMove573)]⟩,
     ⟨(blockIndex 43), (blockIndex 110), mark43, mark110, template136, [
       (EN.Certificate.SharedKeys.v25319, maskMove214), (EN.Certificate.SharedKeys.v29906,
       maskMove573)]⟩,
     ⟨(blockIndex 43), (blockIndex 111), mark43, mark111, template136, [
       (EN.Certificate.SharedKeys.v25314, maskMove216), (EN.Certificate.SharedKeys.v29919,
       maskMove574)]⟩,
     ⟨(blockIndex 43), (blockIndex 112), mark43, mark112, template136, [
       (EN.Certificate.SharedKeys.v25321, maskMove214), (EN.Certificate.SharedKeys.v29926,
       maskMove573)]⟩,
     ⟨(blockIndex 43), (blockIndex 113), mark43, mark113, template136, [
       (EN.Certificate.SharedKeys.v25323, maskMove214), (EN.Certificate.SharedKeys.v29927,
       maskMove573)]⟩,
     ⟨(blockIndex 43), (blockIndex 114), mark43, mark114, template136, [
       (EN.Certificate.SharedKeys.v25322, maskMove214), (EN.Certificate.SharedKeys.v29910,
       maskMove574)]⟩,
     ⟨(blockIndex 43), (blockIndex 115), mark43, mark115, template136, [
       (EN.Certificate.SharedKeys.v25325, maskMove214), (EN.Certificate.SharedKeys.v29929,
       maskMove573)]⟩,
     ⟨(blockIndex 43), (blockIndex 116), mark43, mark116, template137, [
       (EN.Certificate.SharedKeys.v19202, maskMove244), (EN.Certificate.SharedKeys.v33086,
       maskMove604)]⟩,
     ⟨(blockIndex 43), (blockIndex 117), mark43, mark117, template137, [
       (EN.Certificate.SharedKeys.v19216, maskMove244), (EN.Certificate.SharedKeys.v33095,
       maskMove604)]⟩,
     ⟨(blockIndex 43), (blockIndex 118), mark43, mark118, template137, [
       (EN.Certificate.SharedKeys.v19219, maskMove244), (EN.Certificate.SharedKeys.v33096,
       maskMove604)]⟩,
     ⟨(blockIndex 43), (blockIndex 119), mark43, mark119, template137, [
       (EN.Certificate.SharedKeys.v19203, maskMove245), (EN.Certificate.SharedKeys.v33089,
       maskMove605)]⟩,
     ⟨(blockIndex 43), (blockIndex 120), mark43, mark120, template137, [
       (EN.Certificate.SharedKeys.v19217, maskMove244), (EN.Certificate.SharedKeys.v33097,
       maskMove604)]⟩,
     ⟨(blockIndex 43), (blockIndex 121), mark43, mark121, template137, [
       (EN.Certificate.SharedKeys.v19220, maskMove244), (EN.Certificate.SharedKeys.v33098,
       maskMove604)]⟩] (by checked_rfl)

end Representatives1760

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1792


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 122), mark43, mark122, template137, [
      (EN.Certificate.SharedKeys.v19209, maskMove244), (EN.Certificate.SharedKeys.v33099,
      maskMove604)]⟩,
     ⟨(blockIndex 43), (blockIndex 123), mark43, mark123, template137, [
       (EN.Certificate.SharedKeys.v19218, maskMove244), (EN.Certificate.SharedKeys.v33101,
       maskMove604)]⟩,
     ⟨(blockIndex 43), (blockIndex 124), mark43, mark124, template138, [
       (EN.Certificate.SharedKeys.v26110, maskMove248), (EN.Certificate.SharedKeys.v33173,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 125), mark43, mark125, template138, [
       (EN.Certificate.SharedKeys.v26140, maskMove248), (EN.Certificate.SharedKeys.v33182,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 126), mark43, mark126, template138, [
       (EN.Certificate.SharedKeys.v26141, maskMove248), (EN.Certificate.SharedKeys.v33183,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 127), mark43, mark127, template138, [
       (EN.Certificate.SharedKeys.v26142, maskMove248), (EN.Certificate.SharedKeys.v33163,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 128), mark43, mark128, template138, [
       (EN.Certificate.SharedKeys.v26119, maskMove248), (EN.Certificate.SharedKeys.v33184,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 129), mark43, mark129, template138, [
       (EN.Certificate.SharedKeys.v26143, maskMove248), (EN.Certificate.SharedKeys.v33185,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 130), mark43, mark130, template138, [
       (EN.Certificate.SharedKeys.v26145, maskMove248), (EN.Certificate.SharedKeys.v33186,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 131), mark43, mark131, template138, [
       (EN.Certificate.SharedKeys.v26127, maskMove248), (EN.Certificate.SharedKeys.v33187,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 132), mark43, mark132, template138, [
       (EN.Certificate.SharedKeys.v26144, maskMove248), (EN.Certificate.SharedKeys.v33189,
       maskMove607)]⟩,
     ⟨(blockIndex 43), (blockIndex 133), mark43, mark133, template139, [
       (EN.Certificate.SharedKeys.v26122, maskMove253), (EN.Certificate.SharedKeys.v33200,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 134), mark43, mark134, template139, [
       (EN.Certificate.SharedKeys.v26155, maskMove253), (EN.Certificate.SharedKeys.v33206,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 135), mark43, mark135, template139, [
       (EN.Certificate.SharedKeys.v26157, maskMove253), (EN.Certificate.SharedKeys.v33207,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 136), mark43, mark136, template139, [
       (EN.Certificate.SharedKeys.v26113, maskMove253), (EN.Certificate.SharedKeys.v33176,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 137), mark43, mark137, template139, [
       (EN.Certificate.SharedKeys.v26143, maskMove253), (EN.Certificate.SharedKeys.v33185,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 138), mark43, mark138, template139, [
       (EN.Certificate.SharedKeys.v26148, maskMove253), (EN.Certificate.SharedKeys.v33193,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 139), mark43, mark139, template139, [
       (EN.Certificate.SharedKeys.v26152, maskMove253), (EN.Certificate.SharedKeys.v33166,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 140), mark43, mark140, template139, [
       (EN.Certificate.SharedKeys.v26130, maskMove253), (EN.Certificate.SharedKeys.v33208,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 141), mark43, mark141, template139, [
       (EN.Certificate.SharedKeys.v26156, maskMove253), (EN.Certificate.SharedKeys.v33210,
       maskMove614)]⟩,
     ⟨(blockIndex 43), (blockIndex 142), mark43, mark142, template140, [
       (EN.Certificate.SharedKeys.v28921, maskMove255), (EN.Certificate.SharedKeys.v33844,
       maskMove616)]⟩,
     ⟨(blockIndex 43), (blockIndex 143), mark43, mark143, template140, [
       (EN.Certificate.SharedKeys.v28939, maskMove255), (EN.Certificate.SharedKeys.v33853,
       maskMove616)]⟩,
     ⟨(blockIndex 43), (blockIndex 144), mark43, mark144, template140, [
       (EN.Certificate.SharedKeys.v28940, maskMove255), (EN.Certificate.SharedKeys.v33854,
       maskMove616)]⟩,
     ⟨(blockIndex 43), (blockIndex 145), mark43, mark145, template140, [
       (EN.Certificate.SharedKeys.v28931, maskMove255), (EN.Certificate.SharedKeys.v33833,
       maskMove616)]⟩,
     ⟨(blockIndex 43), (blockIndex 146), mark43, mark146, template140, [
       (EN.Certificate.SharedKeys.v28925, maskMove256), (EN.Certificate.SharedKeys.v33847,
       maskMove617)]⟩,
     ⟨(blockIndex 43), (blockIndex 147), mark43, mark147, template140, [
       (EN.Certificate.SharedKeys.v28941, maskMove255), (EN.Certificate.SharedKeys.v33855,
       maskMove616)]⟩,
     ⟨(blockIndex 43), (blockIndex 148), mark43, mark148, template140, [
       (EN.Certificate.SharedKeys.v28942, maskMove255), (EN.Certificate.SharedKeys.v33856,
       maskMove616)]⟩,
     ⟨(blockIndex 43), (blockIndex 149), mark43, mark149, template140, [
       (EN.Certificate.SharedKeys.v28934, maskMove256), (EN.Certificate.SharedKeys.v33837,
       maskMove617)]⟩,
     ⟨(blockIndex 43), (blockIndex 150), mark43, mark150, template140, [
       (EN.Certificate.SharedKeys.v28943, maskMove255), (EN.Certificate.SharedKeys.v33857,
       maskMove616)]⟩,
     ⟨(blockIndex 43), (blockIndex 151), mark43, mark151, template140, [
       (EN.Certificate.SharedKeys.v28945, maskMove255), (EN.Certificate.SharedKeys.v33859,
       maskMove616)]⟩,
     ⟨(blockIndex 43), (blockIndex 155), mark43, mark155, template158, [
       (EN.Certificate.SharedKeys.v18840, maskMove285), (EN.Certificate.SharedKeys.v29669,
       maskMove646)]⟩,
     ⟨(blockIndex 43), (blockIndex 161), mark43, mark161, template158, [
       (EN.Certificate.SharedKeys.v18841, maskMove285), (EN.Certificate.SharedKeys.v29670,
       maskMove646)]⟩] (by checked_rfl)

end Representatives1792

namespace Representatives1824


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 164), mark43, mark164, template158, [
      (EN.Certificate.SharedKeys.v18839, maskMove286), (EN.Certificate.SharedKeys.v29672,
      maskMove645)]⟩,
     ⟨(blockIndex 43), (blockIndex 165), mark43, mark165, template159, [
       (EN.Certificate.SharedKeys.v24759, maskMove287), (EN.Certificate.SharedKeys.v29711,
       maskMove647)]⟩,
     ⟨(blockIndex 43), (blockIndex 166), mark43, mark166, template159, [
       (EN.Certificate.SharedKeys.v24780, maskMove287), (EN.Certificate.SharedKeys.v29726,
       maskMove647)]⟩,
     ⟨(blockIndex 43), (blockIndex 167), mark43, mark167, template159, [
       (EN.Certificate.SharedKeys.v24767, maskMove287), (EN.Certificate.SharedKeys.v29719,
       maskMove647)]⟩,
     ⟨(blockIndex 43), (blockIndex 168), mark43, mark168, template159, [
       (EN.Certificate.SharedKeys.v24774, maskMove287), (EN.Certificate.SharedKeys.v29702,
       maskMove647)]⟩,
     ⟨(blockIndex 43), (blockIndex 169), mark43, mark169, template159, [
       (EN.Certificate.SharedKeys.v24781, maskMove287), (EN.Certificate.SharedKeys.v29727,
       maskMove647)]⟩,
     ⟨(blockIndex 43), (blockIndex 170), mark43, mark170, template159, [
       (EN.Certificate.SharedKeys.v24783, maskMove287), (EN.Certificate.SharedKeys.v29729,
       maskMove647)]⟩,
     ⟨(blockIndex 43), (blockIndex 171), mark43, mark171, template159, [
       (EN.Certificate.SharedKeys.v24782, maskMove287), (EN.Certificate.SharedKeys.v29728,
       maskMove647)]⟩,
     ⟨(blockIndex 43), (blockIndex 172), mark43, mark172, template159, [
       (EN.Certificate.SharedKeys.v24785, maskMove287), (EN.Certificate.SharedKeys.v29731,
       maskMove647)]⟩,
     ⟨(blockIndex 43), (blockIndex 173), mark43, mark173, template160, [
       (EN.Certificate.SharedKeys.v24788, maskMove290), (EN.Certificate.SharedKeys.v29735,
       maskMove650)]⟩,
     ⟨(blockIndex 43), (blockIndex 174), mark43, mark174, template160, [
       (EN.Certificate.SharedKeys.v24795, maskMove290), (EN.Certificate.SharedKeys.v29744,
       maskMove650)]⟩,
     ⟨(blockIndex 43), (blockIndex 175), mark43, mark175, template160, [
       (EN.Certificate.SharedKeys.v24792, maskMove290), (EN.Certificate.SharedKeys.v29740,
       maskMove650)]⟩,
     ⟨(blockIndex 43), (blockIndex 176), mark43, mark176, template160, [
       (EN.Certificate.SharedKeys.v24762, maskMove290), (EN.Certificate.SharedKeys.v29714,
       maskMove650)]⟩,
     ⟨(blockIndex 43), (blockIndex 177), mark43, mark177, template160, [
       (EN.Certificate.SharedKeys.v24783, maskMove290), (EN.Certificate.SharedKeys.v29729,
       maskMove650)]⟩,
     ⟨(blockIndex 43), (blockIndex 178), mark43, mark178, template160, [
       (EN.Certificate.SharedKeys.v24770, maskMove290), (EN.Certificate.SharedKeys.v29722,
       maskMove650)]⟩,
     ⟨(blockIndex 43), (blockIndex 179), mark43, mark179, template160, [
       (EN.Certificate.SharedKeys.v24777, maskMove290), (EN.Certificate.SharedKeys.v29705,
       maskMove650)]⟩,
     ⟨(blockIndex 43), (blockIndex 180), mark43, mark180, template160, [
       (EN.Certificate.SharedKeys.v24797, maskMove290), (EN.Certificate.SharedKeys.v29746,
       maskMove650)]⟩,
     ⟨(blockIndex 43), (blockIndex 181), mark43, mark181, template161, [
       (EN.Certificate.SharedKeys.v25312, maskMove293), (EN.Certificate.SharedKeys.v29917,
       maskMove653)]⟩,
     ⟨(blockIndex 43), (blockIndex 182), mark43, mark182, template161, [
       (EN.Certificate.SharedKeys.v25326, maskMove293), (EN.Certificate.SharedKeys.v29931,
       maskMove653)]⟩,
     ⟨(blockIndex 43), (blockIndex 183), mark43, mark183, template161, [
       (EN.Certificate.SharedKeys.v25320, maskMove293), (EN.Certificate.SharedKeys.v29925,
       maskMove653)]⟩,
     ⟨(blockIndex 43), (blockIndex 184), mark43, mark184, template161, [
       (EN.Certificate.SharedKeys.v25320, maskMove294), (EN.Certificate.SharedKeys.v29907,
       maskMove653)]⟩,
     ⟨(blockIndex 43), (blockIndex 185), mark43, mark185, template161, [
       (EN.Certificate.SharedKeys.v25315, maskMove295), (EN.Certificate.SharedKeys.v29920,
       maskMove654)]⟩,
     ⟨(blockIndex 43), (blockIndex 186), mark43, mark186, template161, [
       (EN.Certificate.SharedKeys.v25327, maskMove293), (EN.Certificate.SharedKeys.v29932,
       maskMove653)]⟩,
     ⟨(blockIndex 43), (blockIndex 187), mark43, mark187, template161, [
       (EN.Certificate.SharedKeys.v25323, maskMove295), (EN.Certificate.SharedKeys.v29927,
       maskMove654)]⟩,
     ⟨(blockIndex 43), (blockIndex 188), mark43, mark188, template161, [
       (EN.Certificate.SharedKeys.v25323, maskMove296), (EN.Certificate.SharedKeys.v29911,
       maskMove654)]⟩,
     ⟨(blockIndex 43), (blockIndex 189), mark43, mark189, template161, [
       (EN.Certificate.SharedKeys.v25329, maskMove293), (EN.Certificate.SharedKeys.v29934,
       maskMove653)]⟩,
     ⟨(blockIndex 43), (blockIndex 190), mark43, mark190, template162, [
       (EN.Certificate.SharedKeys.v19205, maskMove302), (EN.Certificate.SharedKeys.v33087,
       maskMove659)]⟩,
     ⟨(blockIndex 43), (blockIndex 191), mark43, mark191, template162, [
       (EN.Certificate.SharedKeys.v19223, maskMove302), (EN.Certificate.SharedKeys.v33103,
       maskMove659)]⟩,
     ⟨(blockIndex 43), (blockIndex 192), mark43, mark192, template162, [
       (EN.Certificate.SharedKeys.v19219, maskMove302), (EN.Certificate.SharedKeys.v33096,
       maskMove659)]⟩,
     ⟨(blockIndex 43), (blockIndex 193), mark43, mark193, template162, [
       (EN.Certificate.SharedKeys.v19206, maskMove303), (EN.Certificate.SharedKeys.v33090,
       maskMove660)]⟩,
     ⟨(blockIndex 43), (blockIndex 194), mark43, mark194, template162, [
       (EN.Certificate.SharedKeys.v19224, maskMove302), (EN.Certificate.SharedKeys.v33104,
       maskMove659)]⟩,
     ⟨(blockIndex 43), (blockIndex 195), mark43, mark195, template162, [
       (EN.Certificate.SharedKeys.v19220, maskMove303), (EN.Certificate.SharedKeys.v33098,
       maskMove660)]⟩] (by checked_rfl)

end Representatives1824

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1856


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 196), mark43, mark196, template162, [
      (EN.Certificate.SharedKeys.v19211, maskMove302), (EN.Certificate.SharedKeys.v33105,
      maskMove659)]⟩,
     ⟨(blockIndex 43), (blockIndex 197), mark43, mark197, template162, [
       (EN.Certificate.SharedKeys.v19222, maskMove302), (EN.Certificate.SharedKeys.v33107,
       maskMove659)]⟩,
     ⟨(blockIndex 43), (blockIndex 198), mark43, mark198, template163, [
       (EN.Certificate.SharedKeys.v26111, maskMove306), (EN.Certificate.SharedKeys.v33174,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 199), mark43, mark199, template163, [
       (EN.Certificate.SharedKeys.v26146, maskMove306), (EN.Certificate.SharedKeys.v33191,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 200), mark43, mark200, template163, [
       (EN.Certificate.SharedKeys.v26141, maskMove306), (EN.Certificate.SharedKeys.v33183,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 201), mark43, mark201, template163, [
       (EN.Certificate.SharedKeys.v26147, maskMove306), (EN.Certificate.SharedKeys.v33164,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 202), mark43, mark202, template163, [
       (EN.Certificate.SharedKeys.v26120, maskMove306), (EN.Certificate.SharedKeys.v33192,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 203), mark43, mark203, template163, [
       (EN.Certificate.SharedKeys.v26150, maskMove306), (EN.Certificate.SharedKeys.v33194,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 204), mark43, mark204, template163, [
       (EN.Certificate.SharedKeys.v26148, maskMove306), (EN.Certificate.SharedKeys.v33193,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 205), mark43, mark205, template163, [
       (EN.Certificate.SharedKeys.v26128, maskMove306), (EN.Certificate.SharedKeys.v33195,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 206), mark43, mark206, template163, [
       (EN.Certificate.SharedKeys.v26149, maskMove306), (EN.Certificate.SharedKeys.v33197,
       maskMove662)]⟩,
     ⟨(blockIndex 43), (blockIndex 207), mark43, mark207, template164, [
       (EN.Certificate.SharedKeys.v26124, maskMove311), (EN.Certificate.SharedKeys.v33201,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 208), mark43, mark208, template164, [
       (EN.Certificate.SharedKeys.v26160, maskMove311), (EN.Certificate.SharedKeys.v33212,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 209), mark43, mark209, template164, [
       (EN.Certificate.SharedKeys.v26157, maskMove311), (EN.Certificate.SharedKeys.v33207,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 210), mark43, mark210, template164, [
       (EN.Certificate.SharedKeys.v26115, maskMove311), (EN.Certificate.SharedKeys.v33177,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 211), mark43, mark211, template164, [
       (EN.Certificate.SharedKeys.v26150, maskMove311), (EN.Certificate.SharedKeys.v33194,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 212), mark43, mark212, template164, [
       (EN.Certificate.SharedKeys.v26145, maskMove311), (EN.Certificate.SharedKeys.v33186,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 213), mark43, mark213, template164, [
       (EN.Certificate.SharedKeys.v26154, maskMove311), (EN.Certificate.SharedKeys.v33167,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 214), mark43, mark214, template164, [
       (EN.Certificate.SharedKeys.v26132, maskMove311), (EN.Certificate.SharedKeys.v33213,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 215), mark43, mark215, template164, [
       (EN.Certificate.SharedKeys.v26159, maskMove311), (EN.Certificate.SharedKeys.v33215,
       maskMove667)]⟩,
     ⟨(blockIndex 43), (blockIndex 216), mark43, mark216, template165, [
       (EN.Certificate.SharedKeys.v28922, maskMove313), (EN.Certificate.SharedKeys.v33845,
       maskMove669)]⟩,
     ⟨(blockIndex 43), (blockIndex 217), mark43, mark217, template165, [
       (EN.Certificate.SharedKeys.v28946, maskMove313), (EN.Certificate.SharedKeys.v33861,
       maskMove669)]⟩,
     ⟨(blockIndex 43), (blockIndex 218), mark43, mark218, template165, [
       (EN.Certificate.SharedKeys.v28940, maskMove313), (EN.Certificate.SharedKeys.v33854,
       maskMove669)]⟩,
     ⟨(blockIndex 43), (blockIndex 219), mark43, mark219, template165, [
       (EN.Certificate.SharedKeys.v28932, maskMove313), (EN.Certificate.SharedKeys.v33834,
       maskMove669)]⟩,
     ⟨(blockIndex 43), (blockIndex 220), mark43, mark220, template165, [
       (EN.Certificate.SharedKeys.v28926, maskMove314), (EN.Certificate.SharedKeys.v33848,
       maskMove670)]⟩,
     ⟨(blockIndex 43), (blockIndex 221), mark43, mark221, template165, [
       (EN.Certificate.SharedKeys.v28947, maskMove313), (EN.Certificate.SharedKeys.v33862,
       maskMove669)]⟩,
     ⟨(blockIndex 43), (blockIndex 222), mark43, mark222, template165, [
       (EN.Certificate.SharedKeys.v28942, maskMove314), (EN.Certificate.SharedKeys.v33856,
       maskMove670)]⟩,
     ⟨(blockIndex 43), (blockIndex 223), mark43, mark223, template165, [
       (EN.Certificate.SharedKeys.v28935, maskMove314), (EN.Certificate.SharedKeys.v33838,
       maskMove670)]⟩,
     ⟨(blockIndex 43), (blockIndex 224), mark43, mark224, template165, [
       (EN.Certificate.SharedKeys.v28948, maskMove313), (EN.Certificate.SharedKeys.v33863,
       maskMove669)]⟩,
     ⟨(blockIndex 43), (blockIndex 225), mark43, mark225, template165, [
       (EN.Certificate.SharedKeys.v28950, maskMove313), (EN.Certificate.SharedKeys.v33865,
       maskMove669)]⟩,
     ⟨(blockIndex 43), (blockIndex 226), mark43, mark226, template141, [
       (EN.Certificate.SharedKeys.v20809, maskMove346), (EN.Certificate.SharedKeys.v35679,
       maskMove706)]⟩,
     ⟨(blockIndex 43), (blockIndex 227), mark43, mark227, template141, [
       (EN.Certificate.SharedKeys.v20815, maskMove346), (EN.Certificate.SharedKeys.v35681,
       maskMove704)]⟩] (by checked_rfl)

end Representatives1856

namespace Representatives1888


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 228), mark43, mark228, template141, [
      (EN.Certificate.SharedKeys.v20818, maskMove346), (EN.Certificate.SharedKeys.v35682,
      maskMove704)]⟩,
     ⟨(blockIndex 43), (blockIndex 229), mark43, mark229, template141, [
       (EN.Certificate.SharedKeys.v20810, maskMove347), (EN.Certificate.SharedKeys.v35680,
       maskMove707)]⟩,
     ⟨(blockIndex 43), (blockIndex 230), mark43, mark230, template141, [
       (EN.Certificate.SharedKeys.v20816, maskMove346), (EN.Certificate.SharedKeys.v35682,
       maskMove706)]⟩,
     ⟨(blockIndex 43), (blockIndex 231), mark43, mark231, template141, [
       (EN.Certificate.SharedKeys.v20819, maskMove346), (EN.Certificate.SharedKeys.v35683,
       maskMove704)]⟩,
     ⟨(blockIndex 43), (blockIndex 232), mark43, mark232, template141, [
       (EN.Certificate.SharedKeys.v20817, maskMove346), (EN.Certificate.SharedKeys.v35679,
       maskMove704)]⟩,
     ⟨(blockIndex 43), (blockIndex 233), mark43, mark233, template141, [
       (EN.Certificate.SharedKeys.v20820, maskMove346), (EN.Certificate.SharedKeys.v35680,
       maskMove705)]⟩,
     ⟨(blockIndex 43), (blockIndex 234), mark43, mark234, template142, [
       (EN.Certificate.SharedKeys.v30488, maskMove350), (EN.Certificate.SharedKeys.v35709,
       maskMove711)]⟩,
     ⟨(blockIndex 43), (blockIndex 235), mark43, mark235, template142, [
       (EN.Certificate.SharedKeys.v30503, maskMove350), (EN.Certificate.SharedKeys.v35713,
       maskMove711)]⟩,
     ⟨(blockIndex 43), (blockIndex 236), mark43, mark236, template142, [
       (EN.Certificate.SharedKeys.v30506, maskMove350), (EN.Certificate.SharedKeys.v35714,
       maskMove711)]⟩,
     ⟨(blockIndex 43), (blockIndex 237), mark43, mark237, template142, [
       (EN.Certificate.SharedKeys.v30509, maskMove350), (EN.Certificate.SharedKeys.v35688,
       maskMove711)]⟩,
     ⟨(blockIndex 43), (blockIndex 238), mark43, mark238, template142, [
       (EN.Certificate.SharedKeys.v30494, maskMove350), (EN.Certificate.SharedKeys.v35715,
       maskMove711)]⟩,
     ⟨(blockIndex 43), (blockIndex 239), mark43, mark239, template142, [
       (EN.Certificate.SharedKeys.v30505, maskMove350), (EN.Certificate.SharedKeys.v35716,
       maskMove711)]⟩,
     ⟨(blockIndex 43), (blockIndex 240), mark43, mark240, template142, [
       (EN.Certificate.SharedKeys.v30508, maskMove350), (EN.Certificate.SharedKeys.v35717,
       maskMove711)]⟩,
     ⟨(blockIndex 43), (blockIndex 241), mark43, mark241, template142, [
       (EN.Certificate.SharedKeys.v30504, maskMove350), (EN.Certificate.SharedKeys.v35702,
       maskMove711)]⟩,
     ⟨(blockIndex 43), (blockIndex 242), mark43, mark242, template142, [
       (EN.Certificate.SharedKeys.v30507, maskMove350), (EN.Certificate.SharedKeys.v35703,
       maskMove712)]⟩,
     ⟨(blockIndex 43), (blockIndex 243), mark43, mark243, template143, [
       (EN.Certificate.SharedKeys.v30496, maskMove358), (EN.Certificate.SharedKeys.v35720,
       maskMove718)]⟩,
     ⟨(blockIndex 43), (blockIndex 244), mark43, mark244, template143, [
       (EN.Certificate.SharedKeys.v30515, maskMove358), (EN.Certificate.SharedKeys.v35722,
       maskMove718)]⟩,
     ⟨(blockIndex 43), (blockIndex 245), mark43, mark245, template143, [
       (EN.Certificate.SharedKeys.v30516, maskMove358), (EN.Certificate.SharedKeys.v35723,
       maskMove718)]⟩,
     ⟨(blockIndex 43), (blockIndex 246), mark43, mark246, template143, [
       (EN.Certificate.SharedKeys.v30490, maskMove358), (EN.Certificate.SharedKeys.v35711,
       maskMove718)]⟩,
     ⟨(blockIndex 43), (blockIndex 247), mark43, mark247, template143, [
       (EN.Certificate.SharedKeys.v30505, maskMove358), (EN.Certificate.SharedKeys.v35716,
       maskMove718)]⟩,
     ⟨(blockIndex 43), (blockIndex 248), mark43, mark248, template143, [
       (EN.Certificate.SharedKeys.v30508, maskMove359), (EN.Certificate.SharedKeys.v35717,
       maskMove719)]⟩,
     ⟨(blockIndex 43), (blockIndex 249), mark43, mark249, template143, [
       (EN.Certificate.SharedKeys.v30517, maskMove358), (EN.Certificate.SharedKeys.v35690,
       maskMove718)]⟩,
     ⟨(blockIndex 43), (blockIndex 250), mark43, mark250, template143, [
       (EN.Certificate.SharedKeys.v30511, maskMove358), (EN.Certificate.SharedKeys.v35705,
       maskMove718)]⟩,
     ⟨(blockIndex 43), (blockIndex 251), mark43, mark251, template143, [
       (EN.Certificate.SharedKeys.v30513, maskMove359), (EN.Certificate.SharedKeys.v35706,
       maskMove719)]⟩,
     ⟨(blockIndex 43), (blockIndex 252), mark43, mark252, template144, [
       (EN.Certificate.SharedKeys.v35147, maskMove362), (EN.Certificate.SharedKeys.v35747,
       maskMove723)]⟩,
     ⟨(blockIndex 43), (blockIndex 253), mark43, mark253, template144, [
       (EN.Certificate.SharedKeys.v35152, maskMove362), (EN.Certificate.SharedKeys.v35751,
       maskMove723)]⟩,
     ⟨(blockIndex 43), (blockIndex 254), mark43, mark254, template144, [
       (EN.Certificate.SharedKeys.v35153, maskMove362), (EN.Certificate.SharedKeys.v35752,
       maskMove723)]⟩,
     ⟨(blockIndex 43), (blockIndex 255), mark43, mark255, template144, [
       (EN.Certificate.SharedKeys.v35140, maskMove362), (EN.Certificate.SharedKeys.v35731,
       maskMove723)]⟩,
     ⟨(blockIndex 43), (blockIndex 256), mark43, mark256, template144, [
       (EN.Certificate.SharedKeys.v35149, maskMove363), (EN.Certificate.SharedKeys.v35749,
       maskMove725)]⟩,
     ⟨(blockIndex 43), (blockIndex 257), mark43, mark257, template144, [
       (EN.Certificate.SharedKeys.v35154, maskMove362), (EN.Certificate.SharedKeys.v35753,
       maskMove723)]⟩,
     ⟨(blockIndex 43), (blockIndex 258), mark43, mark258, template144, [
       (EN.Certificate.SharedKeys.v35155, maskMove362), (EN.Certificate.SharedKeys.v35754,
       maskMove723)]⟩,
     ⟨(blockIndex 43), (blockIndex 259), mark43, mark259, template144, [
       (EN.Certificate.SharedKeys.v35143, maskMove363), (EN.Certificate.SharedKeys.v35733,
       maskMove725)]⟩] (by checked_rfl)

end Representatives1888

end EN.Certificate.ReplayFlagActions.Block333
end
end
end
end
