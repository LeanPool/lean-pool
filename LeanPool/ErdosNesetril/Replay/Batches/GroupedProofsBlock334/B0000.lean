/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block334.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock334FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock334MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock334TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock334.B0000 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0000


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), mark0, mark0, template0, [
      (EN.Certificate.SharedKeys.v01751, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), mark0, mark1, template0, [
       (EN.Certificate.SharedKeys.v01759, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), mark0, mark7, template1, [
       (EN.Certificate.SharedKeys.v01755, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), mark0, mark8, template2, [
       (EN.Certificate.SharedKeys.v04372, maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), mark0, mark9, template1, [
       (EN.Certificate.SharedKeys.v01770, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), mark0, mark10, template2, [
       (EN.Certificate.SharedKeys.v04377, maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), mark0, mark15, template2, [
       (EN.Certificate.SharedKeys.v04383, maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), mark0, mark16, template1, [
       (EN.Certificate.SharedKeys.v01766, maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), mark0, mark17, template2, [
       (EN.Certificate.SharedKeys.v04388, maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), mark0, mark37, template3, [
       (EN.Certificate.SharedKeys.v04466, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 38), mark0, mark38, template3, [
       (EN.Certificate.SharedKeys.v04469, maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), mark0, mark41, template3, [
       (EN.Certificate.SharedKeys.v04469, maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), mark0, mark46, template4, [
       (EN.Certificate.SharedKeys.v01752, maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), mark0, mark47, template5, [
       (EN.Certificate.SharedKeys.v07474, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), mark0, mark48, template4, [
       (EN.Certificate.SharedKeys.v01763, maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), mark0, mark49, template5, [
       (EN.Certificate.SharedKeys.v07479, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), mark0, mark50, template4, [
       (EN.Certificate.SharedKeys.v01760, maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), mark0, mark51, template5, [
       (EN.Certificate.SharedKeys.v07485, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), mark0, mark60, template5, [
       (EN.Certificate.SharedKeys.v07492, maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), mark0, mark61, template6, [
       (EN.Certificate.SharedKeys.v07867, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), mark0, mark62, template6, [
       (EN.Certificate.SharedKeys.v07873, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), mark0, mark63, template6, [
       (EN.Certificate.SharedKeys.v07885, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), mark0, mark65, template6, [
       (EN.Certificate.SharedKeys.v07879, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), mark0, mark66, template6, [
       (EN.Certificate.SharedKeys.v07892, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), mark0, mark67, template6, [
       (EN.Certificate.SharedKeys.v07898, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), mark0, mark69, template6, [
       (EN.Certificate.SharedKeys.v07905, maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), mark0, mark79, template7, [
       (EN.Certificate.SharedKeys.v08137, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), mark0, mark80, template7, [
       (EN.Certificate.SharedKeys.v08141, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 81), mark0, mark81, template7, [
       (EN.Certificate.SharedKeys.v08147, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), mark0, mark83, template7, [
       (EN.Certificate.SharedKeys.v08141, maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), mark0, mark88, template7, [
       (EN.Certificate.SharedKeys.v08153, maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 132), mark0, mark132, template8, [
       (EN.Certificate.SharedKeys.v10971, maskMove57)]⟩] (by checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end Representatives0000

namespace Representatives0032


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 133), mark0, mark133, template8, [
      (EN.Certificate.SharedKeys.v10976, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 135), mark0, mark135, template8, [
       (EN.Certificate.SharedKeys.v10983, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 139), mark0, mark139, template8, [
       (EN.Certificate.SharedKeys.v10989, maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 141), mark0, mark141, template9, [
       (EN.Certificate.SharedKeys.v11256, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), mark0, mark142, template9, [
       (EN.Certificate.SharedKeys.v11268, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 144), mark0, mark144, template9, [
       (EN.Certificate.SharedKeys.v11275, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), mark0, mark145, template9, [
       (EN.Certificate.SharedKeys.v11262, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 146), mark0, mark146, template9, [
       (EN.Certificate.SharedKeys.v11281, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 148), mark0, mark148, template9, [
       (EN.Certificate.SharedKeys.v11288, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), mark0, mark149, template9, [
       (EN.Certificate.SharedKeys.v11294, maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 161), mark0, mark161, template10, [
       (EN.Certificate.SharedKeys.v11606, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 162), mark0, mark162, template10, [
       (EN.Certificate.SharedKeys.v11617, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 164), mark0, mark164, template10, [
       (EN.Certificate.SharedKeys.v11624, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 165), mark0, mark165, template10, [
       (EN.Certificate.SharedKeys.v11611, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 170), mark0, mark170, template10, [
       (EN.Certificate.SharedKeys.v11630, maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 295), mark0, mark295, template11, [
       (EN.Certificate.SharedKeys.v11772, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 296), mark0, mark296, template11, [
       (EN.Certificate.SharedKeys.v11776, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 302), mark0, mark302, template11, [
       (EN.Certificate.SharedKeys.v11782, maskMove96)]⟩,
     ⟨(blockIndex 0), (blockIndex 305), mark0, mark305, template12, [
       (EN.Certificate.SharedKeys.v11832, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 306), mark0, mark306, template12, [
       (EN.Certificate.SharedKeys.v11841, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 309), mark0, mark309, template12, [
       (EN.Certificate.SharedKeys.v11837, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 310), mark0, mark310, template12, [
       (EN.Certificate.SharedKeys.v11847, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 313), mark0, mark313, template12, [
       (EN.Certificate.SharedKeys.v11853, maskMove102)]⟩,
     ⟨(blockIndex 0), (blockIndex 327), mark0, mark327, template13, [
       (EN.Certificate.SharedKeys.v11904, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 328), mark0, mark328, template13, [
       (EN.Certificate.SharedKeys.v11912, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 331), mark0, mark331, template13, [
       (EN.Certificate.SharedKeys.v11908, maskMove116)]⟩,
     ⟨(blockIndex 0), (blockIndex 336), mark0, mark336, template13, [
       (EN.Certificate.SharedKeys.v11918, maskMove116)]⟩,
     ⟨(blockIndex 1), (blockIndex 1), mark1, mark1, template0, [
       (EN.Certificate.SharedKeys.v01775, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 2), mark1, mark2, template0, [
       (EN.Certificate.SharedKeys.v01791, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 4), mark1, mark4, template0, [
       (EN.Certificate.SharedKeys.v01807, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 5), mark1, mark5, template0, [
       (EN.Certificate.SharedKeys.v01819, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 7), mark1, mark7, template1, [
       (EN.Certificate.SharedKeys.v01770, maskMove0)]⟩] (by checked_rfl)

end Representatives0032

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0064


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 8), mark1, mark8, template2, [
      (EN.Certificate.SharedKeys.v04377, maskMove12)]⟩,
     ⟨(blockIndex 1), (blockIndex 9), mark1, mark9, template1, [
       (EN.Certificate.SharedKeys.v01786, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 10), mark1, mark10, template2, [
       (EN.Certificate.SharedKeys.v04394, maskMove12)]⟩,
     ⟨(blockIndex 1), (blockIndex 11), mark1, mark11, template1, [
       (EN.Certificate.SharedKeys.v01802, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 12), mark1, mark12, template2, [
       (EN.Certificate.SharedKeys.v04400, maskMove12)]⟩,
     ⟨(blockIndex 1), (blockIndex 15), mark1, mark15, template2, [
       (EN.Certificate.SharedKeys.v04406, maskMove12)]⟩,
     ⟨(blockIndex 1), (blockIndex 16), mark1, mark16, template1, [
       (EN.Certificate.SharedKeys.v01814, maskMove6)]⟩,
     ⟨(blockIndex 1), (blockIndex 17), mark1, mark17, template2, [
       (EN.Certificate.SharedKeys.v04412, maskMove12)]⟩,
     ⟨(blockIndex 1), (blockIndex 18), mark1, mark18, template1, [
       (EN.Certificate.SharedKeys.v01826, maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 19), mark1, mark19, template2, [
       (EN.Certificate.SharedKeys.v04418, maskMove12)]⟩,
     ⟨(blockIndex 1), (blockIndex 22), mark1, mark22, template14, [
       (EN.Certificate.SharedKeys.v01766, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 23), mark1, mark23, template15, [
       (EN.Certificate.SharedKeys.v04388, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 24), mark1, mark24, template14, [
       (EN.Certificate.SharedKeys.v01782, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 25), mark1, mark25, template15, [
       (EN.Certificate.SharedKeys.v04436, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 26), mark1, mark26, template14, [
       (EN.Certificate.SharedKeys.v01798, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 27), mark1, mark27, template15, [
       (EN.Certificate.SharedKeys.v04442, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 30), mark1, mark30, template14, [
       (EN.Certificate.SharedKeys.v01814, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 31), mark1, mark31, template15, [
       (EN.Certificate.SharedKeys.v04412, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 32), mark1, mark32, template14, [
       (EN.Certificate.SharedKeys.v01826, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 33), mark1, mark33, template15, [
       (EN.Certificate.SharedKeys.v04418, maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 36), mark1, mark36, template15, [
       (EN.Certificate.SharedKeys.v04430, maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 37), mark1, mark37, template3, [
       (EN.Certificate.SharedKeys.v04469, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 38), mark1, mark38, template3, [
       (EN.Certificate.SharedKeys.v04474, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 39), mark1, mark39, template3, [
       (EN.Certificate.SharedKeys.v04479, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 41), mark1, mark41, template3, [
       (EN.Certificate.SharedKeys.v04479, maskMove21)]⟩,
     ⟨(blockIndex 1), (blockIndex 42), mark1, mark42, template3, [
       (EN.Certificate.SharedKeys.v04484, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 43), mark1, mark43, template3, [
       (EN.Certificate.SharedKeys.v04488, maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 45), mark1, mark45, template3, [
       (EN.Certificate.SharedKeys.v04488, maskMove21)]⟩,
     ⟨(blockIndex 1), (blockIndex 46), mark1, mark46, template4, [
       (EN.Certificate.SharedKeys.v01763, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 47), mark1, mark47, template5, [
       (EN.Certificate.SharedKeys.v07479, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 48), mark1, mark48, template4, [
       (EN.Certificate.SharedKeys.v01779, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 49), mark1, mark49, template5, [
       (EN.Certificate.SharedKeys.v07497, maskMove32)]⟩] (by checked_rfl)

end Representatives0064

namespace Representatives0096


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 50), mark1, mark50, template4, [
      (EN.Certificate.SharedKeys.v01794, maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 51), mark1, mark51, template5, [
       (EN.Certificate.SharedKeys.v07503, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 54), mark1, mark54, template4, [
       (EN.Certificate.SharedKeys.v01811, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 55), mark1, mark55, template5, [
       (EN.Certificate.SharedKeys.v07510, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 56), mark1, mark56, template4, [
       (EN.Certificate.SharedKeys.v01822, maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 57), mark1, mark57, template5, [
       (EN.Certificate.SharedKeys.v07515, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 60), mark1, mark60, template5, [
       (EN.Certificate.SharedKeys.v07522, maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 61), mark1, mark61, template6, [
       (EN.Certificate.SharedKeys.v07873, maskMove35)]⟩,
     ⟨(blockIndex 1), (blockIndex 62), mark1, mark62, template6, [
       (EN.Certificate.SharedKeys.v07911, maskMove35)]⟩,
     ⟨(blockIndex 1), (blockIndex 63), mark1, mark63, template6, [
       (EN.Certificate.SharedKeys.v07923, maskMove35)]⟩,
     ⟨(blockIndex 1), (blockIndex 65), mark1, mark65, template6, [
       (EN.Certificate.SharedKeys.v07917, maskMove35)]⟩,
     ⟨(blockIndex 1), (blockIndex 66), mark1, mark66, template6, [
       (EN.Certificate.SharedKeys.v07930, maskMove35)]⟩,
     ⟨(blockIndex 1), (blockIndex 67), mark1, mark67, template6, [
       (EN.Certificate.SharedKeys.v07936, maskMove35)]⟩,
     ⟨(blockIndex 1), (blockIndex 69), mark1, mark69, template6, [
       (EN.Certificate.SharedKeys.v07943, maskMove35)]⟩,
     ⟨(blockIndex 1), (blockIndex 70), mark1, mark70, template16, [
       (EN.Certificate.SharedKeys.v07892, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 71), mark1, mark71, template16, [
       (EN.Certificate.SharedKeys.v08022, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 72), mark1, mark72, template16, [
       (EN.Certificate.SharedKeys.v08028, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 74), mark1, mark74, template16, [
       (EN.Certificate.SharedKeys.v07930, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 75), mark1, mark75, template16, [
       (EN.Certificate.SharedKeys.v07994, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 77), mark1, mark77, template16, [
       (EN.Certificate.SharedKeys.v07962, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 78), mark1, mark78, template16, [
       (EN.Certificate.SharedKeys.v08035, maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 79), mark1, mark79, template7, [
       (EN.Certificate.SharedKeys.v08141, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 80), mark1, mark80, template7, [
       (EN.Certificate.SharedKeys.v08157, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 81), mark1, mark81, template7, [
       (EN.Certificate.SharedKeys.v08168, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 83), mark1, mark83, template7, [
       (EN.Certificate.SharedKeys.v08163, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 84), mark1, mark84, template7, [
       (EN.Certificate.SharedKeys.v08175, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 85), mark1, mark85, template7, [
       (EN.Certificate.SharedKeys.v08184, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 87), mark1, mark87, template7, [
       (EN.Certificate.SharedKeys.v08180, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 88), mark1, mark88, template7, [
       (EN.Certificate.SharedKeys.v08191, maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 89), mark1, mark89, template17, [
       (EN.Certificate.SharedKeys.v01760, maskMove1)]⟩,
     ⟨(blockIndex 1), (blockIndex 90), mark1, mark90, template18, [
       (EN.Certificate.SharedKeys.v07485, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 91), mark1, mark91, template17, [
       (EN.Certificate.SharedKeys.v01776, maskMove1)]⟩] (by checked_rfl)

end Representatives0096

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0128


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 92), mark1, mark92, template18, [
      (EN.Certificate.SharedKeys.v07528, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 93), mark1, mark93, template17, [
       (EN.Certificate.SharedKeys.v01794, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 94), mark1, mark94, template18, [
       (EN.Certificate.SharedKeys.v07503, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 95), mark1, mark95, template17, [
       (EN.Certificate.SharedKeys.v01792, maskMove1)]⟩,
     ⟨(blockIndex 1), (blockIndex 96), mark1, mark96, template18, [
       (EN.Certificate.SharedKeys.v07535, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 97), mark1, mark97, template17, [
       (EN.Certificate.SharedKeys.v01808, maskMove1)]⟩,
     ⟨(blockIndex 1), (blockIndex 98), mark1, mark98, template18, [
       (EN.Certificate.SharedKeys.v07541, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 99), mark1, mark99, template17, [
       (EN.Certificate.SharedKeys.v01822, maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 100), mark1, mark100, template18, [
       (EN.Certificate.SharedKeys.v07515, maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 101), mark1, mark101, template17, [
       (EN.Certificate.SharedKeys.v01820, maskMove1)]⟩,
     ⟨(blockIndex 1), (blockIndex 102), mark1, mark102, template18, [
       (EN.Certificate.SharedKeys.v07547, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 103), mark1, mark103, template18, [
       (EN.Certificate.SharedKeys.v07552, maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 104), mark1, mark104, template19, [
       (EN.Certificate.SharedKeys.v07885, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 105), mark1, mark105, template19, [
       (EN.Certificate.SharedKeys.v07981, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 106), mark1, mark106, template19, [
       (EN.Certificate.SharedKeys.v07923, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 107), mark1, mark107, template19, [
       (EN.Certificate.SharedKeys.v07988, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 108), mark1, mark108, template19, [
       (EN.Certificate.SharedKeys.v07955, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 109), mark1, mark109, template19, [
       (EN.Certificate.SharedKeys.v08001, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 110), mark1, mark110, template19, [
       (EN.Certificate.SharedKeys.v07994, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 111), mark1, mark111, template19, [
       (EN.Certificate.SharedKeys.v08008, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 112), mark1, mark112, template19, [
       (EN.Certificate.SharedKeys.v08015, maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 113), mark1, mark113, template20, [
       (EN.Certificate.SharedKeys.v07898, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 114), mark1, mark114, template20, [
       (EN.Certificate.SharedKeys.v08041, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 115), mark1, mark115, template20, [
       (EN.Certificate.SharedKeys.v08028, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 116), mark1, mark116, template20, [
       (EN.Certificate.SharedKeys.v08048, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 117), mark1, mark117, template20, [
       (EN.Certificate.SharedKeys.v08001, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 118), mark1, mark118, template20, [
       (EN.Certificate.SharedKeys.v07936, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 119), mark1, mark119, template20, [
       (EN.Certificate.SharedKeys.v08008, maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 120), mark1, mark120, template20, [
       (EN.Certificate.SharedKeys.v07968, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 121), mark1, mark121, template20, [
       (EN.Certificate.SharedKeys.v08054, maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 122), mark1, mark122, template21, [
       (EN.Certificate.SharedKeys.v08147, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 123), mark1, mark123, template21, [
       (EN.Certificate.SharedKeys.v08197, maskMove50)]⟩] (by checked_rfl)

end Representatives0128

namespace Representatives0160


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 124), mark1, mark124, template21, [
      (EN.Certificate.SharedKeys.v08168, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 125), mark1, mark125, template21, [
       (EN.Certificate.SharedKeys.v08203, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 126), mark1, mark126, template21, [
       (EN.Certificate.SharedKeys.v08168, maskMove51)]⟩,
     ⟨(blockIndex 1), (blockIndex 127), mark1, mark127, template21, [
       (EN.Certificate.SharedKeys.v08208, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 128), mark1, mark128, template21, [
       (EN.Certificate.SharedKeys.v08184, maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 129), mark1, mark129, template21, [
       (EN.Certificate.SharedKeys.v08213, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 130), mark1, mark130, template21, [
       (EN.Certificate.SharedKeys.v08184, maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 131), mark1, mark131, template21, [
       (EN.Certificate.SharedKeys.v08217, maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 132), mark1, mark132, template8, [
       (EN.Certificate.SharedKeys.v10976, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 133), mark1, mark133, template8, [
       (EN.Certificate.SharedKeys.v10995, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 134), mark1, mark134, template8, [
       (EN.Certificate.SharedKeys.v11002, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 135), mark1, mark135, template8, [
       (EN.Certificate.SharedKeys.v11008, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 136), mark1, mark136, template8, [
       (EN.Certificate.SharedKeys.v11015, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 137), mark1, mark137, template8, [
       (EN.Certificate.SharedKeys.v11021, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 138), mark1, mark138, template8, [
       (EN.Certificate.SharedKeys.v11026, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 139), mark1, mark139, template8, [
       (EN.Certificate.SharedKeys.v11033, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 140), mark1, mark140, template8, [
       (EN.Certificate.SharedKeys.v11040, maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 141), mark1, mark141, template9, [
       (EN.Certificate.SharedKeys.v11268, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 142), mark1, mark142, template9, [
       (EN.Certificate.SharedKeys.v11340, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 143), mark1, mark143, template9, [
       (EN.Certificate.SharedKeys.v11347, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 144), mark1, mark144, template9, [
       (EN.Certificate.SharedKeys.v11353, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 145), mark1, mark145, template9, [
       (EN.Certificate.SharedKeys.v11307, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 146), mark1, mark146, template9, [
       (EN.Certificate.SharedKeys.v11360, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 147), mark1, mark147, template9, [
       (EN.Certificate.SharedKeys.v11367, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 148), mark1, mark148, template9, [
       (EN.Certificate.SharedKeys.v11374, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 149), mark1, mark149, template9, [
       (EN.Certificate.SharedKeys.v11381, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 150), mark1, mark150, template9, [
       (EN.Certificate.SharedKeys.v11388, maskMove61)]⟩,
     ⟨(blockIndex 1), (blockIndex 151), mark1, mark151, template22, [
       (EN.Certificate.SharedKeys.v11281, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 152), mark1, mark152, template22, [
       (EN.Certificate.SharedKeys.v11421, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 153), mark1, mark153, template22, [
       (EN.Certificate.SharedKeys.v11428, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 154), mark1, mark154, template22, [
       (EN.Certificate.SharedKeys.v11434, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 155), mark1, mark155, template22, [
       (EN.Certificate.SharedKeys.v11360, maskMove63)]⟩] (by checked_rfl)

end Representatives0160

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0192


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 156), mark1, mark156, template22, [
      (EN.Certificate.SharedKeys.v11367, maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 157), mark1, mark157, template22, [
       (EN.Certificate.SharedKeys.v11401, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 158), mark1, mark158, template22, [
       (EN.Certificate.SharedKeys.v11320, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 159), mark1, mark159, template22, [
       (EN.Certificate.SharedKeys.v11441, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 160), mark1, mark160, template22, [
       (EN.Certificate.SharedKeys.v11448, maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 161), mark1, mark161, template10, [
       (EN.Certificate.SharedKeys.v11617, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 162), mark1, mark162, template10, [
       (EN.Certificate.SharedKeys.v11680, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 163), mark1, mark163, template10, [
       (EN.Certificate.SharedKeys.v11687, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 164), mark1, mark164, template10, [
       (EN.Certificate.SharedKeys.v11693, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 165), mark1, mark165, template10, [
       (EN.Certificate.SharedKeys.v11642, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 166), mark1, mark166, template10, [
       (EN.Certificate.SharedKeys.v11700, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 167), mark1, mark167, template10, [
       (EN.Certificate.SharedKeys.v11706, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 168), mark1, mark168, template10, [
       (EN.Certificate.SharedKeys.v11711, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 169), mark1, mark169, template10, [
       (EN.Certificate.SharedKeys.v11660, maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 170), mark1, mark170, template10, [
       (EN.Certificate.SharedKeys.v11718, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 171), mark1, mark171, template10, [
       (EN.Certificate.SharedKeys.v11725, maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 255), mark1, mark255, template23, [
       (EN.Certificate.SharedKeys.v10983, maskMove89)]⟩,
     ⟨(blockIndex 1), (blockIndex 256), mark1, mark256, template23, [
       (EN.Certificate.SharedKeys.v11047, maskMove89)]⟩,
     ⟨(blockIndex 1), (blockIndex 257), mark1, mark257, template23, [
       (EN.Certificate.SharedKeys.v11008, maskMove89)]⟩,
     ⟨(blockIndex 1), (blockIndex 259), mark1, mark259, template23, [
       (EN.Certificate.SharedKeys.v11053, maskMove89)]⟩,
     ⟨(blockIndex 1), (blockIndex 260), mark1, mark260, template23, [
       (EN.Certificate.SharedKeys.v11026, maskMove90)]⟩,
     ⟨(blockIndex 1), (blockIndex 262), mark1, mark262, template23, [
       (EN.Certificate.SharedKeys.v11058, maskMove89)]⟩,
     ⟨(blockIndex 1), (blockIndex 264), mark1, mark264, template24, [
       (EN.Certificate.SharedKeys.v11275, maskMove91)]⟩,
     ⟨(blockIndex 1), (blockIndex 265), mark1, mark265, template24, [
       (EN.Certificate.SharedKeys.v11395, maskMove91)]⟩,
     ⟨(blockIndex 1), (blockIndex 266), mark1, mark266, template24, [
       (EN.Certificate.SharedKeys.v11353, maskMove91)]⟩,
     ⟨(blockIndex 1), (blockIndex 268), mark1, mark268, template24, [
       (EN.Certificate.SharedKeys.v11314, maskMove91)]⟩,
     ⟨(blockIndex 1), (blockIndex 269), mark1, mark269, template24, [
       (EN.Certificate.SharedKeys.v11408, maskMove91)]⟩,
     ⟨(blockIndex 1), (blockIndex 270), mark1, mark270, template24, [
       (EN.Certificate.SharedKeys.v11401, maskMove91)]⟩,
     ⟨(blockIndex 1), (blockIndex 272), mark1, mark272, template24, [
       (EN.Certificate.SharedKeys.v11414, maskMove91)]⟩,
     ⟨(blockIndex 1), (blockIndex 274), mark1, mark274, template25, [
       (EN.Certificate.SharedKeys.v11288, maskMove92)]⟩,
     ⟨(blockIndex 1), (blockIndex 275), mark1, mark275, template25, [
       (EN.Certificate.SharedKeys.v11455, maskMove92)]⟩,
     ⟨(blockIndex 1), (blockIndex 276), mark1, mark276, template25, [
       (EN.Certificate.SharedKeys.v11434, maskMove92)]⟩] (by checked_rfl)

end Representatives0192

namespace Representatives0224


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 278), mark1, mark278, template25, [
      (EN.Certificate.SharedKeys.v11408, maskMove92)]⟩,
     ⟨(blockIndex 1), (blockIndex 279), mark1, mark279, template25, [
       (EN.Certificate.SharedKeys.v11374, maskMove92)]⟩,
     ⟨(blockIndex 1), (blockIndex 281), mark1, mark281, template25, [
       (EN.Certificate.SharedKeys.v11327, maskMove92)]⟩,
     ⟨(blockIndex 1), (blockIndex 282), mark1, mark282, template25, [
       (EN.Certificate.SharedKeys.v11461, maskMove92)]⟩,
     ⟨(blockIndex 1), (blockIndex 284), mark1, mark284, template26, [
       (EN.Certificate.SharedKeys.v11624, maskMove94)]⟩,
     ⟨(blockIndex 1), (blockIndex 285), mark1, mark285, template26, [
       (EN.Certificate.SharedKeys.v11732, maskMove94)]⟩,
     ⟨(blockIndex 1), (blockIndex 286), mark1, mark286, template26, [
       (EN.Certificate.SharedKeys.v11693, maskMove94)]⟩,
     ⟨(blockIndex 1), (blockIndex 288), mark1, mark288, template26, [
       (EN.Certificate.SharedKeys.v11649, maskMove94)]⟩,
     ⟨(blockIndex 1), (blockIndex 289), mark1, mark289, template26, [
       (EN.Certificate.SharedKeys.v11738, maskMove94)]⟩,
     ⟨(blockIndex 1), (blockIndex 290), mark1, mark290, template26, [
       (EN.Certificate.SharedKeys.v11711, maskMove95)]⟩,
     ⟨(blockIndex 1), (blockIndex 292), mark1, mark292, template26, [
       (EN.Certificate.SharedKeys.v11667, maskMove95)]⟩,
     ⟨(blockIndex 1), (blockIndex 293), mark1, mark293, template26, [
       (EN.Certificate.SharedKeys.v11743, maskMove94)]⟩,
     ⟨(blockIndex 1), (blockIndex 295), mark1, mark295, template11, [
       (EN.Certificate.SharedKeys.v11776, maskMove96)]⟩,
     ⟨(blockIndex 1), (blockIndex 296), mark1, mark296, template11, [
       (EN.Certificate.SharedKeys.v11787, maskMove96)]⟩,
     ⟨(blockIndex 1), (blockIndex 297), mark1, mark297, template11, [
       (EN.Certificate.SharedKeys.v11793, maskMove96)]⟩,
     ⟨(blockIndex 1), (blockIndex 299), mark1, mark299, template11, [
       (EN.Certificate.SharedKeys.v11799, maskMove96)]⟩,
     ⟨(blockIndex 1), (blockIndex 300), mark1, mark300, template11, [
       (EN.Certificate.SharedKeys.v11804, maskMove96)]⟩,
     ⟨(blockIndex 1), (blockIndex 302), mark1, mark302, template11, [
       (EN.Certificate.SharedKeys.v11809, maskMove96)]⟩,
     ⟨(blockIndex 1), (blockIndex 303), mark1, mark303, template11, [
       (EN.Certificate.SharedKeys.v11815, maskMove96)]⟩,
     ⟨(blockIndex 1), (blockIndex 305), mark1, mark305, template12, [
       (EN.Certificate.SharedKeys.v11841, maskMove102)]⟩,
     ⟨(blockIndex 1), (blockIndex 306), mark1, mark306, template12, [
       (EN.Certificate.SharedKeys.v11859, maskMove102)]⟩,
     ⟨(blockIndex 1), (blockIndex 307), mark1, mark307, template12, [
       (EN.Certificate.SharedKeys.v11864, maskMove102)]⟩,
     ⟨(blockIndex 1), (blockIndex 309), mark1, mark309, template12, [
       (EN.Certificate.SharedKeys.v11841, maskMove106)]⟩,
     ⟨(blockIndex 1), (blockIndex 310), mark1, mark310, template12, [
       (EN.Certificate.SharedKeys.v11869, maskMove102)]⟩,
     ⟨(blockIndex 1), (blockIndex 311), mark1, mark311, template12, [
       (EN.Certificate.SharedKeys.v11875, maskMove102)]⟩,
     ⟨(blockIndex 1), (blockIndex 313), mark1, mark313, template12, [
       (EN.Certificate.SharedKeys.v11869, maskMove106)]⟩,
     ⟨(blockIndex 1), (blockIndex 314), mark1, mark314, template12, [
       (EN.Certificate.SharedKeys.v11875, maskMove106)]⟩,
     ⟨(blockIndex 1), (blockIndex 316), mark1, mark316, template27, [
       (EN.Certificate.SharedKeys.v11847, maskMove109)]⟩,
     ⟨(blockIndex 1), (blockIndex 317), mark1, mark317, template27, [
       (EN.Certificate.SharedKeys.v11882, maskMove109)]⟩,
     ⟨(blockIndex 1), (blockIndex 318), mark1, mark318, template27, [
       (EN.Certificate.SharedKeys.v11888, maskMove109)]⟩,
     ⟨(blockIndex 1), (blockIndex 320), mark1, mark320, template27, [
       (EN.Certificate.SharedKeys.v11869, maskMove109)]⟩,
     ⟨(blockIndex 1), (blockIndex 321), mark1, mark321, template27, [
       (EN.Certificate.SharedKeys.v11875, maskMove110)]⟩] (by checked_rfl)

end Representatives0224

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0256


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 323), mark1, mark323, template27, [
      (EN.Certificate.SharedKeys.v11853, maskMove113)]⟩,
     ⟨(blockIndex 1), (blockIndex 324), mark1, mark324, template27, [
       (EN.Certificate.SharedKeys.v11894, maskMove109)]⟩,
     ⟨(blockIndex 1), (blockIndex 325), mark1, mark325, template27, [
       (EN.Certificate.SharedKeys.v11899, maskMove109)]⟩,
     ⟨(blockIndex 1), (blockIndex 327), mark1, mark327, template13, [
       (EN.Certificate.SharedKeys.v11912, maskMove116)]⟩,
     ⟨(blockIndex 1), (blockIndex 328), mark1, mark328, template13, [
       (EN.Certificate.SharedKeys.v11923, maskMove116)]⟩,
     ⟨(blockIndex 1), (blockIndex 329), mark1, mark329, template13, [
       (EN.Certificate.SharedKeys.v11928, maskMove116)]⟩,
     ⟨(blockIndex 1), (blockIndex 331), mark1, mark331, template13, [
       (EN.Certificate.SharedKeys.v11912, maskMove120)]⟩,
     ⟨(blockIndex 1), (blockIndex 332), mark1, mark332, template13, [
       (EN.Certificate.SharedKeys.v11933, maskMove116)]⟩,
     ⟨(blockIndex 1), (blockIndex 333), mark1, mark333, template13, [
       (EN.Certificate.SharedKeys.v11938, maskMove116)]⟩,
     ⟨(blockIndex 1), (blockIndex 335), mark1, mark335, template13, [
       (EN.Certificate.SharedKeys.v11918, maskMove128)]⟩,
     ⟨(blockIndex 1), (blockIndex 336), mark1, mark336, template13, [
       (EN.Certificate.SharedKeys.v11933, maskMove120)]⟩,
     ⟨(blockIndex 1), (blockIndex 337), mark1, mark337, template13, [
       (EN.Certificate.SharedKeys.v11938, maskMove120)]⟩,
     ⟨(blockIndex 7), (blockIndex 7), mark7, mark7, template28, [
       (EN.Certificate.SharedKeys.v01757, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 8), mark7, mark8, template29, [
       (EN.Certificate.SharedKeys.v04376, maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), mark7, mark9, template28, [
       (EN.Certificate.SharedKeys.v01774, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 10), mark7, mark10, template29, [
       (EN.Certificate.SharedKeys.v04382, maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 15), mark7, mark15, template29, [
       (EN.Certificate.SharedKeys.v04387, maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 16), mark7, mark16, template28, [
       (EN.Certificate.SharedKeys.v01769, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 17), mark7, mark17, template29, [
       (EN.Certificate.SharedKeys.v04393, maskMove12)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), mark7, mark22, template30, [
       (EN.Certificate.SharedKeys.v01758, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 23), mark7, mark23, template31, [
       (EN.Certificate.SharedKeys.v04375, maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 24), mark7, mark24, template30, [
       (EN.Certificate.SharedKeys.v01773, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 25), mark7, mark25, template31, [
       (EN.Certificate.SharedKeys.v04392, maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 30), mark7, mark30, template30, [
       (EN.Certificate.SharedKeys.v01773, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 31), mark7, mark31, template31, [
       (EN.Certificate.SharedKeys.v04381, maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), mark7, mark36, template31, [
       (EN.Certificate.SharedKeys.v04386, maskMove18)]⟩,
     ⟨(blockIndex 7), (blockIndex 37), mark7, mark37, template32, [
       (EN.Certificate.SharedKeys.v04468, maskMove28)]⟩,
     ⟨(blockIndex 7), (blockIndex 38), mark7, mark38, template32, [
       (EN.Certificate.SharedKeys.v04473, maskMove20)]⟩,
     ⟨(blockIndex 7), (blockIndex 41), mark7, mark41, template32, [
       (EN.Certificate.SharedKeys.v04473, maskMove25)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), mark7, mark42, template32, [
       (EN.Certificate.SharedKeys.v04472, maskMove28)]⟩,
     ⟨(blockIndex 7), (blockIndex 45), mark7, mark45, template32, [
       (EN.Certificate.SharedKeys.v04472, maskMove31)]⟩,
     ⟨(blockIndex 7), (blockIndex 46), mark7, mark46, template33, [
       (EN.Certificate.SharedKeys.v01756, maskMove11)]⟩] (by checked_rfl)

end Representatives0256

namespace Representatives0288


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 47), mark7, mark47, template34, [
      (EN.Certificate.SharedKeys.v07478, maskMove34)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), mark7, mark48, template33, [
       (EN.Certificate.SharedKeys.v01772, maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), mark7, mark49, template34, [
       (EN.Certificate.SharedKeys.v07484, maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 50), mark7, mark50, template33, [
       (EN.Certificate.SharedKeys.v01771, maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 51), mark7, mark51, template34, [
       (EN.Certificate.SharedKeys.v07491, maskMove32)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), mark7, mark54, template33, [
       (EN.Certificate.SharedKeys.v01768, maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 55), mark7, mark55, template34, [
       (EN.Certificate.SharedKeys.v07483, maskMove34)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), mark7, mark56, template33, [
       (EN.Certificate.SharedKeys.v01767, maskMove10)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), mark7, mark57, template34, [
       (EN.Certificate.SharedKeys.v07490, maskMove34)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), mark7, mark60, template34, [
       (EN.Certificate.SharedKeys.v07496, maskMove34)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), mark7, mark61, template35, [
       (EN.Certificate.SharedKeys.v07872, maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 62), mark7, mark62, template35, [
       (EN.Certificate.SharedKeys.v07878, maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 63), mark7, mark63, template35, [
       (EN.Certificate.SharedKeys.v07891, maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), mark7, mark65, template35, [
       (EN.Certificate.SharedKeys.v07884, maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 66), mark7, mark66, template35, [
       (EN.Certificate.SharedKeys.v07897, maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), mark7, mark67, template35, [
       (EN.Certificate.SharedKeys.v07904, maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 69), mark7, mark69, template35, [
       (EN.Certificate.SharedKeys.v07910, maskMove35)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), mark7, mark70, template36, [
       (EN.Certificate.SharedKeys.v07871, maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 71), mark7, mark71, template36, [
       (EN.Certificate.SharedKeys.v07896, maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), mark7, mark72, template36, [
       (EN.Certificate.SharedKeys.v07903, maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 74), mark7, mark74, template36, [
       (EN.Certificate.SharedKeys.v07877, maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 75), mark7, mark75, template36, [
       (EN.Certificate.SharedKeys.v07890, maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), mark7, mark77, template36, [
       (EN.Certificate.SharedKeys.v07883, maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 78), mark7, mark78, template36, [
       (EN.Certificate.SharedKeys.v07909, maskMove36)]⟩,
     ⟨(blockIndex 7), (blockIndex 79), mark7, mark79, template37, [
       (EN.Certificate.SharedKeys.v08140, maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 80), mark7, mark80, template37, [
       (EN.Certificate.SharedKeys.v08146, maskMove38)]⟩,
     ⟨(blockIndex 7), (blockIndex 81), mark7, mark81, template37, [
       (EN.Certificate.SharedKeys.v08152, maskMove38)]⟩,
     ⟨(blockIndex 7), (blockIndex 83), mark7, mark83, template37, [
       (EN.Certificate.SharedKeys.v08146, maskMove39)]⟩,
     ⟨(blockIndex 7), (blockIndex 84), mark7, mark84, template37, [
       (EN.Certificate.SharedKeys.v08145, maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 85), mark7, mark85, template37, [
       (EN.Certificate.SharedKeys.v08151, maskMove40)]⟩,
     ⟨(blockIndex 7), (blockIndex 87), mark7, mark87, template37, [
       (EN.Certificate.SharedKeys.v08145, maskMove41)]⟩,
     ⟨(blockIndex 7), (blockIndex 88), mark7, mark88, template37, [
       (EN.Certificate.SharedKeys.v08156, maskMove40)]⟩] (by checked_rfl)

end Representatives0288

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0320


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 132), mark7, mark132, template38, [
      (EN.Certificate.SharedKeys.v10975, maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), mark7, mark133, template38, [
       (EN.Certificate.SharedKeys.v10982, maskMove57)]⟩,
     ⟨(blockIndex 7), (blockIndex 135), mark7, mark135, template38, [
       (EN.Certificate.SharedKeys.v10988, maskMove57)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), mark7, mark136, template38, [
       (EN.Certificate.SharedKeys.v10981, maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), mark7, mark138, template38, [
       (EN.Certificate.SharedKeys.v10987, maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), mark7, mark139, template38, [
       (EN.Certificate.SharedKeys.v10994, maskMove59)]⟩,
     ⟨(blockIndex 7), (blockIndex 141), mark7, mark141, template39, [
       (EN.Certificate.SharedKeys.v11261, maskMove61)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), mark7, mark142, template39, [
       (EN.Certificate.SharedKeys.v11274, maskMove61)]⟩,
     ⟨(blockIndex 7), (blockIndex 144), mark7, mark144, template39, [
       (EN.Certificate.SharedKeys.v11280, maskMove61)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), mark7, mark145, template39, [
       (EN.Certificate.SharedKeys.v11267, maskMove61)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), mark7, mark146, template39, [
       (EN.Certificate.SharedKeys.v11287, maskMove61)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), mark7, mark148, template39, [
       (EN.Certificate.SharedKeys.v11293, maskMove61)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), mark7, mark149, template39, [
       (EN.Certificate.SharedKeys.v11300, maskMove61)]⟩,
     ⟨(blockIndex 7), (blockIndex 151), mark7, mark151, template40, [
       (EN.Certificate.SharedKeys.v11260, maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), mark7, mark152, template40, [
       (EN.Certificate.SharedKeys.v11286, maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 154), mark7, mark154, template40, [
       (EN.Certificate.SharedKeys.v11292, maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), mark7, mark155, template40, [
       (EN.Certificate.SharedKeys.v11273, maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 157), mark7, mark157, template40, [
       (EN.Certificate.SharedKeys.v11279, maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 158), mark7, mark158, template40, [
       (EN.Certificate.SharedKeys.v11266, maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 159), mark7, mark159, template40, [
       (EN.Certificate.SharedKeys.v11299, maskMove63)]⟩,
     ⟨(blockIndex 7), (blockIndex 161), mark7, mark161, template41, [
       (EN.Certificate.SharedKeys.v11610, maskMove67)]⟩,
     ⟨(blockIndex 7), (blockIndex 162), mark7, mark162, template41, [
       (EN.Certificate.SharedKeys.v11623, maskMove65)]⟩,
     ⟨(blockIndex 7), (blockIndex 164), mark7, mark164, template41, [
       (EN.Certificate.SharedKeys.v11629, maskMove65)]⟩,
     ⟨(blockIndex 7), (blockIndex 165), mark7, mark165, template41, [
       (EN.Certificate.SharedKeys.v11616, maskMove65)]⟩,
     ⟨(blockIndex 7), (blockIndex 166), mark7, mark166, template41, [
       (EN.Certificate.SharedKeys.v11622, maskMove67)]⟩,
     ⟨(blockIndex 7), (blockIndex 168), mark7, mark168, template41, [
       (EN.Certificate.SharedKeys.v11628, maskMove67)]⟩,
     ⟨(blockIndex 7), (blockIndex 169), mark7, mark169, template41, [
       (EN.Certificate.SharedKeys.v11615, maskMove67)]⟩,
     ⟨(blockIndex 7), (blockIndex 170), mark7, mark170, template41, [
       (EN.Certificate.SharedKeys.v11635, maskMove67)]⟩,
     ⟨(blockIndex 7), (blockIndex 295), mark7, mark295, template42, [
       (EN.Certificate.SharedKeys.v11775, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 296), mark7, mark296, template42, [
       (EN.Certificate.SharedKeys.v11781, maskMove96)]⟩,
     ⟨(blockIndex 7), (blockIndex 299), mark7, mark299, template42, [
       (EN.Certificate.SharedKeys.v11780, maskMove100)]⟩,
     ⟨(blockIndex 7), (blockIndex 302), mark7, mark302, template42, [
       (EN.Certificate.SharedKeys.v11786, maskMove100)]⟩] (by checked_rfl)

end Representatives0320

namespace Representatives0352


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 305), mark7, mark305, template43, [
      (EN.Certificate.SharedKeys.v11836, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 306), mark7, mark306, template43, [
       (EN.Certificate.SharedKeys.v11846, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 309), mark7, mark309, template43, [
       (EN.Certificate.SharedKeys.v11840, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 310), mark7, mark310, template43, [
       (EN.Certificate.SharedKeys.v11852, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 313), mark7, mark313, template43, [
       (EN.Certificate.SharedKeys.v11858, maskMove102)]⟩,
     ⟨(blockIndex 7), (blockIndex 316), mark7, mark316, template44, [
       (EN.Certificate.SharedKeys.v11835, maskMove109)]⟩,
     ⟨(blockIndex 7), (blockIndex 317), mark7, mark317, template44, [
       (EN.Certificate.SharedKeys.v11851, maskMove109)]⟩,
     ⟨(blockIndex 7), (blockIndex 320), mark7, mark320, template44, [
       (EN.Certificate.SharedKeys.v11845, maskMove109)]⟩,
     ⟨(blockIndex 7), (blockIndex 323), mark7, mark323, template44, [
       (EN.Certificate.SharedKeys.v11839, maskMove113)]⟩,
     ⟨(blockIndex 7), (blockIndex 324), mark7, mark324, template44, [
       (EN.Certificate.SharedKeys.v11857, maskMove109)]⟩,
     ⟨(blockIndex 7), (blockIndex 327), mark7, mark327, template45, [
       (EN.Certificate.SharedKeys.v11907, maskMove123)]⟩,
     ⟨(blockIndex 7), (blockIndex 328), mark7, mark328, template45, [
       (EN.Certificate.SharedKeys.v11917, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 331), mark7, mark331, template45, [
       (EN.Certificate.SharedKeys.v11911, maskMove116)]⟩,
     ⟨(blockIndex 7), (blockIndex 332), mark7, mark332, template45, [
       (EN.Certificate.SharedKeys.v11916, maskMove123)]⟩,
     ⟨(blockIndex 7), (blockIndex 335), mark7, mark335, template45, [
       (EN.Certificate.SharedKeys.v11910, maskMove127)]⟩,
     ⟨(blockIndex 7), (blockIndex 336), mark7, mark336, template45, [
       (EN.Certificate.SharedKeys.v11922, maskMove123)]⟩,
     ⟨(blockIndex 8), (blockIndex 8), mark8, mark8, template46, [
       (EN.Certificate.SharedKeys.v16075, maskMove131), (EN.Certificate.SharedKeys.v17497,
       maskMove509)]⟩,
     ⟨(blockIndex 8), (blockIndex 9), mark8, mark9, template47, [
       (EN.Certificate.SharedKeys.v04382, maskMove12)]⟩,
     ⟨(blockIndex 8), (blockIndex 10), mark8, mark10, template46, [
       (EN.Certificate.SharedKeys.v16076, maskMove131), (EN.Certificate.SharedKeys.v17499,
       maskMove509)]⟩,
     ⟨(blockIndex 8), (blockIndex 15), mark8, mark15, template46, [
       (EN.Certificate.SharedKeys.v16077, maskMove132), (EN.Certificate.SharedKeys.v17498,
       maskMove510)]⟩,
     ⟨(blockIndex 8), (blockIndex 16), mark8, mark16, template47, [
       (EN.Certificate.SharedKeys.v04393, maskMove12)]⟩,
     ⟨(blockIndex 8), (blockIndex 17), mark8, mark17, template46, [
       (EN.Certificate.SharedKeys.v16078, maskMove131), (EN.Certificate.SharedKeys.v17500,
       maskMove509)]⟩,
     ⟨(blockIndex 8), (blockIndex 23), mark8, mark23, template48, [
       (EN.Certificate.SharedKeys.v16097, maskMove133), (EN.Certificate.SharedKeys.v17553,
       maskMove511)]⟩,
     ⟨(blockIndex 8), (blockIndex 24), mark8, mark24, template49, [
       (EN.Certificate.SharedKeys.v04381, maskMove12)]⟩,
     ⟨(blockIndex 8), (blockIndex 25), mark8, mark25, template48, [
       (EN.Certificate.SharedKeys.v16098, maskMove133), (EN.Certificate.SharedKeys.v17555,
       maskMove511)]⟩,
     ⟨(blockIndex 8), (blockIndex 30), mark8, mark30, template49, [
       (EN.Certificate.SharedKeys.v04392, maskMove12)]⟩,
     ⟨(blockIndex 8), (blockIndex 31), mark8, mark31, template48, [
       (EN.Certificate.SharedKeys.v16098, maskMove135), (EN.Certificate.SharedKeys.v17555,
       maskMove513)]⟩,
     ⟨(blockIndex 8), (blockIndex 36), mark8, mark36, template48, [
       (EN.Certificate.SharedKeys.v16099, maskMove135), (EN.Certificate.SharedKeys.v17554,
       maskMove513)]⟩,
     ⟨(blockIndex 8), (blockIndex 37), mark8, mark37, template50, [
       (EN.Certificate.SharedKeys.v16117, maskMove136), (EN.Certificate.SharedKeys.v17592,
       maskMove514)]⟩,
     ⟨(blockIndex 8), (blockIndex 38), mark8, mark38, template50, [
       (EN.Certificate.SharedKeys.v16118, maskMove136), (EN.Certificate.SharedKeys.v17595,
       maskMove514)]⟩,
     ⟨(blockIndex 8), (blockIndex 41), mark8, mark41, template50, [
       (EN.Certificate.SharedKeys.v16118, maskMove139), (EN.Certificate.SharedKeys.v17593,
       maskMove514)]⟩,
     ⟨(blockIndex 8), (blockIndex 42), mark8, mark42, template50, [
       (EN.Certificate.SharedKeys.v16120, maskMove136), (EN.Certificate.SharedKeys.v17597,
       maskMove514)]⟩] (by checked_rfl)

end Representatives0352

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0384


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 45), mark8, mark45, template50, [
      (EN.Certificate.SharedKeys.v16120, maskMove139), (EN.Certificate.SharedKeys.v17596,
      maskMove514)]⟩,
     ⟨(blockIndex 8), (blockIndex 46), mark8, mark46, template51, [
       (EN.Certificate.SharedKeys.v04374, maskMove17)]⟩,
     ⟨(blockIndex 8), (blockIndex 47), mark8, mark47, template52, [
       (EN.Certificate.SharedKeys.v17080, maskMove145), (EN.Certificate.SharedKeys.v20236,
       maskMove519)]⟩,
     ⟨(blockIndex 8), (blockIndex 48), mark8, mark48, template51, [
       (EN.Certificate.SharedKeys.v04380, maskMove12)]⟩,
     ⟨(blockIndex 8), (blockIndex 49), mark8, mark49, template52, [
       (EN.Certificate.SharedKeys.v17081, maskMove145), (EN.Certificate.SharedKeys.v20237,
       maskMove519)]⟩,
     ⟨(blockIndex 8), (blockIndex 50), mark8, mark50, template51, [
       (EN.Certificate.SharedKeys.v04379, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 51), mark8, mark51, template52, [
       (EN.Certificate.SharedKeys.v17082, maskMove145), (EN.Certificate.SharedKeys.v20239,
       maskMove519)]⟩,
     ⟨(blockIndex 8), (blockIndex 54), mark8, mark54, template51, [
       (EN.Certificate.SharedKeys.v04391, maskMove12)]⟩,
     ⟨(blockIndex 8), (blockIndex 55), mark8, mark55, template52, [
       (EN.Certificate.SharedKeys.v17084, maskMove145), (EN.Certificate.SharedKeys.v20240,
       maskMove519)]⟩,
     ⟨(blockIndex 8), (blockIndex 56), mark8, mark56, template51, [
       (EN.Certificate.SharedKeys.v04390, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 57), mark8, mark57, template52, [
       (EN.Certificate.SharedKeys.v17085, maskMove145), (EN.Certificate.SharedKeys.v20241,
       maskMove519)]⟩,
     ⟨(blockIndex 8), (blockIndex 60), mark8, mark60, template52, [
       (EN.Certificate.SharedKeys.v17086, maskMove145), (EN.Certificate.SharedKeys.v20242,
       maskMove519)]⟩,
     ⟨(blockIndex 8), (blockIndex 61), mark8, mark61, template53, [
       (EN.Certificate.SharedKeys.v17197, maskMove146), (EN.Certificate.SharedKeys.v20314,
       maskMove520)]⟩,
     ⟨(blockIndex 8), (blockIndex 62), mark8, mark62, template53, [
       (EN.Certificate.SharedKeys.v17198, maskMove146), (EN.Certificate.SharedKeys.v20316,
       maskMove520)]⟩,
     ⟨(blockIndex 8), (blockIndex 63), mark8, mark63, template53, [
       (EN.Certificate.SharedKeys.v17200, maskMove146), (EN.Certificate.SharedKeys.v20318,
       maskMove520)]⟩,
     ⟨(blockIndex 8), (blockIndex 65), mark8, mark65, template53, [
       (EN.Certificate.SharedKeys.v17199, maskMove146), (EN.Certificate.SharedKeys.v20315,
       maskMove520)]⟩,
     ⟨(blockIndex 8), (blockIndex 66), mark8, mark66, template53, [
       (EN.Certificate.SharedKeys.v17202, maskMove146), (EN.Certificate.SharedKeys.v20319,
       maskMove520)]⟩,
     ⟨(blockIndex 8), (blockIndex 67), mark8, mark67, template53, [
       (EN.Certificate.SharedKeys.v17203, maskMove146), (EN.Certificate.SharedKeys.v20320,
       maskMove520)]⟩,
     ⟨(blockIndex 8), (blockIndex 69), mark8, mark69, template53, [
       (EN.Certificate.SharedKeys.v17204, maskMove146), (EN.Certificate.SharedKeys.v20321,
       maskMove520)]⟩,
     ⟨(blockIndex 8), (blockIndex 70), mark8, mark70, template54, [
       (EN.Certificate.SharedKeys.v17352, maskMove154), (EN.Certificate.SharedKeys.v20502,
       maskMove525)]⟩,
     ⟨(blockIndex 8), (blockIndex 71), mark8, mark71, template54, [
       (EN.Certificate.SharedKeys.v17353, maskMove154), (EN.Certificate.SharedKeys.v20503,
       maskMove525)]⟩,
     ⟨(blockIndex 8), (blockIndex 72), mark8, mark72, template54, [
       (EN.Certificate.SharedKeys.v17354, maskMove154), (EN.Certificate.SharedKeys.v20505,
       maskMove525)]⟩,
     ⟨(blockIndex 8), (blockIndex 74), mark8, mark74, template54, [
       (EN.Certificate.SharedKeys.v17356, maskMove154), (EN.Certificate.SharedKeys.v20507,
       maskMove525)]⟩,
     ⟨(blockIndex 8), (blockIndex 75), mark8, mark75, template54, [
       (EN.Certificate.SharedKeys.v17358, maskMove154), (EN.Certificate.SharedKeys.v20508,
       maskMove525)]⟩,
     ⟨(blockIndex 8), (blockIndex 77), mark8, mark77, template54, [
       (EN.Certificate.SharedKeys.v17357, maskMove154), (EN.Certificate.SharedKeys.v20506,
       maskMove525)]⟩,
     ⟨(blockIndex 8), (blockIndex 78), mark8, mark78, template54, [
       (EN.Certificate.SharedKeys.v17359, maskMove154), (EN.Certificate.SharedKeys.v20509,
       maskMove525)]⟩,
     ⟨(blockIndex 8), (blockIndex 79), mark8, mark79, template55, [
       (EN.Certificate.SharedKeys.v17418, maskMove155), (EN.Certificate.SharedKeys.v20598,
       maskMove526)]⟩,
     ⟨(blockIndex 8), (blockIndex 80), mark8, mark80, template55, [
       (EN.Certificate.SharedKeys.v17419, maskMove155), (EN.Certificate.SharedKeys.v20600,
       maskMove526)]⟩,
     ⟨(blockIndex 8), (blockIndex 81), mark8, mark81, template55, [
       (EN.Certificate.SharedKeys.v17420, maskMove155), (EN.Certificate.SharedKeys.v20602,
       maskMove526)]⟩,
     ⟨(blockIndex 8), (blockIndex 83), mark8, mark83, template55, [
       (EN.Certificate.SharedKeys.v17419, maskMove156), (EN.Certificate.SharedKeys.v20599,
       maskMove526)]⟩,
     ⟨(blockIndex 8), (blockIndex 84), mark8, mark84, template55, [
       (EN.Certificate.SharedKeys.v17422, maskMove155), (EN.Certificate.SharedKeys.v20604,
       maskMove526)]⟩,
     ⟨(blockIndex 8), (blockIndex 85), mark8, mark85, template55, [
       (EN.Certificate.SharedKeys.v17423, maskMove155), (EN.Certificate.SharedKeys.v20605,
       maskMove526)]⟩] (by checked_rfl)

end Representatives0384

namespace Representatives0416


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 87), mark8, mark87, template55, [
      (EN.Certificate.SharedKeys.v17422, maskMove156), (EN.Certificate.SharedKeys.v20603,
      maskMove526)]⟩,
     ⟨(blockIndex 8), (blockIndex 88), mark8, mark88, template55, [
       (EN.Certificate.SharedKeys.v17424, maskMove155), (EN.Certificate.SharedKeys.v20606,
       maskMove526)]⟩,
     ⟨(blockIndex 8), (blockIndex 132), mark8, mark132, template56, [
       (EN.Certificate.SharedKeys.v19225, maskMove225), (EN.Certificate.SharedKeys.v21187,
       maskMove586)]⟩,
     ⟨(blockIndex 8), (blockIndex 133), mark8, mark133, template56, [
       (EN.Certificate.SharedKeys.v19226, maskMove225), (EN.Certificate.SharedKeys.v21188,
       maskMove586)]⟩,
     ⟨(blockIndex 8), (blockIndex 135), mark8, mark135, template56, [
       (EN.Certificate.SharedKeys.v19227, maskMove225), (EN.Certificate.SharedKeys.v21190,
       maskMove586)]⟩,
     ⟨(blockIndex 8), (blockIndex 136), mark8, mark136, template56, [
       (EN.Certificate.SharedKeys.v19229, maskMove225), (EN.Certificate.SharedKeys.v21191,
       maskMove586)]⟩,
     ⟨(blockIndex 8), (blockIndex 138), mark8, mark138, template56, [
       (EN.Certificate.SharedKeys.v19230, maskMove225), (EN.Certificate.SharedKeys.v21192,
       maskMove586)]⟩,
     ⟨(blockIndex 8), (blockIndex 139), mark8, mark139, template56, [
       (EN.Certificate.SharedKeys.v19231, maskMove225), (EN.Certificate.SharedKeys.v21193,
       maskMove586)]⟩,
     ⟨(blockIndex 8), (blockIndex 141), mark8, mark141, template57, [
       (EN.Certificate.SharedKeys.v19293, maskMove227), (EN.Certificate.SharedKeys.v21229,
       maskMove588)]⟩,
     ⟨(blockIndex 8), (blockIndex 142), mark8, mark142, template57, [
       (EN.Certificate.SharedKeys.v19295, maskMove227), (EN.Certificate.SharedKeys.v21231,
       maskMove588)]⟩,
     ⟨(blockIndex 8), (blockIndex 144), mark8, mark144, template57, [
       (EN.Certificate.SharedKeys.v19296, maskMove227), (EN.Certificate.SharedKeys.v21233,
       maskMove588)]⟩,
     ⟨(blockIndex 8), (blockIndex 145), mark8, mark145, template57, [
       (EN.Certificate.SharedKeys.v19294, maskMove227), (EN.Certificate.SharedKeys.v21230,
       maskMove588)]⟩,
     ⟨(blockIndex 8), (blockIndex 146), mark8, mark146, template57, [
       (EN.Certificate.SharedKeys.v19298, maskMove227), (EN.Certificate.SharedKeys.v21234,
       maskMove588)]⟩,
     ⟨(blockIndex 8), (blockIndex 148), mark8, mark148, template57, [
       (EN.Certificate.SharedKeys.v19299, maskMove227), (EN.Certificate.SharedKeys.v21235,
       maskMove588)]⟩,
     ⟨(blockIndex 8), (blockIndex 149), mark8, mark149, template57, [
       (EN.Certificate.SharedKeys.v19300, maskMove227), (EN.Certificate.SharedKeys.v21236,
       maskMove588)]⟩,
     ⟨(blockIndex 8), (blockIndex 151), mark8, mark151, template58, [
       (EN.Certificate.SharedKeys.v19760, maskMove234), (EN.Certificate.SharedKeys.v21300,
       maskMove597)]⟩,
     ⟨(blockIndex 8), (blockIndex 152), mark8, mark152, template58, [
       (EN.Certificate.SharedKeys.v19761, maskMove234), (EN.Certificate.SharedKeys.v21301,
       maskMove597)]⟩,
     ⟨(blockIndex 8), (blockIndex 154), mark8, mark154, template58, [
       (EN.Certificate.SharedKeys.v19762, maskMove234), (EN.Certificate.SharedKeys.v21303,
       maskMove597)]⟩,
     ⟨(blockIndex 8), (blockIndex 155), mark8, mark155, template58, [
       (EN.Certificate.SharedKeys.v19765, maskMove234), (EN.Certificate.SharedKeys.v21305,
       maskMove597)]⟩,
     ⟨(blockIndex 8), (blockIndex 157), mark8, mark157, template58, [
       (EN.Certificate.SharedKeys.v19766, maskMove234), (EN.Certificate.SharedKeys.v21306,
       maskMove597)]⟩,
     ⟨(blockIndex 8), (blockIndex 158), mark8, mark158, template58, [
       (EN.Certificate.SharedKeys.v19764, maskMove234), (EN.Certificate.SharedKeys.v21304,
       maskMove597)]⟩,
     ⟨(blockIndex 8), (blockIndex 159), mark8, mark159, template58, [
       (EN.Certificate.SharedKeys.v19767, maskMove234), (EN.Certificate.SharedKeys.v21307,
       maskMove597)]⟩,
     ⟨(blockIndex 8), (blockIndex 161), mark8, mark161, template59, [
       (EN.Certificate.SharedKeys.v19844, maskMove236), (EN.Certificate.SharedKeys.v21351,
       maskMove599)]⟩,
     ⟨(blockIndex 8), (blockIndex 162), mark8, mark162, template59, [
       (EN.Certificate.SharedKeys.v19846, maskMove236), (EN.Certificate.SharedKeys.v21353,
       maskMove599)]⟩,
     ⟨(blockIndex 8), (blockIndex 164), mark8, mark164, template59, [
       (EN.Certificate.SharedKeys.v19847, maskMove236), (EN.Certificate.SharedKeys.v21355,
       maskMove599)]⟩,
     ⟨(blockIndex 8), (blockIndex 165), mark8, mark165, template59, [
       (EN.Certificate.SharedKeys.v19845, maskMove236), (EN.Certificate.SharedKeys.v21352,
       maskMove599)]⟩,
     ⟨(blockIndex 8), (blockIndex 166), mark8, mark166, template59, [
       (EN.Certificate.SharedKeys.v19850, maskMove236), (EN.Certificate.SharedKeys.v21357,
       maskMove599)]⟩,
     ⟨(blockIndex 8), (blockIndex 168), mark8, mark168, template59, [
       (EN.Certificate.SharedKeys.v19851, maskMove236), (EN.Certificate.SharedKeys.v21358,
       maskMove599)]⟩,
     ⟨(blockIndex 8), (blockIndex 169), mark8, mark169, template59, [
       (EN.Certificate.SharedKeys.v19849, maskMove236), (EN.Certificate.SharedKeys.v21356,
       maskMove599)]⟩,
     ⟨(blockIndex 8), (blockIndex 170), mark8, mark170, template59, [
       (EN.Certificate.SharedKeys.v19852, maskMove236), (EN.Certificate.SharedKeys.v21359,
       maskMove599)]⟩,
     ⟨(blockIndex 8), (blockIndex 295), mark8, mark295, template60, [
       (EN.Certificate.SharedKeys.v20893, maskMove375), (EN.Certificate.SharedKeys.v21416,
       maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 296), mark8, mark296, template60, [
       (EN.Certificate.SharedKeys.v20894, maskMove375), (EN.Certificate.SharedKeys.v21417,
       maskMove734)]⟩] (by checked_rfl)

end Representatives0416

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0448


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 299), mark8, mark299, template60, [
      (EN.Certificate.SharedKeys.v20896, maskMove375), (EN.Certificate.SharedKeys.v21421,
      maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 302), mark8, mark302, template60, [
       (EN.Certificate.SharedKeys.v20897, maskMove375), (EN.Certificate.SharedKeys.v21419,
       maskMove734)]⟩,
     ⟨(blockIndex 8), (blockIndex 305), mark8, mark305, template61, [
       (EN.Certificate.SharedKeys.v20914, maskMove377), (EN.Certificate.SharedKeys.v21450,
       maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 306), mark8, mark306, template61, [
       (EN.Certificate.SharedKeys.v20916, maskMove377), (EN.Certificate.SharedKeys.v21451,
       maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 309), mark8, mark309, template61, [
       (EN.Certificate.SharedKeys.v20915, maskMove377), (EN.Certificate.SharedKeys.v21444,
       maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 310), mark8, mark310, template61, [
       (EN.Certificate.SharedKeys.v20918, maskMove377), (EN.Certificate.SharedKeys.v21455,
       maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 313), mark8, mark313, template61, [
       (EN.Certificate.SharedKeys.v20919, maskMove377), (EN.Certificate.SharedKeys.v21453,
       maskMove736)]⟩,
     ⟨(blockIndex 8), (blockIndex 316), mark8, mark316, template62, [
       (EN.Certificate.SharedKeys.v21041, maskMove383), (EN.Certificate.SharedKeys.v21477,
       maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 317), mark8, mark317, template62, [
       (EN.Certificate.SharedKeys.v21042, maskMove383), (EN.Certificate.SharedKeys.v21478,
       maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 320), mark8, mark320, template62, [
       (EN.Certificate.SharedKeys.v21045, maskMove383), (EN.Certificate.SharedKeys.v21483,
       maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 323), mark8, mark323, template62, [
       (EN.Certificate.SharedKeys.v21044, maskMove383), (EN.Certificate.SharedKeys.v21480,
       maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 324), mark8, mark324, template62, [
       (EN.Certificate.SharedKeys.v21046, maskMove383), (EN.Certificate.SharedKeys.v21481,
       maskMove746)]⟩,
     ⟨(blockIndex 8), (blockIndex 327), mark8, mark327, template63, [
       (EN.Certificate.SharedKeys.v21068, maskMove385), (EN.Certificate.SharedKeys.v21502,
       maskMove750)]⟩,
     ⟨(blockIndex 8), (blockIndex 328), mark8, mark328, template63, [
       (EN.Certificate.SharedKeys.v21070, maskMove385), (EN.Certificate.SharedKeys.v21503,
       maskMove750)]⟩,
     ⟨(blockIndex 8), (blockIndex 331), mark8, mark331, template63, [
       (EN.Certificate.SharedKeys.v21069, maskMove385), (EN.Certificate.SharedKeys.v21498,
       maskMove750)]⟩,
     ⟨(blockIndex 8), (blockIndex 332), mark8, mark332, template63, [
       (EN.Certificate.SharedKeys.v21073, maskMove385), (EN.Certificate.SharedKeys.v21508,
       maskMove750)]⟩,
     ⟨(blockIndex 8), (blockIndex 335), mark8, mark335, template63, [
       (EN.Certificate.SharedKeys.v21072, maskMove385), (EN.Certificate.SharedKeys.v21505,
       maskMove750)]⟩,
     ⟨(blockIndex 8), (blockIndex 336), mark8, mark336, template63, [
       (EN.Certificate.SharedKeys.v21074, maskMove385), (EN.Certificate.SharedKeys.v21506,
       maskMove750)]⟩,
     ⟨(blockIndex 9), (blockIndex 9), mark9, mark9, template28, [
       (EN.Certificate.SharedKeys.v01790, maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 10), mark9, mark10, template29, [
       (EN.Certificate.SharedKeys.v04399, maskMove12)]⟩,
     ⟨(blockIndex 9), (blockIndex 11), mark9, mark11, template28, [
       (EN.Certificate.SharedKeys.v01806, maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 12), mark9, mark12, template29, [
       (EN.Certificate.SharedKeys.v04405, maskMove12)]⟩,
     ⟨(blockIndex 9), (blockIndex 15), mark9, mark15, template29, [
       (EN.Certificate.SharedKeys.v04411, maskMove12)]⟩,
     ⟨(blockIndex 9), (blockIndex 16), mark9, mark16, template28, [
       (EN.Certificate.SharedKeys.v01817, maskMove6)]⟩,
     ⟨(blockIndex 9), (blockIndex 17), mark9, mark17, template29, [
       (EN.Certificate.SharedKeys.v04417, maskMove12)]⟩,
     ⟨(blockIndex 9), (blockIndex 18), mark9, mark18, template28, [
       (EN.Certificate.SharedKeys.v01830, maskMove8)]⟩,
     ⟨(blockIndex 9), (blockIndex 19), mark9, mark19, template29, [
       (EN.Certificate.SharedKeys.v04424, maskMove12)]⟩,
     ⟨(blockIndex 9), (blockIndex 24), mark9, mark24, template30, [
       (EN.Certificate.SharedKeys.v01789, maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 25), mark9, mark25, template31, [
       (EN.Certificate.SharedKeys.v04440, maskMove18)]⟩,
     ⟨(blockIndex 9), (blockIndex 26), mark9, mark26, template30, [
       (EN.Certificate.SharedKeys.v01805, maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 27), mark9, mark27, template31, [
       (EN.Certificate.SharedKeys.v04446, maskMove18)]⟩,
     ⟨(blockIndex 9), (blockIndex 30), mark9, mark30, template30, [
       (EN.Certificate.SharedKeys.v01818, maskMove0)]⟩] (by checked_rfl)

end Representatives0448

namespace Representatives0480


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 31), mark9, mark31, template31, [
      (EN.Certificate.SharedKeys.v04416, maskMove18)]⟩,
     ⟨(blockIndex 9), (blockIndex 32), mark9, mark32, template30, [
       (EN.Certificate.SharedKeys.v01831, maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 33), mark9, mark33, template31, [
       (EN.Certificate.SharedKeys.v04423, maskMove19)]⟩,
     ⟨(blockIndex 9), (blockIndex 36), mark9, mark36, template31, [
       (EN.Certificate.SharedKeys.v04434, maskMove18)]⟩,
     ⟨(blockIndex 9), (blockIndex 37), mark9, mark37, template32, [
       (EN.Certificate.SharedKeys.v04473, maskMove20)]⟩,
     ⟨(blockIndex 9), (blockIndex 38), mark9, mark38, template32, [
       (EN.Certificate.SharedKeys.v04478, maskMove20)]⟩,
     ⟨(blockIndex 9), (blockIndex 39), mark9, mark39, template32, [
       (EN.Certificate.SharedKeys.v04483, maskMove20)]⟩,
     ⟨(blockIndex 9), (blockIndex 41), mark9, mark41, template32, [
       (EN.Certificate.SharedKeys.v04483, maskMove21)]⟩,
     ⟨(blockIndex 9), (blockIndex 42), mark9, mark42, template32, [
       (EN.Certificate.SharedKeys.v04487, maskMove28)]⟩,
     ⟨(blockIndex 9), (blockIndex 43), mark9, mark43, template32, [
       (EN.Certificate.SharedKeys.v04491, maskMove30)]⟩,
     ⟨(blockIndex 9), (blockIndex 45), mark9, mark45, template32, [
       (EN.Certificate.SharedKeys.v04491, maskMove31)]⟩,
     ⟨(blockIndex 9), (blockIndex 46), mark9, mark46, template33, [
       (EN.Certificate.SharedKeys.v01772, maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 47), mark9, mark47, template34, [
       (EN.Certificate.SharedKeys.v07484, maskMove32)]⟩,
     ⟨(blockIndex 9), (blockIndex 48), mark9, mark48, template33, [
       (EN.Certificate.SharedKeys.v01788, maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 49), mark9, mark49, template34, [
       (EN.Certificate.SharedKeys.v07502, maskMove32)]⟩,
     ⟨(blockIndex 9), (blockIndex 50), mark9, mark50, template33, [
       (EN.Certificate.SharedKeys.v01804, maskMove2)]⟩,
     ⟨(blockIndex 9), (blockIndex 51), mark9, mark51, template34, [
       (EN.Certificate.SharedKeys.v07509, maskMove32)]⟩,
     ⟨(blockIndex 9), (blockIndex 54), mark9, mark54, template33, [
       (EN.Certificate.SharedKeys.v01816, maskMove6)]⟩,
     ⟨(blockIndex 9), (blockIndex 55), mark9, mark55, template34, [
       (EN.Certificate.SharedKeys.v07514, maskMove34)]⟩,
     ⟨(blockIndex 9), (blockIndex 56), mark9, mark56, template33, [
       (EN.Certificate.SharedKeys.v01828, maskMove8)]⟩,
     ⟨(blockIndex 9), (blockIndex 57), mark9, mark57, template34, [
       (EN.Certificate.SharedKeys.v07521, maskMove32)]⟩,
     ⟨(blockIndex 9), (blockIndex 60), mark9, mark60, template34, [
       (EN.Certificate.SharedKeys.v07527, maskMove32)]⟩,
     ⟨(blockIndex 9), (blockIndex 61), mark9, mark61, template35, [
       (EN.Certificate.SharedKeys.v07878, maskMove35)]⟩,
     ⟨(blockIndex 9), (blockIndex 62), mark9, mark62, template35, [
       (EN.Certificate.SharedKeys.v07916, maskMove35)]⟩,
     ⟨(blockIndex 9), (blockIndex 63), mark9, mark63, template35, [
       (EN.Certificate.SharedKeys.v07929, maskMove35)]⟩,
     ⟨(blockIndex 9), (blockIndex 65), mark9, mark65, template35, [
       (EN.Certificate.SharedKeys.v07922, maskMove35)]⟩,
     ⟨(blockIndex 9), (blockIndex 66), mark9, mark66, template35, [
       (EN.Certificate.SharedKeys.v07935, maskMove35)]⟩,
     ⟨(blockIndex 9), (blockIndex 67), mark9, mark67, template35, [
       (EN.Certificate.SharedKeys.v07942, maskMove35)]⟩,
     ⟨(blockIndex 9), (blockIndex 69), mark9, mark69, template35, [
       (EN.Certificate.SharedKeys.v07948, maskMove35)]⟩,
     ⟨(blockIndex 9), (blockIndex 70), mark9, mark70, template36, [
       (EN.Certificate.SharedKeys.v07896, maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 71), mark9, mark71, template36, [
       (EN.Certificate.SharedKeys.v08026, maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 72), mark9, mark72, template36, [
       (EN.Certificate.SharedKeys.v08033, maskMove36)]⟩] (by checked_rfl)

end Representatives0480

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0512


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 74), mark9, mark74, template36, [
      (EN.Certificate.SharedKeys.v07934, maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 75), mark9, mark75, template36, [
       (EN.Certificate.SharedKeys.v07999, maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 77), mark9, mark77, template36, [
       (EN.Certificate.SharedKeys.v07966, maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 78), mark9, mark78, template36, [
       (EN.Certificate.SharedKeys.v08039, maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 79), mark9, mark79, template37, [
       (EN.Certificate.SharedKeys.v08146, maskMove38)]⟩,
     ⟨(blockIndex 9), (blockIndex 80), mark9, mark80, template37, [
       (EN.Certificate.SharedKeys.v08162, maskMove38)]⟩,
     ⟨(blockIndex 9), (blockIndex 81), mark9, mark81, template37, [
       (EN.Certificate.SharedKeys.v08174, maskMove38)]⟩,
     ⟨(blockIndex 9), (blockIndex 83), mark9, mark83, template37, [
       (EN.Certificate.SharedKeys.v08167, maskMove38)]⟩,
     ⟨(blockIndex 9), (blockIndex 84), mark9, mark84, template37, [
       (EN.Certificate.SharedKeys.v08179, maskMove40)]⟩,
     ⟨(blockIndex 9), (blockIndex 85), mark9, mark85, template37, [
       (EN.Certificate.SharedKeys.v08190, maskMove38)]⟩,
     ⟨(blockIndex 9), (blockIndex 87), mark9, mark87, template37, [
       (EN.Certificate.SharedKeys.v08183, maskMove41)]⟩,
     ⟨(blockIndex 9), (blockIndex 88), mark9, mark88, template37, [
       (EN.Certificate.SharedKeys.v08196, maskMove38)]⟩,
     ⟨(blockIndex 9), (blockIndex 89), mark9, mark89, template64, [
       (EN.Certificate.SharedKeys.v01771, maskMove1)]⟩,
     ⟨(blockIndex 9), (blockIndex 90), mark9, mark90, template65, [
       (EN.Certificate.SharedKeys.v07491, maskMove42)]⟩,
     ⟨(blockIndex 9), (blockIndex 91), mark9, mark91, template64, [
       (EN.Certificate.SharedKeys.v01787, maskMove1)]⟩,
     ⟨(blockIndex 9), (blockIndex 92), mark9, mark92, template65, [
       (EN.Certificate.SharedKeys.v07534, maskMove42)]⟩,
     ⟨(blockIndex 9), (blockIndex 93), mark9, mark93, template64, [
       (EN.Certificate.SharedKeys.v01804, maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 94), mark9, mark94, template65, [
       (EN.Certificate.SharedKeys.v07509, maskMove42)]⟩,
     ⟨(blockIndex 9), (blockIndex 95), mark9, mark95, template64, [
       (EN.Certificate.SharedKeys.v01803, maskMove1)]⟩,
     ⟨(blockIndex 9), (blockIndex 96), mark9, mark96, template65, [
       (EN.Certificate.SharedKeys.v07540, maskMove42)]⟩,
     ⟨(blockIndex 9), (blockIndex 97), mark9, mark97, template64, [
       (EN.Certificate.SharedKeys.v01815, maskMove7)]⟩,
     ⟨(blockIndex 9), (blockIndex 98), mark9, mark98, template65, [
       (EN.Certificate.SharedKeys.v07546, maskMove44)]⟩,
     ⟨(blockIndex 9), (blockIndex 99), mark9, mark99, template64, [
       (EN.Certificate.SharedKeys.v01829, maskMove8)]⟩,
     ⟨(blockIndex 9), (blockIndex 100), mark9, mark100, template65, [
       (EN.Certificate.SharedKeys.v07520, maskMove44)]⟩,
     ⟨(blockIndex 9), (blockIndex 101), mark9, mark101, template64, [
       (EN.Certificate.SharedKeys.v01827, maskMove9)]⟩,
     ⟨(blockIndex 9), (blockIndex 102), mark9, mark102, template65, [
       (EN.Certificate.SharedKeys.v07551, maskMove45)]⟩,
     ⟨(blockIndex 9), (blockIndex 103), mark9, mark103, template65, [
       (EN.Certificate.SharedKeys.v07558, maskMove42)]⟩,
     ⟨(blockIndex 9), (blockIndex 104), mark9, mark104, template66, [
       (EN.Certificate.SharedKeys.v07891, maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 105), mark9, mark105, template66, [
       (EN.Certificate.SharedKeys.v07987, maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 106), mark9, mark106, template66, [
       (EN.Certificate.SharedKeys.v07929, maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 107), mark9, mark107, template66, [
       (EN.Certificate.SharedKeys.v07993, maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 108), mark9, mark108, template66, [
       (EN.Certificate.SharedKeys.v07961, maskMove46)]⟩] (by checked_rfl)

end Representatives0512

namespace Representatives0544


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 109), mark9, mark109, template66, [
      (EN.Certificate.SharedKeys.v08007, maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 110), mark9, mark110, template66, [
       (EN.Certificate.SharedKeys.v08000, maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 111), mark9, mark111, template66, [
       (EN.Certificate.SharedKeys.v08014, maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 112), mark9, mark112, template66, [
       (EN.Certificate.SharedKeys.v08021, maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 113), mark9, mark113, template67, [
       (EN.Certificate.SharedKeys.v07903, maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 114), mark9, mark114, template67, [
       (EN.Certificate.SharedKeys.v08046, maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 115), mark9, mark115, template67, [
       (EN.Certificate.SharedKeys.v08033, maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 116), mark9, mark116, template67, [
       (EN.Certificate.SharedKeys.v08052, maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 117), mark9, mark117, template67, [
       (EN.Certificate.SharedKeys.v08006, maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 118), mark9, mark118, template67, [
       (EN.Certificate.SharedKeys.v07941, maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 119), mark9, mark119, template67, [
       (EN.Certificate.SharedKeys.v08013, maskMove49)]⟩,
     ⟨(blockIndex 9), (blockIndex 120), mark9, mark120, template67, [
       (EN.Certificate.SharedKeys.v07973, maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 121), mark9, mark121, template67, [
       (EN.Certificate.SharedKeys.v08059, maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 122), mark9, mark122, template68, [
       (EN.Certificate.SharedKeys.v08152, maskMove50)]⟩,
     ⟨(blockIndex 9), (blockIndex 123), mark9, mark123, template68, [
       (EN.Certificate.SharedKeys.v08202, maskMove50)]⟩,
     ⟨(blockIndex 9), (blockIndex 124), mark9, mark124, template68, [
       (EN.Certificate.SharedKeys.v08174, maskMove50)]⟩,
     ⟨(blockIndex 9), (blockIndex 125), mark9, mark125, template68, [
       (EN.Certificate.SharedKeys.v08207, maskMove50)]⟩,
     ⟨(blockIndex 9), (blockIndex 126), mark9, mark126, template68, [
       (EN.Certificate.SharedKeys.v08174, maskMove51)]⟩,
     ⟨(blockIndex 9), (blockIndex 127), mark9, mark127, template68, [
       (EN.Certificate.SharedKeys.v08212, maskMove54)]⟩,
     ⟨(blockIndex 9), (blockIndex 128), mark9, mark128, template68, [
       (EN.Certificate.SharedKeys.v08189, maskMove54)]⟩,
     ⟨(blockIndex 9), (blockIndex 129), mark9, mark129, template68, [
       (EN.Certificate.SharedKeys.v08216, maskMove56)]⟩,
     ⟨(blockIndex 9), (blockIndex 130), mark9, mark130, template68, [
       (EN.Certificate.SharedKeys.v08189, maskMove55)]⟩,
     ⟨(blockIndex 9), (blockIndex 131), mark9, mark131, template68, [
       (EN.Certificate.SharedKeys.v08222, maskMove50)]⟩,
     ⟨(blockIndex 9), (blockIndex 132), mark9, mark132, template38, [
       (EN.Certificate.SharedKeys.v10982, maskMove57)]⟩,
     ⟨(blockIndex 9), (blockIndex 133), mark9, mark133, template38, [
       (EN.Certificate.SharedKeys.v11001, maskMove57)]⟩,
     ⟨(blockIndex 9), (blockIndex 134), mark9, mark134, template38, [
       (EN.Certificate.SharedKeys.v11007, maskMove57)]⟩,
     ⟨(blockIndex 9), (blockIndex 135), mark9, mark135, template38, [
       (EN.Certificate.SharedKeys.v11014, maskMove57)]⟩,
     ⟨(blockIndex 9), (blockIndex 136), mark9, mark136, template38, [
       (EN.Certificate.SharedKeys.v11020, maskMove59)]⟩,
     ⟨(blockIndex 9), (blockIndex 137), mark9, mark137, template38, [
       (EN.Certificate.SharedKeys.v11025, maskMove60)]⟩,
     ⟨(blockIndex 9), (blockIndex 138), mark9, mark138, template38, [
       (EN.Certificate.SharedKeys.v11032, maskMove57)]⟩,
     ⟨(blockIndex 9), (blockIndex 139), mark9, mark139, template38, [
       (EN.Certificate.SharedKeys.v11039, maskMove57)]⟩,
     ⟨(blockIndex 9), (blockIndex 140), mark9, mark140, template38, [
       (EN.Certificate.SharedKeys.v11046, maskMove57)]⟩] (by checked_rfl)

end Representatives0544

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0576


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 141), mark9, mark141, template39, [
      (EN.Certificate.SharedKeys.v11274, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 142), mark9, mark142, template39, [
       (EN.Certificate.SharedKeys.v11346, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 143), mark9, mark143, template39, [
       (EN.Certificate.SharedKeys.v11352, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 144), mark9, mark144, template39, [
       (EN.Certificate.SharedKeys.v11359, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 145), mark9, mark145, template39, [
       (EN.Certificate.SharedKeys.v11313, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 146), mark9, mark146, template39, [
       (EN.Certificate.SharedKeys.v11366, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 147), mark9, mark147, template39, [
       (EN.Certificate.SharedKeys.v11373, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 148), mark9, mark148, template39, [
       (EN.Certificate.SharedKeys.v11380, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 149), mark9, mark149, template39, [
       (EN.Certificate.SharedKeys.v11387, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 150), mark9, mark150, template39, [
       (EN.Certificate.SharedKeys.v11394, maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 151), mark9, mark151, template40, [
       (EN.Certificate.SharedKeys.v11286, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 152), mark9, mark152, template40, [
       (EN.Certificate.SharedKeys.v11426, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 153), mark9, mark153, template40, [
       (EN.Certificate.SharedKeys.v11432, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 154), mark9, mark154, template40, [
       (EN.Certificate.SharedKeys.v11439, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 155), mark9, mark155, template40, [
       (EN.Certificate.SharedKeys.v11365, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 156), mark9, mark156, template40, [
       (EN.Certificate.SharedKeys.v11372, maskMove64)]⟩,
     ⟨(blockIndex 9), (blockIndex 157), mark9, mark157, template40, [
       (EN.Certificate.SharedKeys.v11406, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 158), mark9, mark158, template40, [
       (EN.Certificate.SharedKeys.v11325, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 159), mark9, mark159, template40, [
       (EN.Certificate.SharedKeys.v11446, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 160), mark9, mark160, template40, [
       (EN.Certificate.SharedKeys.v11453, maskMove63)]⟩,
     ⟨(blockIndex 9), (blockIndex 161), mark9, mark161, template41, [
       (EN.Certificate.SharedKeys.v11623, maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 162), mark9, mark162, template41, [
       (EN.Certificate.SharedKeys.v11686, maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 163), mark9, mark163, template41, [
       (EN.Certificate.SharedKeys.v11692, maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 164), mark9, mark164, template41, [
       (EN.Certificate.SharedKeys.v11699, maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 165), mark9, mark165, template41, [
       (EN.Certificate.SharedKeys.v11648, maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 166), mark9, mark166, template41, [
       (EN.Certificate.SharedKeys.v11705, maskMove67)]⟩,
     ⟨(blockIndex 9), (blockIndex 167), mark9, mark167, template41, [
       (EN.Certificate.SharedKeys.v11710, maskMove68)]⟩,
     ⟨(blockIndex 9), (blockIndex 168), mark9, mark168, template41, [
       (EN.Certificate.SharedKeys.v11717, maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 169), mark9, mark169, template41, [
       (EN.Certificate.SharedKeys.v11665, maskMove67)]⟩,
     ⟨(blockIndex 9), (blockIndex 170), mark9, mark170, template41, [
       (EN.Certificate.SharedKeys.v11724, maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 171), mark9, mark171, template41, [
       (EN.Certificate.SharedKeys.v11731, maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 255), mark9, mark255, template69, [
       (EN.Certificate.SharedKeys.v10988, maskMove89)]⟩] (by checked_rfl)

end Representatives0576

namespace Representatives0608


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 256), mark9, mark256, template69, [
      (EN.Certificate.SharedKeys.v11052, maskMove89)]⟩,
     ⟨(blockIndex 9), (blockIndex 257), mark9, mark257, template69, [
       (EN.Certificate.SharedKeys.v11014, maskMove89)]⟩,
     ⟨(blockIndex 9), (blockIndex 259), mark9, mark259, template69, [
       (EN.Certificate.SharedKeys.v11057, maskMove90)]⟩,
     ⟨(blockIndex 9), (blockIndex 260), mark9, mark260, template69, [
       (EN.Certificate.SharedKeys.v11031, maskMove90)]⟩,
     ⟨(blockIndex 9), (blockIndex 262), mark9, mark262, template69, [
       (EN.Certificate.SharedKeys.v11064, maskMove89)]⟩,
     ⟨(blockIndex 9), (blockIndex 264), mark9, mark264, template70, [
       (EN.Certificate.SharedKeys.v11280, maskMove91)]⟩,
     ⟨(blockIndex 9), (blockIndex 265), mark9, mark265, template70, [
       (EN.Certificate.SharedKeys.v11400, maskMove91)]⟩,
     ⟨(blockIndex 9), (blockIndex 266), mark9, mark266, template70, [
       (EN.Certificate.SharedKeys.v11359, maskMove91)]⟩,
     ⟨(blockIndex 9), (blockIndex 268), mark9, mark268, template70, [
       (EN.Certificate.SharedKeys.v11319, maskMove91)]⟩,
     ⟨(blockIndex 9), (blockIndex 269), mark9, mark269, template70, [
       (EN.Certificate.SharedKeys.v11413, maskMove91)]⟩,
     ⟨(blockIndex 9), (blockIndex 270), mark9, mark270, template70, [
       (EN.Certificate.SharedKeys.v11407, maskMove91)]⟩,
     ⟨(blockIndex 9), (blockIndex 272), mark9, mark272, template70, [
       (EN.Certificate.SharedKeys.v11420, maskMove91)]⟩,
     ⟨(blockIndex 9), (blockIndex 274), mark9, mark274, template71, [
       (EN.Certificate.SharedKeys.v11292, maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 275), mark9, mark275, template71, [
       (EN.Certificate.SharedKeys.v11459, maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 276), mark9, mark276, template71, [
       (EN.Certificate.SharedKeys.v11439, maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 278), mark9, mark278, template71, [
       (EN.Certificate.SharedKeys.v11412, maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 279), mark9, mark279, template71, [
       (EN.Certificate.SharedKeys.v11379, maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 281), mark9, mark281, template71, [
       (EN.Certificate.SharedKeys.v11331, maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 282), mark9, mark282, template71, [
       (EN.Certificate.SharedKeys.v11466, maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 284), mark9, mark284, template72, [
       (EN.Certificate.SharedKeys.v11629, maskMove94)]⟩,
     ⟨(blockIndex 9), (blockIndex 285), mark9, mark285, template72, [
       (EN.Certificate.SharedKeys.v11737, maskMove94)]⟩,
     ⟨(blockIndex 9), (blockIndex 286), mark9, mark286, template72, [
       (EN.Certificate.SharedKeys.v11699, maskMove94)]⟩,
     ⟨(blockIndex 9), (blockIndex 288), mark9, mark288, template72, [
       (EN.Certificate.SharedKeys.v11654, maskMove94)]⟩,
     ⟨(blockIndex 9), (blockIndex 289), mark9, mark289, template72, [
       (EN.Certificate.SharedKeys.v11742, maskMove95)]⟩,
     ⟨(blockIndex 9), (blockIndex 290), mark9, mark290, template72, [
       (EN.Certificate.SharedKeys.v11716, maskMove95)]⟩,
     ⟨(blockIndex 9), (blockIndex 292), mark9, mark292, template72, [
       (EN.Certificate.SharedKeys.v11671, maskMove95)]⟩,
     ⟨(blockIndex 9), (blockIndex 293), mark9, mark293, template72, [
       (EN.Certificate.SharedKeys.v11749, maskMove94)]⟩,
     ⟨(blockIndex 9), (blockIndex 295), mark9, mark295, template42, [
       (EN.Certificate.SharedKeys.v11781, maskMove96)]⟩,
     ⟨(blockIndex 9), (blockIndex 296), mark9, mark296, template42, [
       (EN.Certificate.SharedKeys.v11792, maskMove96)]⟩,
     ⟨(blockIndex 9), (blockIndex 297), mark9, mark297, template42, [
       (EN.Certificate.SharedKeys.v11798, maskMove96)]⟩,
     ⟨(blockIndex 9), (blockIndex 299), mark9, mark299, template42, [
       (EN.Certificate.SharedKeys.v11803, maskMove100)]⟩,
     ⟨(blockIndex 9), (blockIndex 300), mark9, mark300, template42, [
       (EN.Certificate.SharedKeys.v11808, maskMove101)]⟩] (by checked_rfl)

end Representatives0608

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0640


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 302), mark9, mark302, template42, [
      (EN.Certificate.SharedKeys.v11814, maskMove96)]⟩,
     ⟨(blockIndex 9), (blockIndex 303), mark9, mark303, template42, [
       (EN.Certificate.SharedKeys.v11821, maskMove96)]⟩,
     ⟨(blockIndex 9), (blockIndex 305), mark9, mark305, template43, [
       (EN.Certificate.SharedKeys.v11846, maskMove102)]⟩,
     ⟨(blockIndex 9), (blockIndex 306), mark9, mark306, template43, [
       (EN.Certificate.SharedKeys.v11863, maskMove102)]⟩,
     ⟨(blockIndex 9), (blockIndex 307), mark9, mark307, template43, [
       (EN.Certificate.SharedKeys.v11868, maskMove102)]⟩,
     ⟨(blockIndex 9), (blockIndex 309), mark9, mark309, template43, [
       (EN.Certificate.SharedKeys.v11846, maskMove106)]⟩,
     ⟨(blockIndex 9), (blockIndex 310), mark9, mark310, template43, [
       (EN.Certificate.SharedKeys.v11874, maskMove102)]⟩,
     ⟨(blockIndex 9), (blockIndex 311), mark9, mark311, template43, [
       (EN.Certificate.SharedKeys.v11881, maskMove102)]⟩,
     ⟨(blockIndex 9), (blockIndex 313), mark9, mark313, template43, [
       (EN.Certificate.SharedKeys.v11874, maskMove106)]⟩,
     ⟨(blockIndex 9), (blockIndex 314), mark9, mark314, template43, [
       (EN.Certificate.SharedKeys.v11881, maskMove106)]⟩,
     ⟨(blockIndex 9), (blockIndex 316), mark9, mark316, template44, [
       (EN.Certificate.SharedKeys.v11851, maskMove109)]⟩,
     ⟨(blockIndex 9), (blockIndex 317), mark9, mark317, template44, [
       (EN.Certificate.SharedKeys.v11886, maskMove109)]⟩,
     ⟨(blockIndex 9), (blockIndex 318), mark9, mark318, template44, [
       (EN.Certificate.SharedKeys.v11892, maskMove109)]⟩,
     ⟨(blockIndex 9), (blockIndex 320), mark9, mark320, template44, [
       (EN.Certificate.SharedKeys.v11873, maskMove109)]⟩,
     ⟨(blockIndex 9), (blockIndex 321), mark9, mark321, template44, [
       (EN.Certificate.SharedKeys.v11880, maskMove110)]⟩,
     ⟨(blockIndex 9), (blockIndex 323), mark9, mark323, template44, [
       (EN.Certificate.SharedKeys.v11856, maskMove113)]⟩,
     ⟨(blockIndex 9), (blockIndex 324), mark9, mark324, template44, [
       (EN.Certificate.SharedKeys.v11897, maskMove113)]⟩,
     ⟨(blockIndex 9), (blockIndex 325), mark9, mark325, template44, [
       (EN.Certificate.SharedKeys.v11902, maskMove114)]⟩,
     ⟨(blockIndex 9), (blockIndex 327), mark9, mark327, template45, [
       (EN.Certificate.SharedKeys.v11917, maskMove116)]⟩,
     ⟨(blockIndex 9), (blockIndex 328), mark9, mark328, template45, [
       (EN.Certificate.SharedKeys.v11927, maskMove116)]⟩,
     ⟨(blockIndex 9), (blockIndex 329), mark9, mark329, template45, [
       (EN.Certificate.SharedKeys.v11932, maskMove116)]⟩,
     ⟨(blockIndex 9), (blockIndex 331), mark9, mark331, template45, [
       (EN.Certificate.SharedKeys.v11917, maskMove120)]⟩,
     ⟨(blockIndex 9), (blockIndex 332), mark9, mark332, template45, [
       (EN.Certificate.SharedKeys.v11937, maskMove123)]⟩,
     ⟨(blockIndex 9), (blockIndex 333), mark9, mark333, template45, [
       (EN.Certificate.SharedKeys.v11942, maskMove124)]⟩,
     ⟨(blockIndex 9), (blockIndex 335), mark9, mark335, template45, [
       (EN.Certificate.SharedKeys.v11921, maskMove128)]⟩,
     ⟨(blockIndex 9), (blockIndex 336), mark9, mark336, template45, [
       (EN.Certificate.SharedKeys.v11937, maskMove125)]⟩,
     ⟨(blockIndex 9), (blockIndex 337), mark9, mark337, template45, [
       (EN.Certificate.SharedKeys.v11942, maskMove126)]⟩,
     ⟨(blockIndex 10), (blockIndex 10), mark10, mark10, template46, [
       (EN.Certificate.SharedKeys.v16079, maskMove131), (EN.Certificate.SharedKeys.v17507,
       maskMove509)]⟩,
     ⟨(blockIndex 10), (blockIndex 12), mark10, mark12, template46, [
       (EN.Certificate.SharedKeys.v16080, maskMove131), (EN.Certificate.SharedKeys.v17508,
       maskMove509)]⟩,
     ⟨(blockIndex 10), (blockIndex 15), mark10, mark15, template46, [
       (EN.Certificate.SharedKeys.v16081, maskMove132), (EN.Certificate.SharedKeys.v17504,
       maskMove510)]⟩,
     ⟨(blockIndex 10), (blockIndex 16), mark10, mark16, template47, [
       (EN.Certificate.SharedKeys.v04417, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 17), mark10, mark17, template46, [
       (EN.Certificate.SharedKeys.v16082, maskMove131), (EN.Certificate.SharedKeys.v17509,
       maskMove509)]⟩] (by checked_rfl)

end Representatives0640

namespace Representatives0672


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 18), mark10, mark18, template47, [
      (EN.Certificate.SharedKeys.v04424, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 19), mark10, mark19, template46, [
       (EN.Certificate.SharedKeys.v16083, maskMove131), (EN.Certificate.SharedKeys.v17510,
       maskMove509)]⟩,
     ⟨(blockIndex 10), (blockIndex 24), mark10, mark24, template49, [
       (EN.Certificate.SharedKeys.v04398, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 25), mark10, mark25, template48, [
       (EN.Certificate.SharedKeys.v16100, maskMove133), (EN.Certificate.SharedKeys.v17562,
       maskMove511)]⟩,
     ⟨(blockIndex 10), (blockIndex 26), mark10, mark26, template49, [
       (EN.Certificate.SharedKeys.v04404, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 27), mark10, mark27, template48, [
       (EN.Certificate.SharedKeys.v16101, maskMove133), (EN.Certificate.SharedKeys.v17563,
       maskMove511)]⟩,
     ⟨(blockIndex 10), (blockIndex 31), mark10, mark31, template48, [
       (EN.Certificate.SharedKeys.v16103, maskMove133), (EN.Certificate.SharedKeys.v17564,
       maskMove511)]⟩,
     ⟨(blockIndex 10), (blockIndex 33), mark10, mark33, template48, [
       (EN.Certificate.SharedKeys.v16104, maskMove133), (EN.Certificate.SharedKeys.v17565,
       maskMove511)]⟩,
     ⟨(blockIndex 10), (blockIndex 36), mark10, mark36, template48, [
       (EN.Certificate.SharedKeys.v16105, maskMove133), (EN.Certificate.SharedKeys.v17560,
       maskMove513)]⟩,
     ⟨(blockIndex 10), (blockIndex 37), mark10, mark37, template50, [
       (EN.Certificate.SharedKeys.v16118, maskMove136), (EN.Certificate.SharedKeys.v17595,
       maskMove514)]⟩,
     ⟨(blockIndex 10), (blockIndex 38), mark10, mark38, template50, [
       (EN.Certificate.SharedKeys.v16121, maskMove136), (EN.Certificate.SharedKeys.v17610,
       maskMove514)]⟩,
     ⟨(blockIndex 10), (blockIndex 39), mark10, mark39, template50, [
       (EN.Certificate.SharedKeys.v16122, maskMove136), (EN.Certificate.SharedKeys.v17611,
       maskMove514)]⟩,
     ⟨(blockIndex 10), (blockIndex 41), mark10, mark41, template50, [
       (EN.Certificate.SharedKeys.v16122, maskMove137), (EN.Certificate.SharedKeys.v17601,
       maskMove514)]⟩,
     ⟨(blockIndex 10), (blockIndex 42), mark10, mark42, template50, [
       (EN.Certificate.SharedKeys.v16124, maskMove136), (EN.Certificate.SharedKeys.v17613,
       maskMove514)]⟩,
     ⟨(blockIndex 10), (blockIndex 43), mark10, mark43, template50, [
       (EN.Certificate.SharedKeys.v16125, maskMove136), (EN.Certificate.SharedKeys.v17614,
       maskMove514)]⟩,
     ⟨(blockIndex 10), (blockIndex 45), mark10, mark45, template50, [
       (EN.Certificate.SharedKeys.v16125, maskMove137), (EN.Certificate.SharedKeys.v17612,
       maskMove514)]⟩,
     ⟨(blockIndex 10), (blockIndex 46), mark10, mark46, template51, [
       (EN.Certificate.SharedKeys.v04380, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 47), mark10, mark47, template52, [
       (EN.Certificate.SharedKeys.v17081, maskMove145), (EN.Certificate.SharedKeys.v20237,
       maskMove519)]⟩,
     ⟨(blockIndex 10), (blockIndex 48), mark10, mark48, template51, [
       (EN.Certificate.SharedKeys.v04397, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 49), mark10, mark49, template52, [
       (EN.Certificate.SharedKeys.v17087, maskMove145), (EN.Certificate.SharedKeys.v20244,
       maskMove519)]⟩,
     ⟨(blockIndex 10), (blockIndex 50), mark10, mark50, template51, [
       (EN.Certificate.SharedKeys.v04403, maskMove14)]⟩,
     ⟨(blockIndex 10), (blockIndex 51), mark10, mark51, template52, [
       (EN.Certificate.SharedKeys.v17088, maskMove145), (EN.Certificate.SharedKeys.v20246,
       maskMove519)]⟩,
     ⟨(blockIndex 10), (blockIndex 54), mark10, mark54, template51, [
       (EN.Certificate.SharedKeys.v04415, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 55), mark10, mark55, template52, [
       (EN.Certificate.SharedKeys.v17090, maskMove145), (EN.Certificate.SharedKeys.v20247,
       maskMove519)]⟩,
     ⟨(blockIndex 10), (blockIndex 56), mark10, mark56, template51, [
       (EN.Certificate.SharedKeys.v04422, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 57), mark10, mark57, template52, [
       (EN.Certificate.SharedKeys.v17091, maskMove145), (EN.Certificate.SharedKeys.v20248,
       maskMove519)]⟩,
     ⟨(blockIndex 10), (blockIndex 60), mark10, mark60, template52, [
       (EN.Certificate.SharedKeys.v17092, maskMove145), (EN.Certificate.SharedKeys.v20249,
       maskMove519)]⟩,
     ⟨(blockIndex 10), (blockIndex 61), mark10, mark61, template53, [
       (EN.Certificate.SharedKeys.v17198, maskMove146), (EN.Certificate.SharedKeys.v20316,
       maskMove520)]⟩,
     ⟨(blockIndex 10), (blockIndex 62), mark10, mark62, template53, [
       (EN.Certificate.SharedKeys.v17205, maskMove146), (EN.Certificate.SharedKeys.v20331,
       maskMove520)]⟩,
     ⟨(blockIndex 10), (blockIndex 63), mark10, mark63, template53, [
       (EN.Certificate.SharedKeys.v17207, maskMove146), (EN.Certificate.SharedKeys.v20333,
       maskMove520)]⟩,
     ⟨(blockIndex 10), (blockIndex 65), mark10, mark65, template53, [
       (EN.Certificate.SharedKeys.v17206, maskMove146), (EN.Certificate.SharedKeys.v20324,
       maskMove520)]⟩,
     ⟨(blockIndex 10), (blockIndex 66), mark10, mark66, template53, [
       (EN.Certificate.SharedKeys.v17209, maskMove146), (EN.Certificate.SharedKeys.v20334,
       maskMove520)]⟩] (by checked_rfl)

end Representatives0672

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0704


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 67), mark10, mark67, template53, [
      (EN.Certificate.SharedKeys.v17210, maskMove146), (EN.Certificate.SharedKeys.v20335,
      maskMove520)]⟩,
     ⟨(blockIndex 10), (blockIndex 69), mark10, mark69, template53, [
       (EN.Certificate.SharedKeys.v17211, maskMove146), (EN.Certificate.SharedKeys.v20336,
       maskMove520)]⟩,
     ⟨(blockIndex 10), (blockIndex 70), mark10, mark70, template54, [
       (EN.Certificate.SharedKeys.v17353, maskMove154), (EN.Certificate.SharedKeys.v20503,
       maskMove525)]⟩,
     ⟨(blockIndex 10), (blockIndex 71), mark10, mark71, template54, [
       (EN.Certificate.SharedKeys.v17360, maskMove154), (EN.Certificate.SharedKeys.v20511,
       maskMove525)]⟩,
     ⟨(blockIndex 10), (blockIndex 72), mark10, mark72, template54, [
       (EN.Certificate.SharedKeys.v17361, maskMove154), (EN.Certificate.SharedKeys.v20513,
       maskMove525)]⟩,
     ⟨(blockIndex 10), (blockIndex 74), mark10, mark74, template54, [
       (EN.Certificate.SharedKeys.v17363, maskMove154), (EN.Certificate.SharedKeys.v20515,
       maskMove525)]⟩,
     ⟨(blockIndex 10), (blockIndex 75), mark10, mark75, template54, [
       (EN.Certificate.SharedKeys.v17365, maskMove154), (EN.Certificate.SharedKeys.v20516,
       maskMove525)]⟩,
     ⟨(blockIndex 10), (blockIndex 77), mark10, mark77, template54, [
       (EN.Certificate.SharedKeys.v17364, maskMove154), (EN.Certificate.SharedKeys.v20514,
       maskMove525)]⟩,
     ⟨(blockIndex 10), (blockIndex 78), mark10, mark78, template54, [
       (EN.Certificate.SharedKeys.v17366, maskMove154), (EN.Certificate.SharedKeys.v20517,
       maskMove525)]⟩,
     ⟨(blockIndex 10), (blockIndex 79), mark10, mark79, template55, [
       (EN.Certificate.SharedKeys.v17419, maskMove155), (EN.Certificate.SharedKeys.v20600,
       maskMove526)]⟩,
     ⟨(blockIndex 10), (blockIndex 80), mark10, mark80, template55, [
       (EN.Certificate.SharedKeys.v17425, maskMove155), (EN.Certificate.SharedKeys.v20617,
       maskMove526)]⟩,
     ⟨(blockIndex 10), (blockIndex 81), mark10, mark81, template55, [
       (EN.Certificate.SharedKeys.v17427, maskMove155), (EN.Certificate.SharedKeys.v20619,
       maskMove526)]⟩,
     ⟨(blockIndex 10), (blockIndex 83), mark10, mark83, template55, [
       (EN.Certificate.SharedKeys.v17426, maskMove155), (EN.Certificate.SharedKeys.v20609,
       maskMove526)]⟩,
     ⟨(blockIndex 10), (blockIndex 84), mark10, mark84, template55, [
       (EN.Certificate.SharedKeys.v17429, maskMove155), (EN.Certificate.SharedKeys.v20621,
       maskMove526)]⟩,
     ⟨(blockIndex 10), (blockIndex 85), mark10, mark85, template55, [
       (EN.Certificate.SharedKeys.v17431, maskMove155), (EN.Certificate.SharedKeys.v20622,
       maskMove526)]⟩,
     ⟨(blockIndex 10), (blockIndex 87), mark10, mark87, template55, [
       (EN.Certificate.SharedKeys.v17430, maskMove155), (EN.Certificate.SharedKeys.v20620,
       maskMove526)]⟩,
     ⟨(blockIndex 10), (blockIndex 88), mark10, mark88, template55, [
       (EN.Certificate.SharedKeys.v17432, maskMove155), (EN.Certificate.SharedKeys.v20623,
       maskMove526)]⟩,
     ⟨(blockIndex 10), (blockIndex 89), mark10, mark89, template73, [
       (EN.Certificate.SharedKeys.v04379, maskMove13)]⟩,
     ⟨(blockIndex 10), (blockIndex 90), mark10, mark90, template74, [
       (EN.Certificate.SharedKeys.v17082, maskMove187), (EN.Certificate.SharedKeys.v20239,
       maskMove557)]⟩,
     ⟨(blockIndex 10), (blockIndex 91), mark10, mark91, template73, [
       (EN.Certificate.SharedKeys.v04396, maskMove13)]⟩,
     ⟨(blockIndex 10), (blockIndex 92), mark10, mark92, template74, [
       (EN.Certificate.SharedKeys.v17093, maskMove187), (EN.Certificate.SharedKeys.v20257,
       maskMove557)]⟩,
     ⟨(blockIndex 10), (blockIndex 93), mark10, mark93, template73, [
       (EN.Certificate.SharedKeys.v04403, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 94), mark10, mark94, template74, [
       (EN.Certificate.SharedKeys.v17088, maskMove187), (EN.Certificate.SharedKeys.v20246,
       maskMove557)]⟩,
     ⟨(blockIndex 10), (blockIndex 95), mark10, mark95, template73, [
       (EN.Certificate.SharedKeys.v04402, maskMove13)]⟩,
     ⟨(blockIndex 10), (blockIndex 96), mark10, mark96, template74, [
       (EN.Certificate.SharedKeys.v17094, maskMove187), (EN.Certificate.SharedKeys.v20258,
       maskMove557)]⟩,
     ⟨(blockIndex 10), (blockIndex 97), mark10, mark97, template73, [
       (EN.Certificate.SharedKeys.v04414, maskMove13)]⟩,
     ⟨(blockIndex 10), (blockIndex 98), mark10, mark98, template74, [
       (EN.Certificate.SharedKeys.v17097, maskMove187), (EN.Certificate.SharedKeys.v20260,
       maskMove557)]⟩,
     ⟨(blockIndex 10), (blockIndex 99), mark10, mark99, template73, [
       (EN.Certificate.SharedKeys.v04421, maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 100), mark10, mark100, template74, [
       (EN.Certificate.SharedKeys.v17096, maskMove187), (EN.Certificate.SharedKeys.v20259,
       maskMove557)]⟩,
     ⟨(blockIndex 10), (blockIndex 101), mark10, mark101, template73, [
       (EN.Certificate.SharedKeys.v04420, maskMove13)]⟩,
     ⟨(blockIndex 10), (blockIndex 102), mark10, mark102, template74, [
       (EN.Certificate.SharedKeys.v17098, maskMove187), (EN.Certificate.SharedKeys.v20261,
       maskMove557)]⟩,
     ⟨(blockIndex 10), (blockIndex 103), mark10, mark103, template74, [
       (EN.Certificate.SharedKeys.v17099, maskMove187), (EN.Certificate.SharedKeys.v20262,
       maskMove557)]⟩] (by checked_rfl)

end Representatives0704

namespace Representatives0736


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 104), mark10, mark104, template75, [
      (EN.Certificate.SharedKeys.v17200, maskMove189), (EN.Certificate.SharedKeys.v20318,
      maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 105), mark10, mark105, template75, [
       (EN.Certificate.SharedKeys.v17218, maskMove189), (EN.Certificate.SharedKeys.v20344,
       maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 106), mark10, mark106, template75, [
       (EN.Certificate.SharedKeys.v17207, maskMove189), (EN.Certificate.SharedKeys.v20333,
       maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 107), mark10, mark107, template75, [
       (EN.Certificate.SharedKeys.v17219, maskMove189), (EN.Certificate.SharedKeys.v20345,
       maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 108), mark10, mark108, template75, [
       (EN.Certificate.SharedKeys.v17213, maskMove189), (EN.Certificate.SharedKeys.v20326,
       maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 109), mark10, mark109, template75, [
       (EN.Certificate.SharedKeys.v17222, maskMove189), (EN.Certificate.SharedKeys.v20347,
       maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 110), mark10, mark110, template75, [
       (EN.Certificate.SharedKeys.v17221, maskMove189), (EN.Certificate.SharedKeys.v20346,
       maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 111), mark10, mark111, template75, [
       (EN.Certificate.SharedKeys.v17223, maskMove189), (EN.Certificate.SharedKeys.v20348,
       maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 112), mark10, mark112, template75, [
       (EN.Certificate.SharedKeys.v17224, maskMove189), (EN.Certificate.SharedKeys.v20349,
       maskMove559)]⟩,
     ⟨(blockIndex 10), (blockIndex 113), mark10, mark113, template76, [
       (EN.Certificate.SharedKeys.v17354, maskMove194), (EN.Certificate.SharedKeys.v20505,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 114), mark10, mark114, template76, [
       (EN.Certificate.SharedKeys.v17367, maskMove194), (EN.Certificate.SharedKeys.v20526,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 115), mark10, mark115, template76, [
       (EN.Certificate.SharedKeys.v17361, maskMove194), (EN.Certificate.SharedKeys.v20513,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 116), mark10, mark116, template76, [
       (EN.Certificate.SharedKeys.v17368, maskMove194), (EN.Certificate.SharedKeys.v20527,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 117), mark10, mark117, template76, [
       (EN.Certificate.SharedKeys.v17372, maskMove194), (EN.Certificate.SharedKeys.v20530,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 118), mark10, mark118, template76, [
       (EN.Certificate.SharedKeys.v17370, maskMove194), (EN.Certificate.SharedKeys.v20529,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 119), mark10, mark119, template76, [
       (EN.Certificate.SharedKeys.v17373, maskMove194), (EN.Certificate.SharedKeys.v20531,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 120), mark10, mark120, template76, [
       (EN.Certificate.SharedKeys.v17371, maskMove194), (EN.Certificate.SharedKeys.v20528,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 121), mark10, mark121, template76, [
       (EN.Certificate.SharedKeys.v17374, maskMove194), (EN.Certificate.SharedKeys.v20532,
       maskMove564)]⟩,
     ⟨(blockIndex 10), (blockIndex 122), mark10, mark122, template77, [
       (EN.Certificate.SharedKeys.v17420, maskMove196), (EN.Certificate.SharedKeys.v20602,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 123), mark10, mark123, template77, [
       (EN.Certificate.SharedKeys.v17433, maskMove196), (EN.Certificate.SharedKeys.v20632,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 124), mark10, mark124, template77, [
       (EN.Certificate.SharedKeys.v17427, maskMove196), (EN.Certificate.SharedKeys.v20619,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 125), mark10, mark125, template77, [
       (EN.Certificate.SharedKeys.v17434, maskMove196), (EN.Certificate.SharedKeys.v20633,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 126), mark10, mark126, template77, [
       (EN.Certificate.SharedKeys.v17427, maskMove197), (EN.Certificate.SharedKeys.v20611,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 127), mark10, mark127, template77, [
       (EN.Certificate.SharedKeys.v17437, maskMove196), (EN.Certificate.SharedKeys.v20636,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 128), mark10, mark128, template77, [
       (EN.Certificate.SharedKeys.v17436, maskMove196), (EN.Certificate.SharedKeys.v20635,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 129), mark10, mark129, template77, [
       (EN.Certificate.SharedKeys.v17438, maskMove196), (EN.Certificate.SharedKeys.v20637,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 130), mark10, mark130, template77, [
       (EN.Certificate.SharedKeys.v17436, maskMove197), (EN.Certificate.SharedKeys.v20634,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 131), mark10, mark131, template77, [
       (EN.Certificate.SharedKeys.v17439, maskMove196), (EN.Certificate.SharedKeys.v20638,
       maskMove566)]⟩,
     ⟨(blockIndex 10), (blockIndex 132), mark10, mark132, template56, [
       (EN.Certificate.SharedKeys.v19226, maskMove225), (EN.Certificate.SharedKeys.v21188,
       maskMove586)]⟩,
     ⟨(blockIndex 10), (blockIndex 133), mark10, mark133, template56, [
       (EN.Certificate.SharedKeys.v19232, maskMove225), (EN.Certificate.SharedKeys.v21195,
       maskMove586)]⟩,
     ⟨(blockIndex 10), (blockIndex 134), mark10, mark134, template56, [
       (EN.Certificate.SharedKeys.v19233, maskMove225), (EN.Certificate.SharedKeys.v21196,
       maskMove586)]⟩,
     ⟨(blockIndex 10), (blockIndex 135), mark10, mark135, template56, [
       (EN.Certificate.SharedKeys.v19234, maskMove225), (EN.Certificate.SharedKeys.v21198,
       maskMove586)]⟩] (by checked_rfl)

end Representatives0736

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0768


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 136), mark10, mark136, template56, [
      (EN.Certificate.SharedKeys.v19236, maskMove225), (EN.Certificate.SharedKeys.v21199,
      maskMove586)]⟩,
     ⟨(blockIndex 10), (blockIndex 137), mark10, mark137, template56, [
       (EN.Certificate.SharedKeys.v19237, maskMove225), (EN.Certificate.SharedKeys.v21200,
       maskMove586)]⟩,
     ⟨(blockIndex 10), (blockIndex 138), mark10, mark138, template56, [
       (EN.Certificate.SharedKeys.v19238, maskMove225), (EN.Certificate.SharedKeys.v21201,
       maskMove586)]⟩,
     ⟨(blockIndex 10), (blockIndex 139), mark10, mark139, template56, [
       (EN.Certificate.SharedKeys.v19239, maskMove225), (EN.Certificate.SharedKeys.v21202,
       maskMove586)]⟩,
     ⟨(blockIndex 10), (blockIndex 140), mark10, mark140, template56, [
       (EN.Certificate.SharedKeys.v19240, maskMove225), (EN.Certificate.SharedKeys.v21203,
       maskMove586)]⟩,
     ⟨(blockIndex 10), (blockIndex 141), mark10, mark141, template57, [
       (EN.Certificate.SharedKeys.v19295, maskMove227), (EN.Certificate.SharedKeys.v21231,
       maskMove588)]⟩,
     ⟨(blockIndex 10), (blockIndex 142), mark10, mark142, template57, [
       (EN.Certificate.SharedKeys.v19308, maskMove227), (EN.Certificate.SharedKeys.v21238,
       maskMove588)]⟩,
     ⟨(blockIndex 10), (blockIndex 143), mark10, mark143, template57, [
       (EN.Certificate.SharedKeys.v19309, maskMove227), (EN.Certificate.SharedKeys.v21239,
       maskMove588)]⟩,
     ⟨(blockIndex 10), (blockIndex 144), mark10, mark144, template57, [
       (EN.Certificate.SharedKeys.v19310, maskMove227), (EN.Certificate.SharedKeys.v21240,
       maskMove590)]⟩,
     ⟨(blockIndex 10), (blockIndex 145), mark10, mark145, template57, [
       (EN.Certificate.SharedKeys.v19302, maskMove227), (EN.Certificate.SharedKeys.v21231,
       maskMove590)]⟩,
     ⟨(blockIndex 10), (blockIndex 146), mark10, mark146, template57, [
       (EN.Certificate.SharedKeys.v19312, maskMove227), (EN.Certificate.SharedKeys.v21241,
       maskMove588)]⟩,
     ⟨(blockIndex 10), (blockIndex 147), mark10, mark147, template57, [
       (EN.Certificate.SharedKeys.v19313, maskMove227), (EN.Certificate.SharedKeys.v21242,
       maskMove588)]⟩,
     ⟨(blockIndex 10), (blockIndex 148), mark10, mark148, template57, [
       (EN.Certificate.SharedKeys.v19314, maskMove227), (EN.Certificate.SharedKeys.v21243,
       maskMove588)]⟩,
     ⟨(blockIndex 10), (blockIndex 149), mark10, mark149, template57, [
       (EN.Certificate.SharedKeys.v19315, maskMove227), (EN.Certificate.SharedKeys.v21241,
       maskMove590)]⟩,
     ⟨(blockIndex 10), (blockIndex 150), mark10, mark150, template57, [
       (EN.Certificate.SharedKeys.v19316, maskMove227), (EN.Certificate.SharedKeys.v21242,
       maskMove590)]⟩,
     ⟨(blockIndex 10), (blockIndex 151), mark10, mark151, template58, [
       (EN.Certificate.SharedKeys.v19761, maskMove234), (EN.Certificate.SharedKeys.v21301,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 152), mark10, mark152, template58, [
       (EN.Certificate.SharedKeys.v19768, maskMove234), (EN.Certificate.SharedKeys.v21309,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 153), mark10, mark153, template58, [
       (EN.Certificate.SharedKeys.v19769, maskMove234), (EN.Certificate.SharedKeys.v21310,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 154), mark10, mark154, template58, [
       (EN.Certificate.SharedKeys.v19770, maskMove234), (EN.Certificate.SharedKeys.v21312,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 155), mark10, mark155, template58, [
       (EN.Certificate.SharedKeys.v19773, maskMove234), (EN.Certificate.SharedKeys.v21314,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 156), mark10, mark156, template58, [
       (EN.Certificate.SharedKeys.v19774, maskMove234), (EN.Certificate.SharedKeys.v21315,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 157), mark10, mark157, template58, [
       (EN.Certificate.SharedKeys.v19775, maskMove234), (EN.Certificate.SharedKeys.v21316,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 158), mark10, mark158, template58, [
       (EN.Certificate.SharedKeys.v19772, maskMove234), (EN.Certificate.SharedKeys.v21313,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 159), mark10, mark159, template58, [
       (EN.Certificate.SharedKeys.v19776, maskMove234), (EN.Certificate.SharedKeys.v21317,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 160), mark10, mark160, template58, [
       (EN.Certificate.SharedKeys.v19777, maskMove234), (EN.Certificate.SharedKeys.v21318,
       maskMove597)]⟩,
     ⟨(blockIndex 10), (blockIndex 161), mark10, mark161, template59, [
       (EN.Certificate.SharedKeys.v19846, maskMove236), (EN.Certificate.SharedKeys.v21353,
       maskMove599)]⟩,
     ⟨(blockIndex 10), (blockIndex 162), mark10, mark162, template59, [
       (EN.Certificate.SharedKeys.v19861, maskMove236), (EN.Certificate.SharedKeys.v21361,
       maskMove599)]⟩,
     ⟨(blockIndex 10), (blockIndex 163), mark10, mark163, template59, [
       (EN.Certificate.SharedKeys.v19862, maskMove236), (EN.Certificate.SharedKeys.v21362,
       maskMove599)]⟩,
     ⟨(blockIndex 10), (blockIndex 164), mark10, mark164, template59, [
       (EN.Certificate.SharedKeys.v19863, maskMove236), (EN.Certificate.SharedKeys.v21363,
       maskMove601)]⟩,
     ⟨(blockIndex 10), (blockIndex 165), mark10, mark165, template59, [
       (EN.Certificate.SharedKeys.v19854, maskMove236), (EN.Certificate.SharedKeys.v21353,
       maskMove601)]⟩,
     ⟨(blockIndex 10), (blockIndex 166), mark10, mark166, template59, [
       (EN.Certificate.SharedKeys.v19866, maskMove236), (EN.Certificate.SharedKeys.v21365,
       maskMove599)]⟩,
     ⟨(blockIndex 10), (blockIndex 167), mark10, mark167, template59, [
       (EN.Certificate.SharedKeys.v19867, maskMove236), (EN.Certificate.SharedKeys.v21366,
       maskMove599)]⟩] (by checked_rfl)

end Representatives0768

namespace Representatives0800


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 168), mark10, mark168, template59, [
      (EN.Certificate.SharedKeys.v19868, maskMove236), (EN.Certificate.SharedKeys.v21367,
      maskMove599)]⟩,
     ⟨(blockIndex 10), (blockIndex 169), mark10, mark169, template59, [
       (EN.Certificate.SharedKeys.v19865, maskMove236), (EN.Certificate.SharedKeys.v21364,
       maskMove599)]⟩,
     ⟨(blockIndex 10), (blockIndex 170), mark10, mark170, template59, [
       (EN.Certificate.SharedKeys.v19869, maskMove236), (EN.Certificate.SharedKeys.v21365,
       maskMove601)]⟩,
     ⟨(blockIndex 10), (blockIndex 171), mark10, mark171, template59, [
       (EN.Certificate.SharedKeys.v19870, maskMove236), (EN.Certificate.SharedKeys.v21366,
       maskMove601)]⟩,
     ⟨(blockIndex 10), (blockIndex 255), mark10, mark255, template78, [
       (EN.Certificate.SharedKeys.v19227, maskMove338), (EN.Certificate.SharedKeys.v21190,
       maskMove695)]⟩,
     ⟨(blockIndex 10), (blockIndex 256), mark10, mark256, template78, [
       (EN.Certificate.SharedKeys.v19241, maskMove338), (EN.Certificate.SharedKeys.v21211,
       maskMove695)]⟩,
     ⟨(blockIndex 10), (blockIndex 257), mark10, mark257, template78, [
       (EN.Certificate.SharedKeys.v19234, maskMove338), (EN.Certificate.SharedKeys.v21198,
       maskMove695)]⟩,
     ⟨(blockIndex 10), (blockIndex 259), mark10, mark259, template78, [
       (EN.Certificate.SharedKeys.v19244, maskMove338), (EN.Certificate.SharedKeys.v21213,
       maskMove695)]⟩,
     ⟨(blockIndex 10), (blockIndex 260), mark10, mark260, template78, [
       (EN.Certificate.SharedKeys.v19243, maskMove338), (EN.Certificate.SharedKeys.v21212,
       maskMove695)]⟩,
     ⟨(blockIndex 10), (blockIndex 262), mark10, mark262, template78, [
       (EN.Certificate.SharedKeys.v19245, maskMove338), (EN.Certificate.SharedKeys.v21214,
       maskMove695)]⟩,
     ⟨(blockIndex 10), (blockIndex 264), mark10, mark264, template79, [
       (EN.Certificate.SharedKeys.v19296, maskMove339), (EN.Certificate.SharedKeys.v21233,
       maskMove696)]⟩,
     ⟨(blockIndex 10), (blockIndex 265), mark10, mark265, template79, [
       (EN.Certificate.SharedKeys.v19317, maskMove339), (EN.Certificate.SharedKeys.v21244,
       maskMove697)]⟩,
     ⟨(blockIndex 10), (blockIndex 266), mark10, mark266, template79, [
       (EN.Certificate.SharedKeys.v19310, maskMove339), (EN.Certificate.SharedKeys.v21240,
       maskMove697)]⟩,
     ⟨(blockIndex 10), (blockIndex 268), mark10, mark268, template79, [
       (EN.Certificate.SharedKeys.v19303, maskMove339), (EN.Certificate.SharedKeys.v21232,
       maskMove697)]⟩,
     ⟨(blockIndex 10), (blockIndex 269), mark10, mark269, template79, [
       (EN.Certificate.SharedKeys.v19320, maskMove339), (EN.Certificate.SharedKeys.v21249,
       maskMove697)]⟩,
     ⟨(blockIndex 10), (blockIndex 270), mark10, mark270, template79, [
       (EN.Certificate.SharedKeys.v19319, maskMove339), (EN.Certificate.SharedKeys.v21248,
       maskMove697)]⟩,
     ⟨(blockIndex 10), (blockIndex 272), mark10, mark272, template79, [
       (EN.Certificate.SharedKeys.v19321, maskMove339), (EN.Certificate.SharedKeys.v21246,
       maskMove697)]⟩,
     ⟨(blockIndex 10), (blockIndex 274), mark10, mark274, template80, [
       (EN.Certificate.SharedKeys.v19762, maskMove343), (EN.Certificate.SharedKeys.v21303,
       maskMove701)]⟩,
     ⟨(blockIndex 10), (blockIndex 275), mark10, mark275, template80, [
       (EN.Certificate.SharedKeys.v19778, maskMove343), (EN.Certificate.SharedKeys.v21327,
       maskMove701)]⟩,
     ⟨(blockIndex 10), (blockIndex 276), mark10, mark276, template80, [
       (EN.Certificate.SharedKeys.v19770, maskMove343), (EN.Certificate.SharedKeys.v21312,
       maskMove701)]⟩,
     ⟨(blockIndex 10), (blockIndex 278), mark10, mark278, template80, [
       (EN.Certificate.SharedKeys.v19782, maskMove343), (EN.Certificate.SharedKeys.v21330,
       maskMove701)]⟩,
     ⟨(blockIndex 10), (blockIndex 279), mark10, mark279, template80, [
       (EN.Certificate.SharedKeys.v19781, maskMove343), (EN.Certificate.SharedKeys.v21329,
       maskMove701)]⟩,
     ⟨(blockIndex 10), (blockIndex 281), mark10, mark281, template80, [
       (EN.Certificate.SharedKeys.v19780, maskMove343), (EN.Certificate.SharedKeys.v21328,
       maskMove701)]⟩,
     ⟨(blockIndex 10), (blockIndex 282), mark10, mark282, template80, [
       (EN.Certificate.SharedKeys.v19783, maskMove343), (EN.Certificate.SharedKeys.v21331,
       maskMove701)]⟩,
     ⟨(blockIndex 10), (blockIndex 284), mark10, mark284, template81, [
       (EN.Certificate.SharedKeys.v19847, maskMove344), (EN.Certificate.SharedKeys.v21355,
       maskMove702)]⟩,
     ⟨(blockIndex 10), (blockIndex 285), mark10, mark285, template81, [
       (EN.Certificate.SharedKeys.v19871, maskMove344), (EN.Certificate.SharedKeys.v21368,
       maskMove703)]⟩,
     ⟨(blockIndex 10), (blockIndex 286), mark10, mark286, template81, [
       (EN.Certificate.SharedKeys.v19863, maskMove344), (EN.Certificate.SharedKeys.v21363,
       maskMove703)]⟩,
     ⟨(blockIndex 10), (blockIndex 288), mark10, mark288, template81, [
       (EN.Certificate.SharedKeys.v19855, maskMove344), (EN.Certificate.SharedKeys.v21354,
       maskMove703)]⟩,
     ⟨(blockIndex 10), (blockIndex 289), mark10, mark289, template81, [
       (EN.Certificate.SharedKeys.v19875, maskMove344), (EN.Certificate.SharedKeys.v21374,
       maskMove703)]⟩,
     ⟨(blockIndex 10), (blockIndex 290), mark10, mark290, template81, [
       (EN.Certificate.SharedKeys.v19874, maskMove344), (EN.Certificate.SharedKeys.v21373,
       maskMove703)]⟩,
     ⟨(blockIndex 10), (blockIndex 292), mark10, mark292, template81, [
       (EN.Certificate.SharedKeys.v19873, maskMove344), (EN.Certificate.SharedKeys.v21370,
       maskMove703)]⟩,
     ⟨(blockIndex 10), (blockIndex 293), mark10, mark293, template81, [
       (EN.Certificate.SharedKeys.v19876, maskMove344), (EN.Certificate.SharedKeys.v21371,
       maskMove703)]⟩] (by checked_rfl)

end Representatives0800

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0832


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 295), mark10, mark295, template60, [
      (EN.Certificate.SharedKeys.v20894, maskMove375), (EN.Certificate.SharedKeys.v21417,
      maskMove734)]⟩,
     ⟨(blockIndex 10), (blockIndex 296), mark10, mark296, template60, [
       (EN.Certificate.SharedKeys.v20898, maskMove375), (EN.Certificate.SharedKeys.v21422,
       maskMove734)]⟩,
     ⟨(blockIndex 10), (blockIndex 297), mark10, mark297, template60, [
       (EN.Certificate.SharedKeys.v20899, maskMove375), (EN.Certificate.SharedKeys.v21423,
       maskMove734)]⟩,
     ⟨(blockIndex 10), (blockIndex 299), mark10, mark299, template60, [
       (EN.Certificate.SharedKeys.v20901, maskMove375), (EN.Certificate.SharedKeys.v21428,
       maskMove734)]⟩,
     ⟨(blockIndex 10), (blockIndex 300), mark10, mark300, template60, [
       (EN.Certificate.SharedKeys.v20902, maskMove375), (EN.Certificate.SharedKeys.v21429,
       maskMove734)]⟩,
     ⟨(blockIndex 10), (blockIndex 302), mark10, mark302, template60, [
       (EN.Certificate.SharedKeys.v20903, maskMove375), (EN.Certificate.SharedKeys.v21425,
       maskMove734)]⟩,
     ⟨(blockIndex 10), (blockIndex 303), mark10, mark303, template60, [
       (EN.Certificate.SharedKeys.v20904, maskMove375), (EN.Certificate.SharedKeys.v21426,
       maskMove734)]⟩,
     ⟨(blockIndex 10), (blockIndex 305), mark10, mark305, template61, [
       (EN.Certificate.SharedKeys.v20916, maskMove377), (EN.Certificate.SharedKeys.v21451,
       maskMove736)]⟩,
     ⟨(blockIndex 10), (blockIndex 306), mark10, mark306, template61, [
       (EN.Certificate.SharedKeys.v20920, maskMove377), (EN.Certificate.SharedKeys.v21456,
       maskMove736)]⟩,
     ⟨(blockIndex 10), (blockIndex 307), mark10, mark307, template61, [
       (EN.Certificate.SharedKeys.v20921, maskMove377), (EN.Certificate.SharedKeys.v21457,
       maskMove736)]⟩,
     ⟨(blockIndex 10), (blockIndex 309), mark10, mark309, template61, [
       (EN.Certificate.SharedKeys.v20916, maskMove379), (EN.Certificate.SharedKeys.v21445,
       maskMove736)]⟩,
     ⟨(blockIndex 10), (blockIndex 310), mark10, mark310, template61, [
       (EN.Certificate.SharedKeys.v20923, maskMove377), (EN.Certificate.SharedKeys.v21462,
       maskMove736)]⟩,
     ⟨(blockIndex 10), (blockIndex 311), mark10, mark311, template61, [
       (EN.Certificate.SharedKeys.v20924, maskMove377), (EN.Certificate.SharedKeys.v21463,
       maskMove736)]⟩,
     ⟨(blockIndex 10), (blockIndex 313), mark10, mark313, template61, [
       (EN.Certificate.SharedKeys.v20923, maskMove379), (EN.Certificate.SharedKeys.v21459,
       maskMove736)]⟩,
     ⟨(blockIndex 10), (blockIndex 314), mark10, mark314, template61, [
       (EN.Certificate.SharedKeys.v20924, maskMove379), (EN.Certificate.SharedKeys.v21460,
       maskMove736)]⟩,
     ⟨(blockIndex 10), (blockIndex 316), mark10, mark316, template62, [
       (EN.Certificate.SharedKeys.v21042, maskMove383), (EN.Certificate.SharedKeys.v21478,
       maskMove746)]⟩,
     ⟨(blockIndex 10), (blockIndex 317), mark10, mark317, template62, [
       (EN.Certificate.SharedKeys.v21047, maskMove383), (EN.Certificate.SharedKeys.v21484,
       maskMove746)]⟩,
     ⟨(blockIndex 10), (blockIndex 318), mark10, mark318, template62, [
       (EN.Certificate.SharedKeys.v21048, maskMove383), (EN.Certificate.SharedKeys.v21485,
       maskMove746)]⟩,
     ⟨(blockIndex 10), (blockIndex 320), mark10, mark320, template62, [
       (EN.Certificate.SharedKeys.v21051, maskMove383), (EN.Certificate.SharedKeys.v21490,
       maskMove746)]⟩,
     ⟨(blockIndex 10), (blockIndex 321), mark10, mark321, template62, [
       (EN.Certificate.SharedKeys.v21052, maskMove383), (EN.Certificate.SharedKeys.v21491,
       maskMove746)]⟩,
     ⟨(blockIndex 10), (blockIndex 323), mark10, mark323, template62, [
       (EN.Certificate.SharedKeys.v21050, maskMove383), (EN.Certificate.SharedKeys.v21481,
       maskMove748)]⟩,
     ⟨(blockIndex 10), (blockIndex 324), mark10, mark324, template62, [
       (EN.Certificate.SharedKeys.v21053, maskMove383), (EN.Certificate.SharedKeys.v21487,
       maskMove746)]⟩,
     ⟨(blockIndex 10), (blockIndex 325), mark10, mark325, template62, [
       (EN.Certificate.SharedKeys.v21054, maskMove383), (EN.Certificate.SharedKeys.v21488,
       maskMove746)]⟩,
     ⟨(blockIndex 10), (blockIndex 327), mark10, mark327, template63, [
       (EN.Certificate.SharedKeys.v21070, maskMove385), (EN.Certificate.SharedKeys.v21503,
       maskMove750)]⟩,
     ⟨(blockIndex 10), (blockIndex 328), mark10, mark328, template63, [
       (EN.Certificate.SharedKeys.v21075, maskMove385), (EN.Certificate.SharedKeys.v21509,
       maskMove750)]⟩,
     ⟨(blockIndex 10), (blockIndex 329), mark10, mark329, template63, [
       (EN.Certificate.SharedKeys.v21076, maskMove385), (EN.Certificate.SharedKeys.v21510,
       maskMove750)]⟩,
     ⟨(blockIndex 10), (blockIndex 331), mark10, mark331, template63, [
       (EN.Certificate.SharedKeys.v21070, maskMove387), (EN.Certificate.SharedKeys.v21499,
       maskMove750)]⟩,
     ⟨(blockIndex 10), (blockIndex 332), mark10, mark332, template63, [
       (EN.Certificate.SharedKeys.v21079, maskMove385), (EN.Certificate.SharedKeys.v21515,
       maskMove750)]⟩,
     ⟨(blockIndex 10), (blockIndex 333), mark10, mark333, template63, [
       (EN.Certificate.SharedKeys.v21080, maskMove385), (EN.Certificate.SharedKeys.v21516,
       maskMove750)]⟩,
     ⟨(blockIndex 10), (blockIndex 335), mark10, mark335, template63, [
       (EN.Certificate.SharedKeys.v21078, maskMove385), (EN.Certificate.SharedKeys.v21506,
       maskMove752)]⟩,
     ⟨(blockIndex 10), (blockIndex 336), mark10, mark336, template63, [
       (EN.Certificate.SharedKeys.v21079, maskMove387), (EN.Certificate.SharedKeys.v21512,
       maskMove750)]⟩,
     ⟨(blockIndex 10), (blockIndex 337), mark10, mark337, template63, [
       (EN.Certificate.SharedKeys.v21080, maskMove387), (EN.Certificate.SharedKeys.v21513,
       maskMove750)]⟩] (by checked_rfl)

end Representatives0832

namespace Representatives0864


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 15), mark15, mark15, template46, [
      (EN.Certificate.SharedKeys.v16085, maskMove131), (EN.Certificate.SharedKeys.v17503,
      maskMove509)]⟩,
     ⟨(blockIndex 15), (blockIndex 16), mark15, mark16, template47, [
       (EN.Certificate.SharedKeys.v04435, maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 17), mark15, mark17, template46, [
       (EN.Certificate.SharedKeys.v16086, maskMove131), (EN.Certificate.SharedKeys.v17505,
       maskMove509)]⟩,
     ⟨(blockIndex 15), (blockIndex 24), mark15, mark24, template49, [
       (EN.Certificate.SharedKeys.v04410, maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 25), mark15, mark25, template48, [
       (EN.Certificate.SharedKeys.v16102, maskMove133), (EN.Certificate.SharedKeys.v17558,
       maskMove511)]⟩,
     ⟨(blockIndex 15), (blockIndex 36), mark15, mark36, template48, [
       (EN.Certificate.SharedKeys.v16107, maskMove133), (EN.Certificate.SharedKeys.v17559,
       maskMove511)]⟩,
     ⟨(blockIndex 15), (blockIndex 37), mark15, mark37, template50, [
       (EN.Certificate.SharedKeys.v16119, maskMove136), (EN.Certificate.SharedKeys.v17594,
       maskMove514)]⟩,
     ⟨(blockIndex 15), (blockIndex 38), mark15, mark38, template50, [
       (EN.Certificate.SharedKeys.v16123, maskMove136), (EN.Certificate.SharedKeys.v17606,
       maskMove514)]⟩,
     ⟨(blockIndex 15), (blockIndex 41), mark15, mark41, template50, [
       (EN.Certificate.SharedKeys.v16123, maskMove139), (EN.Certificate.SharedKeys.v17600,
       maskMove514)]⟩,
     ⟨(blockIndex 15), (blockIndex 42), mark15, mark42, template50, [
       (EN.Certificate.SharedKeys.v16127, maskMove136), (EN.Certificate.SharedKeys.v17608,
       maskMove514)]⟩,
     ⟨(blockIndex 15), (blockIndex 45), mark15, mark45, template50, [
       (EN.Certificate.SharedKeys.v16127, maskMove139), (EN.Certificate.SharedKeys.v17607,
       maskMove514)]⟩,
     ⟨(blockIndex 15), (blockIndex 46), mark15, mark46, template51, [
       (EN.Certificate.SharedKeys.v04385, maskMove17)]⟩,
     ⟨(blockIndex 15), (blockIndex 47), mark15, mark47, template52, [
       (EN.Certificate.SharedKeys.v17083, maskMove145), (EN.Certificate.SharedKeys.v20238,
       maskMove519)]⟩,
     ⟨(blockIndex 15), (blockIndex 48), mark15, mark48, template51, [
       (EN.Certificate.SharedKeys.v04409, maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 49), mark15, mark49, template52, [
       (EN.Certificate.SharedKeys.v17089, maskMove145), (EN.Certificate.SharedKeys.v20245,
       maskMove519)]⟩,
     ⟨(blockIndex 15), (blockIndex 50), mark15, mark50, template51, [
       (EN.Certificate.SharedKeys.v04408, maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 51), mark15, mark51, template52, [
       (EN.Certificate.SharedKeys.v17095, maskMove145), (EN.Certificate.SharedKeys.v20252,
       maskMove519)]⟩,
     ⟨(blockIndex 15), (blockIndex 54), mark15, mark54, template51, [
       (EN.Certificate.SharedKeys.v04433, maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 55), mark15, mark55, template52, [
       (EN.Certificate.SharedKeys.v17101, maskMove145), (EN.Certificate.SharedKeys.v20253,
       maskMove519)]⟩,
     ⟨(blockIndex 15), (blockIndex 56), mark15, mark56, template51, [
       (EN.Certificate.SharedKeys.v04432, maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 57), mark15, mark57, template52, [
       (EN.Certificate.SharedKeys.v17102, maskMove145), (EN.Certificate.SharedKeys.v20254,
       maskMove519)]⟩,
     ⟨(blockIndex 15), (blockIndex 60), mark15, mark60, template52, [
       (EN.Certificate.SharedKeys.v17103, maskMove145), (EN.Certificate.SharedKeys.v20255,
       maskMove519)]⟩,
     ⟨(blockIndex 15), (blockIndex 61), mark15, mark61, template53, [
       (EN.Certificate.SharedKeys.v17201, maskMove146), (EN.Certificate.SharedKeys.v20317,
       maskMove520)]⟩,
     ⟨(blockIndex 15), (blockIndex 62), mark15, mark62, template53, [
       (EN.Certificate.SharedKeys.v17208, maskMove146), (EN.Certificate.SharedKeys.v20332,
       maskMove520)]⟩,
     ⟨(blockIndex 15), (blockIndex 63), mark15, mark63, template53, [
       (EN.Certificate.SharedKeys.v17220, maskMove146), (EN.Certificate.SharedKeys.v20339,
       maskMove520)]⟩,
     ⟨(blockIndex 15), (blockIndex 65), mark15, mark65, template53, [
       (EN.Certificate.SharedKeys.v17214, maskMove146), (EN.Certificate.SharedKeys.v20325,
       maskMove520)]⟩,
     ⟨(blockIndex 15), (blockIndex 66), mark15, mark66, template53, [
       (EN.Certificate.SharedKeys.v17226, maskMove146), (EN.Certificate.SharedKeys.v20340,
       maskMove520)]⟩,
     ⟨(blockIndex 15), (blockIndex 67), mark15, mark67, template53, [
       (EN.Certificate.SharedKeys.v17227, maskMove146), (EN.Certificate.SharedKeys.v20341,
       maskMove520)]⟩,
     ⟨(blockIndex 15), (blockIndex 69), mark15, mark69, template53, [
       (EN.Certificate.SharedKeys.v17228, maskMove146), (EN.Certificate.SharedKeys.v20342,
       maskMove520)]⟩,
     ⟨(blockIndex 15), (blockIndex 70), mark15, mark70, template54, [
       (EN.Certificate.SharedKeys.v17355, maskMove154), (EN.Certificate.SharedKeys.v20504,
       maskMove525)]⟩,
     ⟨(blockIndex 15), (blockIndex 71), mark15, mark71, template54, [
       (EN.Certificate.SharedKeys.v17362, maskMove154), (EN.Certificate.SharedKeys.v20512,
       maskMove525)]⟩,
     ⟨(blockIndex 15), (blockIndex 72), mark15, mark72, template54, [
       (EN.Certificate.SharedKeys.v17369, maskMove154), (EN.Certificate.SharedKeys.v20520,
       maskMove525)]⟩] (by checked_rfl)

end Representatives0864

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0896


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 74), mark15, mark74, template54, [
      (EN.Certificate.SharedKeys.v17376, maskMove154), (EN.Certificate.SharedKeys.v20522,
      maskMove525)]⟩,
     ⟨(blockIndex 15), (blockIndex 75), mark15, mark75, template54, [
       (EN.Certificate.SharedKeys.v17378, maskMove154), (EN.Certificate.SharedKeys.v20523,
       maskMove525)]⟩,
     ⟨(blockIndex 15), (blockIndex 77), mark15, mark77, template54, [
       (EN.Certificate.SharedKeys.v17377, maskMove154), (EN.Certificate.SharedKeys.v20521,
       maskMove525)]⟩,
     ⟨(blockIndex 15), (blockIndex 78), mark15, mark78, template54, [
       (EN.Certificate.SharedKeys.v17379, maskMove154), (EN.Certificate.SharedKeys.v20524,
       maskMove525)]⟩,
     ⟨(blockIndex 15), (blockIndex 79), mark15, mark79, template55, [
       (EN.Certificate.SharedKeys.v17421, maskMove155), (EN.Certificate.SharedKeys.v20601,
       maskMove526)]⟩,
     ⟨(blockIndex 15), (blockIndex 80), mark15, mark80, template55, [
       (EN.Certificate.SharedKeys.v17428, maskMove155), (EN.Certificate.SharedKeys.v20618,
       maskMove526)]⟩,
     ⟨(blockIndex 15), (blockIndex 81), mark15, mark81, template55, [
       (EN.Certificate.SharedKeys.v17435, maskMove155), (EN.Certificate.SharedKeys.v20626,
       maskMove526)]⟩,
     ⟨(blockIndex 15), (blockIndex 83), mark15, mark83, template55, [
       (EN.Certificate.SharedKeys.v17428, maskMove156), (EN.Certificate.SharedKeys.v20610,
       maskMove526)]⟩,
     ⟨(blockIndex 15), (blockIndex 84), mark15, mark84, template55, [
       (EN.Certificate.SharedKeys.v17441, maskMove155), (EN.Certificate.SharedKeys.v20628,
       maskMove526)]⟩,
     ⟨(blockIndex 15), (blockIndex 85), mark15, mark85, template55, [
       (EN.Certificate.SharedKeys.v17442, maskMove155), (EN.Certificate.SharedKeys.v20629,
       maskMove526)]⟩,
     ⟨(blockIndex 15), (blockIndex 87), mark15, mark87, template55, [
       (EN.Certificate.SharedKeys.v17441, maskMove156), (EN.Certificate.SharedKeys.v20627,
       maskMove526)]⟩,
     ⟨(blockIndex 15), (blockIndex 88), mark15, mark88, template55, [
       (EN.Certificate.SharedKeys.v17443, maskMove155), (EN.Certificate.SharedKeys.v20630,
       maskMove526)]⟩,
     ⟨(blockIndex 15), (blockIndex 132), mark15, mark132, template56, [
       (EN.Certificate.SharedKeys.v19228, maskMove225), (EN.Certificate.SharedKeys.v21189,
       maskMove586)]⟩,
     ⟨(blockIndex 15), (blockIndex 133), mark15, mark133, template56, [
       (EN.Certificate.SharedKeys.v19235, maskMove225), (EN.Certificate.SharedKeys.v21197,
       maskMove586)]⟩,
     ⟨(blockIndex 15), (blockIndex 135), mark15, mark135, template56, [
       (EN.Certificate.SharedKeys.v19242, maskMove225), (EN.Certificate.SharedKeys.v21206,
       maskMove586)]⟩,
     ⟨(blockIndex 15), (blockIndex 136), mark15, mark136, template56, [
       (EN.Certificate.SharedKeys.v19247, maskMove225), (EN.Certificate.SharedKeys.v21207,
       maskMove586)]⟩,
     ⟨(blockIndex 15), (blockIndex 138), mark15, mark138, template56, [
       (EN.Certificate.SharedKeys.v19248, maskMove225), (EN.Certificate.SharedKeys.v21208,
       maskMove586)]⟩,
     ⟨(blockIndex 15), (blockIndex 139), mark15, mark139, template56, [
       (EN.Certificate.SharedKeys.v19249, maskMove225), (EN.Certificate.SharedKeys.v21209,
       maskMove586)]⟩,
     ⟨(blockIndex 15), (blockIndex 141), mark15, mark141, template57, [
       (EN.Certificate.SharedKeys.v19297, maskMove227), (EN.Certificate.SharedKeys.v21232,
       maskMove588)]⟩,
     ⟨(blockIndex 15), (blockIndex 142), mark15, mark142, template57, [
       (EN.Certificate.SharedKeys.v19311, maskMove227), (EN.Certificate.SharedKeys.v21240,
       maskMove588)]⟩,
     ⟨(blockIndex 15), (blockIndex 144), mark15, mark144, template57, [
       (EN.Certificate.SharedKeys.v19318, maskMove227), (EN.Certificate.SharedKeys.v21245,
       maskMove588)]⟩,
     ⟨(blockIndex 15), (blockIndex 145), mark15, mark145, template57, [
       (EN.Certificate.SharedKeys.v19304, maskMove227), (EN.Certificate.SharedKeys.v21233,
       maskMove590)]⟩,
     ⟨(blockIndex 15), (blockIndex 146), mark15, mark146, template57, [
       (EN.Certificate.SharedKeys.v19323, maskMove227), (EN.Certificate.SharedKeys.v21246,
       maskMove588)]⟩,
     ⟨(blockIndex 15), (blockIndex 148), mark15, mark148, template57, [
       (EN.Certificate.SharedKeys.v19324, maskMove227), (EN.Certificate.SharedKeys.v21247,
       maskMove588)]⟩,
     ⟨(blockIndex 15), (blockIndex 149), mark15, mark149, template57, [
       (EN.Certificate.SharedKeys.v19325, maskMove227), (EN.Certificate.SharedKeys.v21248,
       maskMove588)]⟩,
     ⟨(blockIndex 15), (blockIndex 151), mark15, mark151, template58, [
       (EN.Certificate.SharedKeys.v19763, maskMove234), (EN.Certificate.SharedKeys.v21302,
       maskMove597)]⟩,
     ⟨(blockIndex 15), (blockIndex 152), mark15, mark152, template58, [
       (EN.Certificate.SharedKeys.v19771, maskMove234), (EN.Certificate.SharedKeys.v21311,
       maskMove597)]⟩,
     ⟨(blockIndex 15), (blockIndex 154), mark15, mark154, template58, [
       (EN.Certificate.SharedKeys.v19779, maskMove234), (EN.Certificate.SharedKeys.v21321,
       maskMove597)]⟩,
     ⟨(blockIndex 15), (blockIndex 155), mark15, mark155, template58, [
       (EN.Certificate.SharedKeys.v19786, maskMove234), (EN.Certificate.SharedKeys.v21323,
       maskMove597)]⟩,
     ⟨(blockIndex 15), (blockIndex 157), mark15, mark157, template58, [
       (EN.Certificate.SharedKeys.v19787, maskMove234), (EN.Certificate.SharedKeys.v21324,
       maskMove597)]⟩,
     ⟨(blockIndex 15), (blockIndex 158), mark15, mark158, template58, [
       (EN.Certificate.SharedKeys.v19785, maskMove234), (EN.Certificate.SharedKeys.v21322,
       maskMove597)]⟩,
     ⟨(blockIndex 15), (blockIndex 159), mark15, mark159, template58, [
       (EN.Certificate.SharedKeys.v19788, maskMove234), (EN.Certificate.SharedKeys.v21325,
       maskMove597)]⟩] (by checked_rfl)

end Representatives0896

namespace Representatives0928


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 161), mark15, mark161, template59, [
      (EN.Certificate.SharedKeys.v19848, maskMove236), (EN.Certificate.SharedKeys.v21354,
      maskMove599)]⟩,
     ⟨(blockIndex 15), (blockIndex 162), mark15, mark162, template59, [
       (EN.Certificate.SharedKeys.v19864, maskMove236), (EN.Certificate.SharedKeys.v21363,
       maskMove599)]⟩,
     ⟨(blockIndex 15), (blockIndex 164), mark15, mark164, template59, [
       (EN.Certificate.SharedKeys.v19872, maskMove236), (EN.Certificate.SharedKeys.v21369,
       maskMove599)]⟩,
     ⟨(blockIndex 15), (blockIndex 165), mark15, mark165, template59, [
       (EN.Certificate.SharedKeys.v19856, maskMove236), (EN.Certificate.SharedKeys.v21355,
       maskMove601)]⟩,
     ⟨(blockIndex 15), (blockIndex 166), mark15, mark166, template59, [
       (EN.Certificate.SharedKeys.v19879, maskMove236), (EN.Certificate.SharedKeys.v21371,
       maskMove599)]⟩,
     ⟨(blockIndex 15), (blockIndex 168), mark15, mark168, template59, [
       (EN.Certificate.SharedKeys.v19880, maskMove236), (EN.Certificate.SharedKeys.v21372,
       maskMove599)]⟩,
     ⟨(blockIndex 15), (blockIndex 169), mark15, mark169, template59, [
       (EN.Certificate.SharedKeys.v19878, maskMove236), (EN.Certificate.SharedKeys.v21370,
       maskMove599)]⟩,
     ⟨(blockIndex 15), (blockIndex 170), mark15, mark170, template59, [
       (EN.Certificate.SharedKeys.v19881, maskMove236), (EN.Certificate.SharedKeys.v21373,
       maskMove599)]⟩,
     ⟨(blockIndex 15), (blockIndex 295), mark15, mark295, template60, [
       (EN.Certificate.SharedKeys.v20895, maskMove375), (EN.Certificate.SharedKeys.v21418,
       maskMove734)]⟩,
     ⟨(blockIndex 15), (blockIndex 296), mark15, mark296, template60, [
       (EN.Certificate.SharedKeys.v20900, maskMove375), (EN.Certificate.SharedKeys.v21424,
       maskMove734)]⟩,
     ⟨(blockIndex 15), (blockIndex 299), mark15, mark299, template60, [
       (EN.Certificate.SharedKeys.v20906, maskMove375), (EN.Certificate.SharedKeys.v21433,
       maskMove734)]⟩,
     ⟨(blockIndex 15), (blockIndex 302), mark15, mark302, template60, [
       (EN.Certificate.SharedKeys.v20907, maskMove375), (EN.Certificate.SharedKeys.v21431,
       maskMove734)]⟩,
     ⟨(blockIndex 15), (blockIndex 305), mark15, mark305, template61, [
       (EN.Certificate.SharedKeys.v20917, maskMove377), (EN.Certificate.SharedKeys.v21452,
       maskMove736)]⟩,
     ⟨(blockIndex 15), (blockIndex 306), mark15, mark306, template61, [
       (EN.Certificate.SharedKeys.v20922, maskMove377), (EN.Certificate.SharedKeys.v21458,
       maskMove736)]⟩,
     ⟨(blockIndex 15), (blockIndex 309), mark15, mark309, template61, [
       (EN.Certificate.SharedKeys.v20917, maskMove379), (EN.Certificate.SharedKeys.v21446,
       maskMove736)]⟩,
     ⟨(blockIndex 15), (blockIndex 310), mark15, mark310, template61, [
       (EN.Certificate.SharedKeys.v20926, maskMove377), (EN.Certificate.SharedKeys.v21467,
       maskMove736)]⟩,
     ⟨(blockIndex 15), (blockIndex 313), mark15, mark313, template61, [
       (EN.Certificate.SharedKeys.v20926, maskMove379), (EN.Certificate.SharedKeys.v21465,
       maskMove736)]⟩,
     ⟨(blockIndex 15), (blockIndex 316), mark15, mark316, template62, [
       (EN.Certificate.SharedKeys.v21043, maskMove383), (EN.Certificate.SharedKeys.v21479,
       maskMove746)]⟩,
     ⟨(blockIndex 15), (blockIndex 317), mark15, mark317, template62, [
       (EN.Certificate.SharedKeys.v21049, maskMove383), (EN.Certificate.SharedKeys.v21486,
       maskMove746)]⟩,
     ⟨(blockIndex 15), (blockIndex 320), mark15, mark320, template62, [
       (EN.Certificate.SharedKeys.v21057, maskMove383), (EN.Certificate.SharedKeys.v21494,
       maskMove746)]⟩,
     ⟨(blockIndex 15), (blockIndex 323), mark15, mark323, template62, [
       (EN.Certificate.SharedKeys.v21056, maskMove383), (EN.Certificate.SharedKeys.v21482,
       maskMove748)]⟩,
     ⟨(blockIndex 15), (blockIndex 324), mark15, mark324, template62, [
       (EN.Certificate.SharedKeys.v21058, maskMove383), (EN.Certificate.SharedKeys.v21489,
       maskMove748)]⟩,
     ⟨(blockIndex 15), (blockIndex 327), mark15, mark327, template63, [
       (EN.Certificate.SharedKeys.v21071, maskMove385), (EN.Certificate.SharedKeys.v21504,
       maskMove750)]⟩,
     ⟨(blockIndex 15), (blockIndex 328), mark15, mark328, template63, [
       (EN.Certificate.SharedKeys.v21077, maskMove385), (EN.Certificate.SharedKeys.v21511,
       maskMove750)]⟩,
     ⟨(blockIndex 15), (blockIndex 331), mark15, mark331, template63, [
       (EN.Certificate.SharedKeys.v21071, maskMove387), (EN.Certificate.SharedKeys.v21500,
       maskMove750)]⟩,
     ⟨(blockIndex 15), (blockIndex 332), mark15, mark332, template63, [
       (EN.Certificate.SharedKeys.v21083, maskMove385), (EN.Certificate.SharedKeys.v21519,
       maskMove750)]⟩,
     ⟨(blockIndex 15), (blockIndex 335), mark15, mark335, template63, [
       (EN.Certificate.SharedKeys.v21082, maskMove385), (EN.Certificate.SharedKeys.v21507,
       maskMove752)]⟩,
     ⟨(blockIndex 15), (blockIndex 336), mark15, mark336, template63, [
       (EN.Certificate.SharedKeys.v21083, maskMove387), (EN.Certificate.SharedKeys.v21514,
       maskMove752)]⟩,
     ⟨(blockIndex 16), (blockIndex 16), mark16, mark16, template28, [
       (EN.Certificate.SharedKeys.v01785, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 17), mark16, mark17, template29, [
       (EN.Certificate.SharedKeys.v04441, maskMove12)]⟩,
     ⟨(blockIndex 16), (blockIndex 18), mark16, mark18, template28, [
       (EN.Certificate.SharedKeys.v01801, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 19), mark16, mark19, template29, [
       (EN.Certificate.SharedKeys.v04447, maskMove12)]⟩] (by checked_rfl)

end Representatives0928

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives0960


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 24), mark16, mark24, template30, [
      (EN.Certificate.SharedKeys.v01818, maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 25), mark16, mark25, template31, [
       (EN.Certificate.SharedKeys.v04416, maskMove18)]⟩,
     ⟨(blockIndex 16), (blockIndex 26), mark16, mark26, template30, [
       (EN.Certificate.SharedKeys.v01831, maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 27), mark16, mark27, template31, [
       (EN.Certificate.SharedKeys.v04423, maskMove18)]⟩,
     ⟨(blockIndex 16), (blockIndex 37), mark16, mark37, template32, [
       (EN.Certificate.SharedKeys.v04472, maskMove28)]⟩,
     ⟨(blockIndex 16), (blockIndex 38), mark16, mark38, template32, [
       (EN.Certificate.SharedKeys.v04487, maskMove28)]⟩,
     ⟨(blockIndex 16), (blockIndex 39), mark16, mark39, template32, [
       (EN.Certificate.SharedKeys.v04491, maskMove28)]⟩,
     ⟨(blockIndex 16), (blockIndex 41), mark16, mark41, template32, [
       (EN.Certificate.SharedKeys.v04491, maskMove29)]⟩,
     ⟨(blockIndex 16), (blockIndex 42), mark16, mark42, template32, [
       (EN.Certificate.SharedKeys.v04477, maskMove28)]⟩,
     ⟨(blockIndex 16), (blockIndex 43), mark16, mark43, template32, [
       (EN.Certificate.SharedKeys.v04482, maskMove28)]⟩,
     ⟨(blockIndex 16), (blockIndex 45), mark16, mark45, template32, [
       (EN.Certificate.SharedKeys.v04482, maskMove29)]⟩,
     ⟨(blockIndex 16), (blockIndex 46), mark16, mark46, template33, [
       (EN.Certificate.SharedKeys.v01768, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 47), mark16, mark47, template34, [
       (EN.Certificate.SharedKeys.v07483, maskMove34)]⟩,
     ⟨(blockIndex 16), (blockIndex 48), mark16, mark48, template33, [
       (EN.Certificate.SharedKeys.v01816, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 49), mark16, mark49, template34, [
       (EN.Certificate.SharedKeys.v07514, maskMove34)]⟩,
     ⟨(blockIndex 16), (blockIndex 50), mark16, mark50, template33, [
       (EN.Certificate.SharedKeys.v01829, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 51), mark16, mark51, template34, [
       (EN.Certificate.SharedKeys.v07520, maskMove34)]⟩,
     ⟨(blockIndex 16), (blockIndex 54), mark16, mark54, template33, [
       (EN.Certificate.SharedKeys.v01784, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 55), mark16, mark55, template34, [
       (EN.Certificate.SharedKeys.v07501, maskMove34)]⟩,
     ⟨(blockIndex 16), (blockIndex 56), mark16, mark56, template33, [
       (EN.Certificate.SharedKeys.v01800, maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 57), mark16, mark57, template34, [
       (EN.Certificate.SharedKeys.v07508, maskMove34)]⟩,
     ⟨(blockIndex 16), (blockIndex 60), mark16, mark60, template34, [
       (EN.Certificate.SharedKeys.v07526, maskMove34)]⟩,
     ⟨(blockIndex 16), (blockIndex 61), mark16, mark61, template35, [
       (EN.Certificate.SharedKeys.v07897, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 62), mark16, mark62, template35, [
       (EN.Certificate.SharedKeys.v07935, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 63), mark16, mark63, template35, [
       (EN.Certificate.SharedKeys.v08000, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 65), mark16, mark65, template35, [
       (EN.Certificate.SharedKeys.v07967, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 66), mark16, mark66, template35, [
       (EN.Certificate.SharedKeys.v08027, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 67), mark16, mark67, template35, [
       (EN.Certificate.SharedKeys.v08034, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 69), mark16, mark69, template35, [
       (EN.Certificate.SharedKeys.v08040, maskMove35)]⟩,
     ⟨(blockIndex 16), (blockIndex 70), mark16, mark70, template36, [
       (EN.Certificate.SharedKeys.v07877, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 71), mark16, mark71, template36, [
       (EN.Certificate.SharedKeys.v07934, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 72), mark16, mark72, template36, [
       (EN.Certificate.SharedKeys.v07941, maskMove36)]⟩] (by checked_rfl)

end Representatives0960

namespace Representatives0992


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 74), mark16, mark74, template36, [
      (EN.Certificate.SharedKeys.v07915, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 75), mark16, mark75, template36, [
       (EN.Certificate.SharedKeys.v07928, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 77), mark16, mark77, template36, [
       (EN.Certificate.SharedKeys.v07921, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 78), mark16, mark78, template36, [
       (EN.Certificate.SharedKeys.v07947, maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 79), mark16, mark79, template37, [
       (EN.Certificate.SharedKeys.v08145, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 80), mark16, mark80, template37, [
       (EN.Certificate.SharedKeys.v08179, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 81), mark16, mark81, template37, [
       (EN.Certificate.SharedKeys.v08189, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 83), mark16, mark83, template37, [
       (EN.Certificate.SharedKeys.v08183, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 84), mark16, mark84, template37, [
       (EN.Certificate.SharedKeys.v08161, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 85), mark16, mark85, template37, [
       (EN.Certificate.SharedKeys.v08173, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 87), mark16, mark87, template37, [
       (EN.Certificate.SharedKeys.v08166, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 88), mark16, mark88, template37, [
       (EN.Certificate.SharedKeys.v08195, maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 89), mark16, mark89, template64, [
       (EN.Certificate.SharedKeys.v01767, maskMove7)]⟩,
     ⟨(blockIndex 16), (blockIndex 90), mark16, mark90, template65, [
       (EN.Certificate.SharedKeys.v07490, maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 91), mark16, mark91, template64, [
       (EN.Certificate.SharedKeys.v01815, maskMove7)]⟩,
     ⟨(blockIndex 16), (blockIndex 92), mark16, mark92, template65, [
       (EN.Certificate.SharedKeys.v07546, maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 93), mark16, mark93, template64, [
       (EN.Certificate.SharedKeys.v01828, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 94), mark16, mark94, template65, [
       (EN.Certificate.SharedKeys.v07521, maskMove42)]⟩,
     ⟨(blockIndex 16), (blockIndex 95), mark16, mark95, template64, [
       (EN.Certificate.SharedKeys.v01827, maskMove7)]⟩,
     ⟨(blockIndex 16), (blockIndex 96), mark16, mark96, template65, [
       (EN.Certificate.SharedKeys.v07551, maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 97), mark16, mark97, template64, [
       (EN.Certificate.SharedKeys.v01783, maskMove7)]⟩,
     ⟨(blockIndex 16), (blockIndex 98), mark16, mark98, template65, [
       (EN.Certificate.SharedKeys.v07533, maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 99), mark16, mark99, template64, [
       (EN.Certificate.SharedKeys.v01800, maskMove6)]⟩,
     ⟨(blockIndex 16), (blockIndex 100), mark16, mark100, template65, [
       (EN.Certificate.SharedKeys.v07508, maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 101), mark16, mark101, template64, [
       (EN.Certificate.SharedKeys.v01799, maskMove7)]⟩,
     ⟨(blockIndex 16), (blockIndex 102), mark16, mark102, template65, [
       (EN.Certificate.SharedKeys.v07539, maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 103), mark16, mark103, template65, [
       (EN.Certificate.SharedKeys.v07557, maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 104), mark16, mark104, template66, [
       (EN.Certificate.SharedKeys.v07904, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 105), mark16, mark105, template66, [
       (EN.Certificate.SharedKeys.v08007, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 106), mark16, mark106, template66, [
       (EN.Certificate.SharedKeys.v07942, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 107), mark16, mark107, template66, [
       (EN.Certificate.SharedKeys.v08014, maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 108), mark16, mark108, template66, [
       (EN.Certificate.SharedKeys.v07974, maskMove46)]⟩] (by checked_rfl)

end Representatives0992

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1024


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 109), mark16, mark109, template66, [
      (EN.Certificate.SharedKeys.v08047, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 110), mark16, mark110, template66, [
       (EN.Certificate.SharedKeys.v08034, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 111), mark16, mark111, template66, [
       (EN.Certificate.SharedKeys.v08053, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 112), mark16, mark112, template66, [
       (EN.Certificate.SharedKeys.v08060, maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 113), mark16, mark113, template67, [
       (EN.Certificate.SharedKeys.v07890, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 114), mark16, mark114, template67, [
       (EN.Certificate.SharedKeys.v08006, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 115), mark16, mark115, template67, [
       (EN.Certificate.SharedKeys.v07999, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 116), mark16, mark116, template67, [
       (EN.Certificate.SharedKeys.v08013, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 117), mark16, mark117, template67, [
       (EN.Certificate.SharedKeys.v07986, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 118), mark16, mark118, template67, [
       (EN.Certificate.SharedKeys.v07928, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 119), mark16, mark119, template67, [
       (EN.Certificate.SharedKeys.v07992, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 120), mark16, mark120, template67, [
       (EN.Certificate.SharedKeys.v07960, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 121), mark16, mark121, template67, [
       (EN.Certificate.SharedKeys.v08020, maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 122), mark16, mark122, template68, [
       (EN.Certificate.SharedKeys.v08151, maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 123), mark16, mark123, template68, [
       (EN.Certificate.SharedKeys.v08212, maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 124), mark16, mark124, template68, [
       (EN.Certificate.SharedKeys.v08190, maskMove50)]⟩,
     ⟨(blockIndex 16), (blockIndex 125), mark16, mark125, template68, [
       (EN.Certificate.SharedKeys.v08216, maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 126), mark16, mark126, template68, [
       (EN.Certificate.SharedKeys.v08190, maskMove51)]⟩,
     ⟨(blockIndex 16), (blockIndex 127), mark16, mark127, template68, [
       (EN.Certificate.SharedKeys.v08201, maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 128), mark16, mark128, template68, [
       (EN.Certificate.SharedKeys.v08173, maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 129), mark16, mark129, template68, [
       (EN.Certificate.SharedKeys.v08206, maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 130), mark16, mark130, template68, [
       (EN.Certificate.SharedKeys.v08173, maskMove55)]⟩,
     ⟨(blockIndex 16), (blockIndex 131), mark16, mark131, template68, [
       (EN.Certificate.SharedKeys.v08221, maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 132), mark16, mark132, template38, [
       (EN.Certificate.SharedKeys.v10981, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 133), mark16, mark133, template38, [
       (EN.Certificate.SharedKeys.v11020, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 134), mark16, mark134, template38, [
       (EN.Certificate.SharedKeys.v11025, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 135), mark16, mark135, template38, [
       (EN.Certificate.SharedKeys.v11031, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 136), mark16, mark136, template38, [
       (EN.Certificate.SharedKeys.v11000, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 137), mark16, mark137, template38, [
       (EN.Certificate.SharedKeys.v11006, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 138), mark16, mark138, template38, [
       (EN.Certificate.SharedKeys.v11013, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 139), mark16, mark139, template38, [
       (EN.Certificate.SharedKeys.v11038, maskMove59)]⟩,
     ⟨(blockIndex 16), (blockIndex 140), mark16, mark140, template38, [
       (EN.Certificate.SharedKeys.v11045, maskMove59)]⟩] (by checked_rfl)

end Representatives1024

namespace Representatives1056


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 141), mark16, mark141, template39, [
      (EN.Certificate.SharedKeys.v11287, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 142), mark16, mark142, template39, [
       (EN.Certificate.SharedKeys.v11366, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 143), mark16, mark143, template39, [
       (EN.Certificate.SharedKeys.v11373, maskMove62)]⟩,
     ⟨(blockIndex 16), (blockIndex 144), mark16, mark144, template39, [
       (EN.Certificate.SharedKeys.v11407, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 145), mark16, mark145, template39, [
       (EN.Certificate.SharedKeys.v11326, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 146), mark16, mark146, template39, [
       (EN.Certificate.SharedKeys.v11427, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 147), mark16, mark147, template39, [
       (EN.Certificate.SharedKeys.v11433, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 148), mark16, mark148, template39, [
       (EN.Certificate.SharedKeys.v11440, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 149), mark16, mark149, template39, [
       (EN.Certificate.SharedKeys.v11447, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 150), mark16, mark150, template39, [
       (EN.Certificate.SharedKeys.v11454, maskMove61)]⟩,
     ⟨(blockIndex 16), (blockIndex 151), mark16, mark151, template40, [
       (EN.Certificate.SharedKeys.v11273, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 152), mark16, mark152, template40, [
       (EN.Certificate.SharedKeys.v11365, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 153), mark16, mark153, template40, [
       (EN.Certificate.SharedKeys.v11372, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 154), mark16, mark154, template40, [
       (EN.Certificate.SharedKeys.v11379, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 155), mark16, mark155, template40, [
       (EN.Certificate.SharedKeys.v11345, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 156), mark16, mark156, template40, [
       (EN.Certificate.SharedKeys.v11351, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 157), mark16, mark157, template40, [
       (EN.Certificate.SharedKeys.v11358, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 158), mark16, mark158, template40, [
       (EN.Certificate.SharedKeys.v11312, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 159), mark16, mark159, template40, [
       (EN.Certificate.SharedKeys.v11386, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 160), mark16, mark160, template40, [
       (EN.Certificate.SharedKeys.v11393, maskMove63)]⟩,
     ⟨(blockIndex 16), (blockIndex 161), mark16, mark161, template41, [
       (EN.Certificate.SharedKeys.v11622, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 162), mark16, mark162, template41, [
       (EN.Certificate.SharedKeys.v11705, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 163), mark16, mark163, template41, [
       (EN.Certificate.SharedKeys.v11710, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 164), mark16, mark164, template41, [
       (EN.Certificate.SharedKeys.v11716, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 165), mark16, mark165, template41, [
       (EN.Certificate.SharedKeys.v11666, maskMove65)]⟩,
     ⟨(blockIndex 16), (blockIndex 166), mark16, mark166, template41, [
       (EN.Certificate.SharedKeys.v11685, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 167), mark16, mark167, template41, [
       (EN.Certificate.SharedKeys.v11691, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 168), mark16, mark168, template41, [
       (EN.Certificate.SharedKeys.v11698, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 169), mark16, mark169, template41, [
       (EN.Certificate.SharedKeys.v11647, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 170), mark16, mark170, template41, [
       (EN.Certificate.SharedKeys.v11723, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 171), mark16, mark171, template41, [
       (EN.Certificate.SharedKeys.v11730, maskMove67)]⟩,
     ⟨(blockIndex 16), (blockIndex 255), mark16, mark255, template69, [
       (EN.Certificate.SharedKeys.v10987, maskMove90)]⟩] (by checked_rfl)

end Representatives1056

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1088


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 256), mark16, mark256, template69, [
      (EN.Certificate.SharedKeys.v11057, maskMove90)]⟩,
     ⟨(blockIndex 16), (blockIndex 257), mark16, mark257, template69, [
       (EN.Certificate.SharedKeys.v11032, maskMove89)]⟩,
     ⟨(blockIndex 16), (blockIndex 259), mark16, mark259, template69, [
       (EN.Certificate.SharedKeys.v11051, maskMove90)]⟩,
     ⟨(blockIndex 16), (blockIndex 260), mark16, mark260, template69, [
       (EN.Certificate.SharedKeys.v11013, maskMove90)]⟩,
     ⟨(blockIndex 16), (blockIndex 262), mark16, mark262, template69, [
       (EN.Certificate.SharedKeys.v11063, maskMove90)]⟩,
     ⟨(blockIndex 16), (blockIndex 264), mark16, mark264, template70, [
       (EN.Certificate.SharedKeys.v11293, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 265), mark16, mark265, template70, [
       (EN.Certificate.SharedKeys.v11413, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 266), mark16, mark266, template70, [
       (EN.Certificate.SharedKeys.v11380, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 268), mark16, mark268, template70, [
       (EN.Certificate.SharedKeys.v11332, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 269), mark16, mark269, template70, [
       (EN.Certificate.SharedKeys.v11460, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 270), mark16, mark270, template70, [
       (EN.Certificate.SharedKeys.v11440, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 272), mark16, mark272, template70, [
       (EN.Certificate.SharedKeys.v11467, maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 274), mark16, mark274, template71, [
       (EN.Certificate.SharedKeys.v11279, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 275), mark16, mark275, template71, [
       (EN.Certificate.SharedKeys.v11412, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 276), mark16, mark276, template71, [
       (EN.Certificate.SharedKeys.v11406, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 278), mark16, mark278, template71, [
       (EN.Certificate.SharedKeys.v11399, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 279), mark16, mark279, template71, [
       (EN.Certificate.SharedKeys.v11358, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 281), mark16, mark281, template71, [
       (EN.Certificate.SharedKeys.v11318, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 282), mark16, mark282, template71, [
       (EN.Certificate.SharedKeys.v11419, maskMove92)]⟩,
     ⟨(blockIndex 16), (blockIndex 284), mark16, mark284, template72, [
       (EN.Certificate.SharedKeys.v11628, maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 285), mark16, mark285, template72, [
       (EN.Certificate.SharedKeys.v11742, maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 286), mark16, mark286, template72, [
       (EN.Certificate.SharedKeys.v11717, maskMove94)]⟩,
     ⟨(blockIndex 16), (blockIndex 288), mark16, mark288, template72, [
       (EN.Certificate.SharedKeys.v11672, maskMove94)]⟩,
     ⟨(blockIndex 16), (blockIndex 289), mark16, mark289, template72, [
       (EN.Certificate.SharedKeys.v11736, maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 290), mark16, mark290, template72, [
       (EN.Certificate.SharedKeys.v11698, maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 292), mark16, mark292, template72, [
       (EN.Certificate.SharedKeys.v11653, maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 293), mark16, mark293, template72, [
       (EN.Certificate.SharedKeys.v11748, maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 295), mark16, mark295, template42, [
       (EN.Certificate.SharedKeys.v11780, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 296), mark16, mark296, template42, [
       (EN.Certificate.SharedKeys.v11803, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 297), mark16, mark297, template42, [
       (EN.Certificate.SharedKeys.v11808, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 299), mark16, mark299, template42, [
       (EN.Certificate.SharedKeys.v11791, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 300), mark16, mark300, template42, [
       (EN.Certificate.SharedKeys.v11797, maskMove100)]⟩] (by checked_rfl)

end Representatives1088

namespace Representatives1120


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 302), mark16, mark302, template42, [
      (EN.Certificate.SharedKeys.v11813, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 303), mark16, mark303, template42, [
       (EN.Certificate.SharedKeys.v11820, maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 305), mark16, mark305, template43, [
       (EN.Certificate.SharedKeys.v11852, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 306), mark16, mark306, template43, [
       (EN.Certificate.SharedKeys.v11874, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 307), mark16, mark307, template43, [
       (EN.Certificate.SharedKeys.v11881, maskMove103)]⟩,
     ⟨(blockIndex 16), (blockIndex 309), mark16, mark309, template43, [
       (EN.Certificate.SharedKeys.v11858, maskMove106)]⟩,
     ⟨(blockIndex 16), (blockIndex 310), mark16, mark310, template43, [
       (EN.Certificate.SharedKeys.v11887, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 311), mark16, mark311, template43, [
       (EN.Certificate.SharedKeys.v11893, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 313), mark16, mark313, template43, [
       (EN.Certificate.SharedKeys.v11898, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 314), mark16, mark314, template43, [
       (EN.Certificate.SharedKeys.v11903, maskMove102)]⟩,
     ⟨(blockIndex 16), (blockIndex 316), mark16, mark316, template44, [
       (EN.Certificate.SharedKeys.v11845, maskMove109)]⟩,
     ⟨(blockIndex 16), (blockIndex 317), mark16, mark317, template44, [
       (EN.Certificate.SharedKeys.v11873, maskMove109)]⟩,
     ⟨(blockIndex 16), (blockIndex 318), mark16, mark318, template44, [
       (EN.Certificate.SharedKeys.v11880, maskMove109)]⟩,
     ⟨(blockIndex 16), (blockIndex 320), mark16, mark320, template44, [
       (EN.Certificate.SharedKeys.v11862, maskMove113)]⟩,
     ⟨(blockIndex 16), (blockIndex 321), mark16, mark321, template44, [
       (EN.Certificate.SharedKeys.v11867, maskMove113)]⟩,
     ⟨(blockIndex 16), (blockIndex 323), mark16, mark323, template44, [
       (EN.Certificate.SharedKeys.v11844, maskMove113)]⟩,
     ⟨(blockIndex 16), (blockIndex 324), mark16, mark324, template44, [
       (EN.Certificate.SharedKeys.v11872, maskMove113)]⟩,
     ⟨(blockIndex 16), (blockIndex 325), mark16, mark325, template44, [
       (EN.Certificate.SharedKeys.v11879, maskMove113)]⟩,
     ⟨(blockIndex 16), (blockIndex 327), mark16, mark327, template45, [
       (EN.Certificate.SharedKeys.v11916, maskMove123)]⟩,
     ⟨(blockIndex 16), (blockIndex 328), mark16, mark328, template45, [
       (EN.Certificate.SharedKeys.v11937, maskMove123)]⟩,
     ⟨(blockIndex 16), (blockIndex 329), mark16, mark329, template45, [
       (EN.Certificate.SharedKeys.v11942, maskMove123)]⟩,
     ⟨(blockIndex 16), (blockIndex 331), mark16, mark331, template45, [
       (EN.Certificate.SharedKeys.v11922, maskMove125)]⟩,
     ⟨(blockIndex 16), (blockIndex 332), mark16, mark332, template45, [
       (EN.Certificate.SharedKeys.v11926, maskMove127)]⟩,
     ⟨(blockIndex 16), (blockIndex 333), mark16, mark333, template45, [
       (EN.Certificate.SharedKeys.v11931, maskMove127)]⟩,
     ⟨(blockIndex 16), (blockIndex 335), mark16, mark335, template45, [
       (EN.Certificate.SharedKeys.v11915, maskMove127)]⟩,
     ⟨(blockIndex 16), (blockIndex 336), mark16, mark336, template45, [
       (EN.Certificate.SharedKeys.v11936, maskMove128)]⟩,
     ⟨(blockIndex 16), (blockIndex 337), mark16, mark337, template45, [
       (EN.Certificate.SharedKeys.v11941, maskMove129)]⟩,
     ⟨(blockIndex 17), (blockIndex 17), mark17, mark17, template46, [
       (EN.Certificate.SharedKeys.v16087, maskMove131), (EN.Certificate.SharedKeys.v17512,
       maskMove509)]⟩,
     ⟨(blockIndex 17), (blockIndex 19), mark17, mark19, template46, [
       (EN.Certificate.SharedKeys.v16088, maskMove131), (EN.Certificate.SharedKeys.v17513,
       maskMove509)]⟩,
     ⟨(blockIndex 17), (blockIndex 25), mark17, mark25, template48, [
       (EN.Certificate.SharedKeys.v16103, maskMove133), (EN.Certificate.SharedKeys.v17564,
       maskMove511)]⟩,
     ⟨(blockIndex 17), (blockIndex 27), mark17, mark27, template48, [
       (EN.Certificate.SharedKeys.v16104, maskMove134), (EN.Certificate.SharedKeys.v17565,
       maskMove512)]⟩,
     ⟨(blockIndex 17), (blockIndex 37), mark17, mark37, template50, [
       (EN.Certificate.SharedKeys.v16120, maskMove136), (EN.Certificate.SharedKeys.v17597,
       maskMove514)]⟩] (by checked_rfl)

end Representatives1120

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1152


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 38), mark17, mark38, template50, [
      (EN.Certificate.SharedKeys.v16124, maskMove136), (EN.Certificate.SharedKeys.v17613,
      maskMove514)]⟩,
     ⟨(blockIndex 17), (blockIndex 39), mark17, mark39, template50, [
       (EN.Certificate.SharedKeys.v16125, maskMove138), (EN.Certificate.SharedKeys.v17614,
       maskMove515)]⟩,
     ⟨(blockIndex 17), (blockIndex 41), mark17, mark41, template50, [
       (EN.Certificate.SharedKeys.v16125, maskMove139), (EN.Certificate.SharedKeys.v17603,
       maskMove514)]⟩,
     ⟨(blockIndex 17), (blockIndex 42), mark17, mark42, template50, [
       (EN.Certificate.SharedKeys.v16128, maskMove136), (EN.Certificate.SharedKeys.v17619,
       maskMove514)]⟩,
     ⟨(blockIndex 17), (blockIndex 43), mark17, mark43, template50, [
       (EN.Certificate.SharedKeys.v16129, maskMove136), (EN.Certificate.SharedKeys.v17620,
       maskMove514)]⟩,
     ⟨(blockIndex 17), (blockIndex 45), mark17, mark45, template50, [
       (EN.Certificate.SharedKeys.v16129, maskMove137), (EN.Certificate.SharedKeys.v17617,
       maskMove514)]⟩,
     ⟨(blockIndex 17), (blockIndex 46), mark17, mark46, template51, [
       (EN.Certificate.SharedKeys.v04391, maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 47), mark17, mark47, template52, [
       (EN.Certificate.SharedKeys.v17084, maskMove145), (EN.Certificate.SharedKeys.v20240,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 48), mark17, mark48, template51, [
       (EN.Certificate.SharedKeys.v04415, maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 49), mark17, mark49, template52, [
       (EN.Certificate.SharedKeys.v17090, maskMove145), (EN.Certificate.SharedKeys.v20247,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 50), mark17, mark50, template51, [
       (EN.Certificate.SharedKeys.v04421, maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 51), mark17, mark51, template52, [
       (EN.Certificate.SharedKeys.v17096, maskMove145), (EN.Certificate.SharedKeys.v20259,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 54), mark17, mark54, template51, [
       (EN.Certificate.SharedKeys.v04439, maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 55), mark17, mark55, template52, [
       (EN.Certificate.SharedKeys.v17104, maskMove145), (EN.Certificate.SharedKeys.v20264,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 56), mark17, mark56, template51, [
       (EN.Certificate.SharedKeys.v04445, maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 57), mark17, mark57, template52, [
       (EN.Certificate.SharedKeys.v17105, maskMove145), (EN.Certificate.SharedKeys.v20265,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 60), mark17, mark60, template52, [
       (EN.Certificate.SharedKeys.v17106, maskMove145), (EN.Certificate.SharedKeys.v20266,
       maskMove519)]⟩,
     ⟨(blockIndex 17), (blockIndex 61), mark17, mark61, template53, [
       (EN.Certificate.SharedKeys.v17202, maskMove146), (EN.Certificate.SharedKeys.v20319,
       maskMove520)]⟩,
     ⟨(blockIndex 17), (blockIndex 62), mark17, mark62, template53, [
       (EN.Certificate.SharedKeys.v17209, maskMove146), (EN.Certificate.SharedKeys.v20334,
       maskMove520)]⟩,
     ⟨(blockIndex 17), (blockIndex 63), mark17, mark63, template53, [
       (EN.Certificate.SharedKeys.v17221, maskMove146), (EN.Certificate.SharedKeys.v20346,
       maskMove520)]⟩,
     ⟨(blockIndex 17), (blockIndex 65), mark17, mark65, template53, [
       (EN.Certificate.SharedKeys.v17215, maskMove146), (EN.Certificate.SharedKeys.v20327,
       maskMove520)]⟩,
     ⟨(blockIndex 17), (blockIndex 66), mark17, mark66, template53, [
       (EN.Certificate.SharedKeys.v17229, maskMove146), (EN.Certificate.SharedKeys.v20351,
       maskMove520)]⟩,
     ⟨(blockIndex 17), (blockIndex 67), mark17, mark67, template53, [
       (EN.Certificate.SharedKeys.v17230, maskMove146), (EN.Certificate.SharedKeys.v20352,
       maskMove520)]⟩,
     ⟨(blockIndex 17), (blockIndex 69), mark17, mark69, template53, [
       (EN.Certificate.SharedKeys.v17231, maskMove146), (EN.Certificate.SharedKeys.v20353,
       maskMove520)]⟩,
     ⟨(blockIndex 17), (blockIndex 70), mark17, mark70, template54, [
       (EN.Certificate.SharedKeys.v17356, maskMove154), (EN.Certificate.SharedKeys.v20507,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 71), mark17, mark71, template54, [
       (EN.Certificate.SharedKeys.v17363, maskMove154), (EN.Certificate.SharedKeys.v20515,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 72), mark17, mark72, template54, [
       (EN.Certificate.SharedKeys.v17370, maskMove154), (EN.Certificate.SharedKeys.v20529,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 74), mark17, mark74, template54, [
       (EN.Certificate.SharedKeys.v17380, maskMove154), (EN.Certificate.SharedKeys.v20539,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 75), mark17, mark75, template54, [
       (EN.Certificate.SharedKeys.v17382, maskMove154), (EN.Certificate.SharedKeys.v20540,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 77), mark17, mark77, template54, [
       (EN.Certificate.SharedKeys.v17381, maskMove154), (EN.Certificate.SharedKeys.v20535,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 78), mark17, mark78, template54, [
       (EN.Certificate.SharedKeys.v17383, maskMove154), (EN.Certificate.SharedKeys.v20541,
       maskMove525)]⟩,
     ⟨(blockIndex 17), (blockIndex 79), mark17, mark79, template55, [
       (EN.Certificate.SharedKeys.v17422, maskMove155), (EN.Certificate.SharedKeys.v20604,
       maskMove526)]⟩] (by checked_rfl)

end Representatives1152

namespace Representatives1184


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 80), mark17, mark80, template55, [
      (EN.Certificate.SharedKeys.v17429, maskMove155), (EN.Certificate.SharedKeys.v20621,
      maskMove526)]⟩,
     ⟨(blockIndex 17), (blockIndex 81), mark17, mark81, template55, [
       (EN.Certificate.SharedKeys.v17436, maskMove155), (EN.Certificate.SharedKeys.v20635,
       maskMove526)]⟩,
     ⟨(blockIndex 17), (blockIndex 83), mark17, mark83, template55, [
       (EN.Certificate.SharedKeys.v17430, maskMove156), (EN.Certificate.SharedKeys.v20613,
       maskMove526)]⟩,
     ⟨(blockIndex 17), (blockIndex 84), mark17, mark84, template55, [
       (EN.Certificate.SharedKeys.v17444, maskMove155), (EN.Certificate.SharedKeys.v20645,
       maskMove526)]⟩,
     ⟨(blockIndex 17), (blockIndex 85), mark17, mark85, template55, [
       (EN.Certificate.SharedKeys.v17446, maskMove155), (EN.Certificate.SharedKeys.v20646,
       maskMove526)]⟩,
     ⟨(blockIndex 17), (blockIndex 87), mark17, mark87, template55, [
       (EN.Certificate.SharedKeys.v17445, maskMove155), (EN.Certificate.SharedKeys.v20641,
       maskMove526)]⟩,
     ⟨(blockIndex 17), (blockIndex 88), mark17, mark88, template55, [
       (EN.Certificate.SharedKeys.v17447, maskMove155), (EN.Certificate.SharedKeys.v20647,
       maskMove526)]⟩,
     ⟨(blockIndex 17), (blockIndex 89), mark17, mark89, template73, [
       (EN.Certificate.SharedKeys.v04390, maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 90), mark17, mark90, template74, [
       (EN.Certificate.SharedKeys.v17085, maskMove187), (EN.Certificate.SharedKeys.v20241,
       maskMove557)]⟩,
     ⟨(blockIndex 17), (blockIndex 91), mark17, mark91, template73, [
       (EN.Certificate.SharedKeys.v04414, maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 92), mark17, mark92, template74, [
       (EN.Certificate.SharedKeys.v17097, maskMove187), (EN.Certificate.SharedKeys.v20260,
       maskMove557)]⟩,
     ⟨(blockIndex 17), (blockIndex 93), mark17, mark93, template73, [
       (EN.Certificate.SharedKeys.v04422, maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 94), mark17, mark94, template74, [
       (EN.Certificate.SharedKeys.v17091, maskMove187), (EN.Certificate.SharedKeys.v20248,
       maskMove557)]⟩,
     ⟨(blockIndex 17), (blockIndex 95), mark17, mark95, template73, [
       (EN.Certificate.SharedKeys.v04420, maskMove15)]⟩,
     ⟨(blockIndex 17), (blockIndex 96), mark17, mark96, template74, [
       (EN.Certificate.SharedKeys.v17098, maskMove188), (EN.Certificate.SharedKeys.v20261,
       maskMove558)]⟩,
     ⟨(blockIndex 17), (blockIndex 97), mark17, mark97, template73, [
       (EN.Certificate.SharedKeys.v04438, maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 98), mark17, mark98, template74, [
       (EN.Certificate.SharedKeys.v17107, maskMove187), (EN.Certificate.SharedKeys.v20268,
       maskMove557)]⟩,
     ⟨(blockIndex 17), (blockIndex 99), mark17, mark99, template73, [
       (EN.Certificate.SharedKeys.v04445, maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 100), mark17, mark100, template74, [
       (EN.Certificate.SharedKeys.v17105, maskMove187), (EN.Certificate.SharedKeys.v20265,
       maskMove557)]⟩,
     ⟨(blockIndex 17), (blockIndex 101), mark17, mark101, template73, [
       (EN.Certificate.SharedKeys.v04444, maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 102), mark17, mark102, template74, [
       (EN.Certificate.SharedKeys.v17108, maskMove187), (EN.Certificate.SharedKeys.v20269,
       maskMove557)]⟩,
     ⟨(blockIndex 17), (blockIndex 103), mark17, mark103, template74, [
       (EN.Certificate.SharedKeys.v17109, maskMove187), (EN.Certificate.SharedKeys.v20270,
       maskMove557)]⟩,
     ⟨(blockIndex 17), (blockIndex 104), mark17, mark104, template75, [
       (EN.Certificate.SharedKeys.v17203, maskMove189), (EN.Certificate.SharedKeys.v20320,
       maskMove559)]⟩,
     ⟨(blockIndex 17), (blockIndex 105), mark17, mark105, template75, [
       (EN.Certificate.SharedKeys.v17222, maskMove189), (EN.Certificate.SharedKeys.v20347,
       maskMove559)]⟩,
     ⟨(blockIndex 17), (blockIndex 106), mark17, mark106, template75, [
       (EN.Certificate.SharedKeys.v17210, maskMove189), (EN.Certificate.SharedKeys.v20335,
       maskMove559)]⟩,
     ⟨(blockIndex 17), (blockIndex 107), mark17, mark107, template75, [
       (EN.Certificate.SharedKeys.v17223, maskMove190), (EN.Certificate.SharedKeys.v20348,
       maskMove560)]⟩,
     ⟨(blockIndex 17), (blockIndex 108), mark17, mark108, template75, [
       (EN.Certificate.SharedKeys.v17216, maskMove189), (EN.Certificate.SharedKeys.v20328,
       maskMove559)]⟩,
     ⟨(blockIndex 17), (blockIndex 109), mark17, mark109, template75, [
       (EN.Certificate.SharedKeys.v17232, maskMove189), (EN.Certificate.SharedKeys.v20355,
       maskMove559)]⟩,
     ⟨(blockIndex 17), (blockIndex 110), mark17, mark110, template75, [
       (EN.Certificate.SharedKeys.v17230, maskMove189), (EN.Certificate.SharedKeys.v20352,
       maskMove559)]⟩,
     ⟨(blockIndex 17), (blockIndex 111), mark17, mark111, template75, [
       (EN.Certificate.SharedKeys.v17233, maskMove189), (EN.Certificate.SharedKeys.v20356,
       maskMove559)]⟩,
     ⟨(blockIndex 17), (blockIndex 112), mark17, mark112, template75, [
       (EN.Certificate.SharedKeys.v17234, maskMove189), (EN.Certificate.SharedKeys.v20357,
       maskMove559)]⟩,
     ⟨(blockIndex 17), (blockIndex 113), mark17, mark113, template76, [
       (EN.Certificate.SharedKeys.v17358, maskMove194), (EN.Certificate.SharedKeys.v20508,
       maskMove564)]⟩] (by checked_rfl)

end Representatives1184

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1216


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 114), mark17, mark114, template76, [
      (EN.Certificate.SharedKeys.v17372, maskMove194), (EN.Certificate.SharedKeys.v20530,
      maskMove564)]⟩,
     ⟨(blockIndex 17), (blockIndex 115), mark17, mark115, template76, [
       (EN.Certificate.SharedKeys.v17365, maskMove194), (EN.Certificate.SharedKeys.v20516,
       maskMove564)]⟩,
     ⟨(blockIndex 17), (blockIndex 116), mark17, mark116, template76, [
       (EN.Certificate.SharedKeys.v17373, maskMove195), (EN.Certificate.SharedKeys.v20531,
       maskMove565)]⟩,
     ⟨(blockIndex 17), (blockIndex 117), mark17, mark117, template76, [
       (EN.Certificate.SharedKeys.v17387, maskMove194), (EN.Certificate.SharedKeys.v20543,
       maskMove564)]⟩,
     ⟨(blockIndex 17), (blockIndex 118), mark17, mark118, template76, [
       (EN.Certificate.SharedKeys.v17382, maskMove194), (EN.Certificate.SharedKeys.v20540,
       maskMove564)]⟩,
     ⟨(blockIndex 17), (blockIndex 119), mark17, mark119, template76, [
       (EN.Certificate.SharedKeys.v17388, maskMove194), (EN.Certificate.SharedKeys.v20544,
       maskMove564)]⟩,
     ⟨(blockIndex 17), (blockIndex 120), mark17, mark120, template76, [
       (EN.Certificate.SharedKeys.v17385, maskMove194), (EN.Certificate.SharedKeys.v20536,
       maskMove564)]⟩,
     ⟨(blockIndex 17), (blockIndex 121), mark17, mark121, template76, [
       (EN.Certificate.SharedKeys.v17389, maskMove194), (EN.Certificate.SharedKeys.v20545,
       maskMove564)]⟩,
     ⟨(blockIndex 17), (blockIndex 122), mark17, mark122, template77, [
       (EN.Certificate.SharedKeys.v17423, maskMove196), (EN.Certificate.SharedKeys.v20605,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 123), mark17, mark123, template77, [
       (EN.Certificate.SharedKeys.v17437, maskMove196), (EN.Certificate.SharedKeys.v20636,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 124), mark17, mark124, template77, [
       (EN.Certificate.SharedKeys.v17431, maskMove196), (EN.Certificate.SharedKeys.v20622,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 125), mark17, mark125, template77, [
       (EN.Certificate.SharedKeys.v17438, maskMove198), (EN.Certificate.SharedKeys.v20637,
       maskMove567)]⟩,
     ⟨(blockIndex 17), (blockIndex 126), mark17, mark126, template77, [
       (EN.Certificate.SharedKeys.v17431, maskMove197), (EN.Certificate.SharedKeys.v20614,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 127), mark17, mark127, template77, [
       (EN.Certificate.SharedKeys.v17448, maskMove196), (EN.Certificate.SharedKeys.v20649,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 128), mark17, mark128, template77, [
       (EN.Certificate.SharedKeys.v17446, maskMove196), (EN.Certificate.SharedKeys.v20646,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 129), mark17, mark129, template77, [
       (EN.Certificate.SharedKeys.v17449, maskMove196), (EN.Certificate.SharedKeys.v20650,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 130), mark17, mark130, template77, [
       (EN.Certificate.SharedKeys.v17446, maskMove197), (EN.Certificate.SharedKeys.v20642,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 131), mark17, mark131, template77, [
       (EN.Certificate.SharedKeys.v17450, maskMove196), (EN.Certificate.SharedKeys.v20651,
       maskMove566)]⟩,
     ⟨(blockIndex 17), (blockIndex 132), mark17, mark132, template56, [
       (EN.Certificate.SharedKeys.v19229, maskMove225), (EN.Certificate.SharedKeys.v21191,
       maskMove586)]⟩,
     ⟨(blockIndex 17), (blockIndex 133), mark17, mark133, template56, [
       (EN.Certificate.SharedKeys.v19236, maskMove225), (EN.Certificate.SharedKeys.v21199,
       maskMove586)]⟩,
     ⟨(blockIndex 17), (blockIndex 134), mark17, mark134, template56, [
       (EN.Certificate.SharedKeys.v19237, maskMove226), (EN.Certificate.SharedKeys.v21200,
       maskMove587)]⟩,
     ⟨(blockIndex 17), (blockIndex 135), mark17, mark135, template56, [
       (EN.Certificate.SharedKeys.v19243, maskMove225), (EN.Certificate.SharedKeys.v21212,
       maskMove586)]⟩,
     ⟨(blockIndex 17), (blockIndex 136), mark17, mark136, template56, [
       (EN.Certificate.SharedKeys.v19250, maskMove225), (EN.Certificate.SharedKeys.v21216,
       maskMove586)]⟩,
     ⟨(blockIndex 17), (blockIndex 137), mark17, mark137, template56, [
       (EN.Certificate.SharedKeys.v19251, maskMove225), (EN.Certificate.SharedKeys.v21217,
       maskMove586)]⟩,
     ⟨(blockIndex 17), (blockIndex 138), mark17, mark138, template56, [
       (EN.Certificate.SharedKeys.v19252, maskMove225), (EN.Certificate.SharedKeys.v21218,
       maskMove586)]⟩,
     ⟨(blockIndex 17), (blockIndex 139), mark17, mark139, template56, [
       (EN.Certificate.SharedKeys.v19253, maskMove225), (EN.Certificate.SharedKeys.v21219,
       maskMove586)]⟩,
     ⟨(blockIndex 17), (blockIndex 140), mark17, mark140, template56, [
       (EN.Certificate.SharedKeys.v19254, maskMove225), (EN.Certificate.SharedKeys.v21220,
       maskMove586)]⟩,
     ⟨(blockIndex 17), (blockIndex 141), mark17, mark141, template57, [
       (EN.Certificate.SharedKeys.v19298, maskMove227), (EN.Certificate.SharedKeys.v21234,
       maskMove588)]⟩,
     ⟨(blockIndex 17), (blockIndex 142), mark17, mark142, template57, [
       (EN.Certificate.SharedKeys.v19312, maskMove227), (EN.Certificate.SharedKeys.v21241,
       maskMove588)]⟩,
     ⟨(blockIndex 17), (blockIndex 143), mark17, mark143, template57, [
       (EN.Certificate.SharedKeys.v19313, maskMove228), (EN.Certificate.SharedKeys.v21242,
       maskMove589)]⟩,
     ⟨(blockIndex 17), (blockIndex 144), mark17, mark144, template57, [
       (EN.Certificate.SharedKeys.v19319, maskMove227), (EN.Certificate.SharedKeys.v21248,
       maskMove590)]⟩,
     ⟨(blockIndex 17), (blockIndex 145), mark17, mark145, template57, [
       (EN.Certificate.SharedKeys.v19305, maskMove227), (EN.Certificate.SharedKeys.v21236,
       maskMove590)]⟩] (by checked_rfl)

end Representatives1216

namespace Representatives1248


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 146), mark17, mark146, template57, [
      (EN.Certificate.SharedKeys.v19326, maskMove227), (EN.Certificate.SharedKeys.v21250,
      maskMove588)]⟩,
     ⟨(blockIndex 17), (blockIndex 147), mark17, mark147, template57, [
       (EN.Certificate.SharedKeys.v19327, maskMove227), (EN.Certificate.SharedKeys.v21251,
       maskMove588)]⟩,
     ⟨(blockIndex 17), (blockIndex 148), mark17, mark148, template57, [
       (EN.Certificate.SharedKeys.v19328, maskMove227), (EN.Certificate.SharedKeys.v21252,
       maskMove588)]⟩,
     ⟨(blockIndex 17), (blockIndex 149), mark17, mark149, template57, [
       (EN.Certificate.SharedKeys.v19329, maskMove227), (EN.Certificate.SharedKeys.v21253,
       maskMove588)]⟩,
     ⟨(blockIndex 17), (blockIndex 150), mark17, mark150, template57, [
       (EN.Certificate.SharedKeys.v19330, maskMove227), (EN.Certificate.SharedKeys.v21254,
       maskMove588)]⟩,
     ⟨(blockIndex 17), (blockIndex 151), mark17, mark151, template58, [
       (EN.Certificate.SharedKeys.v19765, maskMove234), (EN.Certificate.SharedKeys.v21305,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 152), mark17, mark152, template58, [
       (EN.Certificate.SharedKeys.v19773, maskMove234), (EN.Certificate.SharedKeys.v21314,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 153), mark17, mark153, template58, [
       (EN.Certificate.SharedKeys.v19774, maskMove235), (EN.Certificate.SharedKeys.v21315,
       maskMove598)]⟩,
     ⟨(blockIndex 17), (blockIndex 154), mark17, mark154, template58, [
       (EN.Certificate.SharedKeys.v19781, maskMove234), (EN.Certificate.SharedKeys.v21329,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 155), mark17, mark155, template58, [
       (EN.Certificate.SharedKeys.v19793, maskMove234), (EN.Certificate.SharedKeys.v21338,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 156), mark17, mark156, template58, [
       (EN.Certificate.SharedKeys.v19794, maskMove234), (EN.Certificate.SharedKeys.v21339,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 157), mark17, mark157, template58, [
       (EN.Certificate.SharedKeys.v19795, maskMove234), (EN.Certificate.SharedKeys.v21340,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 158), mark17, mark158, template58, [
       (EN.Certificate.SharedKeys.v19790, maskMove234), (EN.Certificate.SharedKeys.v21334,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 159), mark17, mark159, template58, [
       (EN.Certificate.SharedKeys.v19796, maskMove234), (EN.Certificate.SharedKeys.v21341,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 160), mark17, mark160, template58, [
       (EN.Certificate.SharedKeys.v19797, maskMove234), (EN.Certificate.SharedKeys.v21342,
       maskMove597)]⟩,
     ⟨(blockIndex 17), (blockIndex 161), mark17, mark161, template59, [
       (EN.Certificate.SharedKeys.v19850, maskMove236), (EN.Certificate.SharedKeys.v21357,
       maskMove599)]⟩,
     ⟨(blockIndex 17), (blockIndex 162), mark17, mark162, template59, [
       (EN.Certificate.SharedKeys.v19866, maskMove236), (EN.Certificate.SharedKeys.v21365,
       maskMove599)]⟩,
     ⟨(blockIndex 17), (blockIndex 163), mark17, mark163, template59, [
       (EN.Certificate.SharedKeys.v19867, maskMove237), (EN.Certificate.SharedKeys.v21366,
       maskMove600)]⟩,
     ⟨(blockIndex 17), (blockIndex 164), mark17, mark164, template59, [
       (EN.Certificate.SharedKeys.v19874, maskMove236), (EN.Certificate.SharedKeys.v21373,
       maskMove601)]⟩,
     ⟨(blockIndex 17), (blockIndex 165), mark17, mark165, template59, [
       (EN.Certificate.SharedKeys.v19858, maskMove236), (EN.Certificate.SharedKeys.v21359,
       maskMove601)]⟩,
     ⟨(blockIndex 17), (blockIndex 166), mark17, mark166, template59, [
       (EN.Certificate.SharedKeys.v19886, maskMove236), (EN.Certificate.SharedKeys.v21378,
       maskMove599)]⟩,
     ⟨(blockIndex 17), (blockIndex 167), mark17, mark167, template59, [
       (EN.Certificate.SharedKeys.v19887, maskMove236), (EN.Certificate.SharedKeys.v21379,
       maskMove599)]⟩,
     ⟨(blockIndex 17), (blockIndex 168), mark17, mark168, template59, [
       (EN.Certificate.SharedKeys.v19888, maskMove236), (EN.Certificate.SharedKeys.v21380,
       maskMove599)]⟩,
     ⟨(blockIndex 17), (blockIndex 169), mark17, mark169, template59, [
       (EN.Certificate.SharedKeys.v19883, maskMove236), (EN.Certificate.SharedKeys.v21376,
       maskMove599)]⟩,
     ⟨(blockIndex 17), (blockIndex 170), mark17, mark170, template59, [
       (EN.Certificate.SharedKeys.v19889, maskMove236), (EN.Certificate.SharedKeys.v21381,
       maskMove599)]⟩,
     ⟨(blockIndex 17), (blockIndex 171), mark17, mark171, template59, [
       (EN.Certificate.SharedKeys.v19890, maskMove236), (EN.Certificate.SharedKeys.v21382,
       maskMove599)]⟩,
     ⟨(blockIndex 17), (blockIndex 255), mark17, mark255, template78, [
       (EN.Certificate.SharedKeys.v19230, maskMove338), (EN.Certificate.SharedKeys.v21192,
       maskMove695)]⟩,
     ⟨(blockIndex 17), (blockIndex 256), mark17, mark256, template78, [
       (EN.Certificate.SharedKeys.v19244, maskMove338), (EN.Certificate.SharedKeys.v21213,
       maskMove695)]⟩,
     ⟨(blockIndex 17), (blockIndex 257), mark17, mark257, template78, [
       (EN.Certificate.SharedKeys.v19238, maskMove338), (EN.Certificate.SharedKeys.v21201,
       maskMove695)]⟩,
     ⟨(blockIndex 17), (blockIndex 259), mark17, mark259, template78, [
       (EN.Certificate.SharedKeys.v19255, maskMove338), (EN.Certificate.SharedKeys.v21222,
       maskMove695)]⟩,
     ⟨(blockIndex 17), (blockIndex 260), mark17, mark260, template78, [
       (EN.Certificate.SharedKeys.v19252, maskMove338), (EN.Certificate.SharedKeys.v21218,
       maskMove695)]⟩,
     ⟨(blockIndex 17), (blockIndex 262), mark17, mark262, template78, [
       (EN.Certificate.SharedKeys.v19256, maskMove338), (EN.Certificate.SharedKeys.v21223,
       maskMove695)]⟩] (by checked_rfl)

end Representatives1248

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1280


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 264), mark17, mark264, template79, [
      (EN.Certificate.SharedKeys.v19299, maskMove339), (EN.Certificate.SharedKeys.v21235,
      maskMove696)]⟩,
     ⟨(blockIndex 17), (blockIndex 265), mark17, mark265, template79, [
       (EN.Certificate.SharedKeys.v19320, maskMove339), (EN.Certificate.SharedKeys.v21249,
       maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 266), mark17, mark266, template79, [
       (EN.Certificate.SharedKeys.v19314, maskMove339), (EN.Certificate.SharedKeys.v21243,
       maskMove696)]⟩,
     ⟨(blockIndex 17), (blockIndex 268), mark17, mark268, template79, [
       (EN.Certificate.SharedKeys.v19306, maskMove339), (EN.Certificate.SharedKeys.v21237,
       maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 269), mark17, mark269, template79, [
       (EN.Certificate.SharedKeys.v19331, maskMove339), (EN.Certificate.SharedKeys.v21256,
       maskMove696)]⟩,
     ⟨(blockIndex 17), (blockIndex 270), mark17, mark270, template79, [
       (EN.Certificate.SharedKeys.v19328, maskMove339), (EN.Certificate.SharedKeys.v21252,
       maskMove696)]⟩,
     ⟨(blockIndex 17), (blockIndex 272), mark17, mark272, template79, [
       (EN.Certificate.SharedKeys.v19332, maskMove339), (EN.Certificate.SharedKeys.v21255,
       maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 274), mark17, mark274, template80, [
       (EN.Certificate.SharedKeys.v19766, maskMove343), (EN.Certificate.SharedKeys.v21306,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 275), mark17, mark275, template80, [
       (EN.Certificate.SharedKeys.v19782, maskMove343), (EN.Certificate.SharedKeys.v21330,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 276), mark17, mark276, template80, [
       (EN.Certificate.SharedKeys.v19775, maskMove343), (EN.Certificate.SharedKeys.v21316,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 278), mark17, mark278, template80, [
       (EN.Certificate.SharedKeys.v19798, maskMove343), (EN.Certificate.SharedKeys.v21344,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 279), mark17, mark279, template80, [
       (EN.Certificate.SharedKeys.v19795, maskMove343), (EN.Certificate.SharedKeys.v21340,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 281), mark17, mark281, template80, [
       (EN.Certificate.SharedKeys.v19791, maskMove343), (EN.Certificate.SharedKeys.v21335,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 282), mark17, mark282, template80, [
       (EN.Certificate.SharedKeys.v19799, maskMove343), (EN.Certificate.SharedKeys.v21345,
       maskMove701)]⟩,
     ⟨(blockIndex 17), (blockIndex 284), mark17, mark284, template81, [
       (EN.Certificate.SharedKeys.v19851, maskMove344), (EN.Certificate.SharedKeys.v21358,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 285), mark17, mark285, template81, [
       (EN.Certificate.SharedKeys.v19875, maskMove344), (EN.Certificate.SharedKeys.v21374,
       maskMove703)]⟩,
     ⟨(blockIndex 17), (blockIndex 286), mark17, mark286, template81, [
       (EN.Certificate.SharedKeys.v19868, maskMove344), (EN.Certificate.SharedKeys.v21367,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 288), mark17, mark288, template81, [
       (EN.Certificate.SharedKeys.v19859, maskMove344), (EN.Certificate.SharedKeys.v21360,
       maskMove703)]⟩,
     ⟨(blockIndex 17), (blockIndex 289), mark17, mark289, template81, [
       (EN.Certificate.SharedKeys.v19891, maskMove344), (EN.Certificate.SharedKeys.v21384,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 290), mark17, mark290, template81, [
       (EN.Certificate.SharedKeys.v19888, maskMove344), (EN.Certificate.SharedKeys.v21380,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 292), mark17, mark292, template81, [
       (EN.Certificate.SharedKeys.v19884, maskMove344), (EN.Certificate.SharedKeys.v21377,
       maskMove702)]⟩,
     ⟨(blockIndex 17), (blockIndex 293), mark17, mark293, template81, [
       (EN.Certificate.SharedKeys.v19892, maskMove344), (EN.Certificate.SharedKeys.v21383,
       maskMove703)]⟩,
     ⟨(blockIndex 17), (blockIndex 295), mark17, mark295, template60, [
       (EN.Certificate.SharedKeys.v20896, maskMove375), (EN.Certificate.SharedKeys.v21421,
       maskMove734)]⟩,
     ⟨(blockIndex 17), (blockIndex 296), mark17, mark296, template60, [
       (EN.Certificate.SharedKeys.v20901, maskMove375), (EN.Certificate.SharedKeys.v21428,
       maskMove734)]⟩,
     ⟨(blockIndex 17), (blockIndex 297), mark17, mark297, template60, [
       (EN.Certificate.SharedKeys.v20902, maskMove376), (EN.Certificate.SharedKeys.v21429,
       maskMove735)]⟩,
     ⟨(blockIndex 17), (blockIndex 299), mark17, mark299, template60, [
       (EN.Certificate.SharedKeys.v20908, maskMove375), (EN.Certificate.SharedKeys.v21441,
       maskMove734)]⟩,
     ⟨(blockIndex 17), (blockIndex 300), mark17, mark300, template60, [
       (EN.Certificate.SharedKeys.v20909, maskMove375), (EN.Certificate.SharedKeys.v21442,
       maskMove734)]⟩,
     ⟨(blockIndex 17), (blockIndex 302), mark17, mark302, template60, [
       (EN.Certificate.SharedKeys.v20910, maskMove375), (EN.Certificate.SharedKeys.v21437,
       maskMove734)]⟩,
     ⟨(blockIndex 17), (blockIndex 303), mark17, mark303, template60, [
       (EN.Certificate.SharedKeys.v20911, maskMove375), (EN.Certificate.SharedKeys.v21438,
       maskMove735)]⟩,
     ⟨(blockIndex 17), (blockIndex 305), mark17, mark305, template61, [
       (EN.Certificate.SharedKeys.v20918, maskMove377), (EN.Certificate.SharedKeys.v21455,
       maskMove736)]⟩,
     ⟨(blockIndex 17), (blockIndex 306), mark17, mark306, template61, [
       (EN.Certificate.SharedKeys.v20923, maskMove377), (EN.Certificate.SharedKeys.v21462,
       maskMove736)]⟩,
     ⟨(blockIndex 17), (blockIndex 307), mark17, mark307, template61, [
       (EN.Certificate.SharedKeys.v20924, maskMove378), (EN.Certificate.SharedKeys.v21463,
       maskMove737)]⟩] (by checked_rfl)

end Representatives1280

namespace Representatives1312


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 309), mark17, mark309, template61, [
      (EN.Certificate.SharedKeys.v20919, maskMove379), (EN.Certificate.SharedKeys.v21449,
      maskMove736)]⟩,
     ⟨(blockIndex 17), (blockIndex 310), mark17, mark310, template61, [
       (EN.Certificate.SharedKeys.v20927, maskMove377), (EN.Certificate.SharedKeys.v21475,
       maskMove736)]⟩,
     ⟨(blockIndex 17), (blockIndex 311), mark17, mark311, template61, [
       (EN.Certificate.SharedKeys.v20928, maskMove377), (EN.Certificate.SharedKeys.v21476,
       maskMove736)]⟩,
     ⟨(blockIndex 17), (blockIndex 313), mark17, mark313, template61, [
       (EN.Certificate.SharedKeys.v20929, maskMove377), (EN.Certificate.SharedKeys.v21471,
       maskMove736)]⟩,
     ⟨(blockIndex 17), (blockIndex 314), mark17, mark314, template61, [
       (EN.Certificate.SharedKeys.v20930, maskMove377), (EN.Certificate.SharedKeys.v21472,
       maskMove737)]⟩,
     ⟨(blockIndex 17), (blockIndex 316), mark17, mark316, template62, [
       (EN.Certificate.SharedKeys.v21045, maskMove383), (EN.Certificate.SharedKeys.v21483,
       maskMove746)]⟩,
     ⟨(blockIndex 17), (blockIndex 317), mark17, mark317, template62, [
       (EN.Certificate.SharedKeys.v21051, maskMove383), (EN.Certificate.SharedKeys.v21490,
       maskMove746)]⟩,
     ⟨(blockIndex 17), (blockIndex 318), mark17, mark318, template62, [
       (EN.Certificate.SharedKeys.v21052, maskMove384), (EN.Certificate.SharedKeys.v21491,
       maskMove747)]⟩,
     ⟨(blockIndex 17), (blockIndex 320), mark17, mark320, template62, [
       (EN.Certificate.SharedKeys.v21062, maskMove383), (EN.Certificate.SharedKeys.v21495,
       maskMove746)]⟩,
     ⟨(blockIndex 17), (blockIndex 321), mark17, mark321, template62, [
       (EN.Certificate.SharedKeys.v21063, maskMove383), (EN.Certificate.SharedKeys.v21496,
       maskMove746)]⟩,
     ⟨(blockIndex 17), (blockIndex 323), mark17, mark323, template62, [
       (EN.Certificate.SharedKeys.v21060, maskMove383), (EN.Certificate.SharedKeys.v21483,
       maskMove748)]⟩,
     ⟨(blockIndex 17), (blockIndex 324), mark17, mark324, template62, [
       (EN.Certificate.SharedKeys.v21064, maskMove383), (EN.Certificate.SharedKeys.v21490,
       maskMove748)]⟩,
     ⟨(blockIndex 17), (blockIndex 325), mark17, mark325, template62, [
       (EN.Certificate.SharedKeys.v21065, maskMove383), (EN.Certificate.SharedKeys.v21491,
       maskMove749)]⟩,
     ⟨(blockIndex 17), (blockIndex 327), mark17, mark327, template63, [
       (EN.Certificate.SharedKeys.v21073, maskMove385), (EN.Certificate.SharedKeys.v21508,
       maskMove750)]⟩,
     ⟨(blockIndex 17), (blockIndex 328), mark17, mark328, template63, [
       (EN.Certificate.SharedKeys.v21079, maskMove385), (EN.Certificate.SharedKeys.v21515,
       maskMove750)]⟩,
     ⟨(blockIndex 17), (blockIndex 329), mark17, mark329, template63, [
       (EN.Certificate.SharedKeys.v21080, maskMove386), (EN.Certificate.SharedKeys.v21516,
       maskMove751)]⟩,
     ⟨(blockIndex 17), (blockIndex 331), mark17, mark331, template63, [
       (EN.Certificate.SharedKeys.v21074, maskMove387), (EN.Certificate.SharedKeys.v21501,
       maskMove750)]⟩,
     ⟨(blockIndex 17), (blockIndex 332), mark17, mark332, template63, [
       (EN.Certificate.SharedKeys.v21086, maskMove385), (EN.Certificate.SharedKeys.v21520,
       maskMove750)]⟩,
     ⟨(blockIndex 17), (blockIndex 333), mark17, mark333, template63, [
       (EN.Certificate.SharedKeys.v21087, maskMove385), (EN.Certificate.SharedKeys.v21521,
       maskMove750)]⟩,
     ⟨(blockIndex 17), (blockIndex 335), mark17, mark335, template63, [
       (EN.Certificate.SharedKeys.v21085, maskMove385), (EN.Certificate.SharedKeys.v21508,
       maskMove752)]⟩,
     ⟨(blockIndex 17), (blockIndex 336), mark17, mark336, template63, [
       (EN.Certificate.SharedKeys.v21088, maskMove385), (EN.Certificate.SharedKeys.v21515,
       maskMove752)]⟩,
     ⟨(blockIndex 17), (blockIndex 337), mark17, mark337, template63, [
       (EN.Certificate.SharedKeys.v21089, maskMove385), (EN.Certificate.SharedKeys.v21516,
       maskMove753)]⟩,
     ⟨(blockIndex 37), (blockIndex 37), mark37, mark37, template82, [
       (EN.Certificate.SharedKeys.v16134, maskMove140), (EN.Certificate.SharedKeys.v17636,
       maskMove516)]⟩,
     ⟨(blockIndex 37), (blockIndex 38), mark37, mark38, template82, [
       (EN.Certificate.SharedKeys.v16135, maskMove140), (EN.Certificate.SharedKeys.v17638,
       maskMove516)]⟩,
     ⟨(blockIndex 37), (blockIndex 41), mark37, mark41, template82, [
       (EN.Certificate.SharedKeys.v16135, maskMove142), (EN.Certificate.SharedKeys.v17637,
       maskMove517)]⟩,
     ⟨(blockIndex 37), (blockIndex 46), mark37, mark46, template83, [
       (EN.Certificate.SharedKeys.v04467, maskMove27)]⟩,
     ⟨(blockIndex 37), (blockIndex 47), mark37, mark47, template84, [
       (EN.Certificate.SharedKeys.v17527, maskMove147), (EN.Certificate.SharedKeys.v20671,
       maskMove521)]⟩,
     ⟨(blockIndex 37), (blockIndex 48), mark37, mark48, template83, [
       (EN.Certificate.SharedKeys.v04471, maskMove20)]⟩,
     ⟨(blockIndex 37), (blockIndex 49), mark37, mark49, template84, [
       (EN.Certificate.SharedKeys.v17528, maskMove147), (EN.Certificate.SharedKeys.v20672,
       maskMove521)]⟩,
     ⟨(blockIndex 37), (blockIndex 50), mark37, mark50, template83, [
       (EN.Certificate.SharedKeys.v04470, maskMove26)]⟩,
     ⟨(blockIndex 37), (blockIndex 51), mark37, mark51, template84, [
       (EN.Certificate.SharedKeys.v17529, maskMove147), (EN.Certificate.SharedKeys.v20673,
       maskMove521)]⟩,
     ⟨(blockIndex 37), (blockIndex 60), mark37, mark60, template84, [
       (EN.Certificate.SharedKeys.v17530, maskMove147), (EN.Certificate.SharedKeys.v20674,
       maskMove521)]⟩] (by checked_rfl)

end Representatives1312

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1344


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 61), mark37, mark61, template85, [
      (EN.Certificate.SharedKeys.v17592, maskMove151), (EN.Certificate.SharedKeys.v20720,
      maskMove523)]⟩,
     ⟨(blockIndex 37), (blockIndex 62), mark37, mark62, template85, [
       (EN.Certificate.SharedKeys.v17593, maskMove151), (EN.Certificate.SharedKeys.v20722,
       maskMove523)]⟩,
     ⟨(blockIndex 37), (blockIndex 63), mark37, mark63, template85, [
       (EN.Certificate.SharedKeys.v17595, maskMove151), (EN.Certificate.SharedKeys.v20723,
       maskMove523)]⟩,
     ⟨(blockIndex 37), (blockIndex 65), mark37, mark65, template85, [
       (EN.Certificate.SharedKeys.v17594, maskMove151), (EN.Certificate.SharedKeys.v20721,
       maskMove523)]⟩,
     ⟨(blockIndex 37), (blockIndex 66), mark37, mark66, template85, [
       (EN.Certificate.SharedKeys.v17596, maskMove151), (EN.Certificate.SharedKeys.v20724,
       maskMove523)]⟩,
     ⟨(blockIndex 37), (blockIndex 67), mark37, mark67, template85, [
       (EN.Certificate.SharedKeys.v17597, maskMove151), (EN.Certificate.SharedKeys.v20725,
       maskMove523)]⟩,
     ⟨(blockIndex 37), (blockIndex 69), mark37, mark69, template85, [
       (EN.Certificate.SharedKeys.v17598, maskMove151), (EN.Certificate.SharedKeys.v20726,
       maskMove523)]⟩,
     ⟨(blockIndex 37), (blockIndex 79), mark37, mark79, template86, [
       (EN.Certificate.SharedKeys.v17636, maskMove160), (EN.Certificate.SharedKeys.v20779,
       maskMove529)]⟩,
     ⟨(blockIndex 37), (blockIndex 80), mark37, mark80, template86, [
       (EN.Certificate.SharedKeys.v17637, maskMove160), (EN.Certificate.SharedKeys.v20781,
       maskMove529)]⟩,
     ⟨(blockIndex 37), (blockIndex 81), mark37, mark81, template86, [
       (EN.Certificate.SharedKeys.v17638, maskMove160), (EN.Certificate.SharedKeys.v20782,
       maskMove529)]⟩,
     ⟨(blockIndex 37), (blockIndex 83), mark37, mark83, template86, [
       (EN.Certificate.SharedKeys.v17637, maskMove163), (EN.Certificate.SharedKeys.v20780,
       maskMove529)]⟩,
     ⟨(blockIndex 37), (blockIndex 88), mark37, mark88, template86, [
       (EN.Certificate.SharedKeys.v17639, maskMove160), (EN.Certificate.SharedKeys.v20783,
       maskMove529)]⟩,
     ⟨(blockIndex 37), (blockIndex 132), mark37, mark132, template87, [
       (EN.Certificate.SharedKeys.v20671, maskMove229), (EN.Certificate.SharedKeys.v21399,
       maskMove591)]⟩,
     ⟨(blockIndex 37), (blockIndex 133), mark37, mark133, template87, [
       (EN.Certificate.SharedKeys.v20672, maskMove229), (EN.Certificate.SharedKeys.v21400,
       maskMove591)]⟩,
     ⟨(blockIndex 37), (blockIndex 135), mark37, mark135, template87, [
       (EN.Certificate.SharedKeys.v20673, maskMove229), (EN.Certificate.SharedKeys.v21401,
       maskMove591)]⟩,
     ⟨(blockIndex 37), (blockIndex 139), mark37, mark139, template87, [
       (EN.Certificate.SharedKeys.v20674, maskMove229), (EN.Certificate.SharedKeys.v21402,
       maskMove591)]⟩,
     ⟨(blockIndex 37), (blockIndex 141), mark37, mark141, template88, [
       (EN.Certificate.SharedKeys.v20720, maskMove232), (EN.Certificate.SharedKeys.v21443,
       maskMove594)]⟩,
     ⟨(blockIndex 37), (blockIndex 142), mark37, mark142, template88, [
       (EN.Certificate.SharedKeys.v20722, maskMove232), (EN.Certificate.SharedKeys.v21445,
       maskMove594)]⟩,
     ⟨(blockIndex 37), (blockIndex 144), mark37, mark144, template88, [
       (EN.Certificate.SharedKeys.v20723, maskMove232), (EN.Certificate.SharedKeys.v21446,
       maskMove594)]⟩,
     ⟨(blockIndex 37), (blockIndex 145), mark37, mark145, template88, [
       (EN.Certificate.SharedKeys.v20721, maskMove232), (EN.Certificate.SharedKeys.v21444,
       maskMove594)]⟩,
     ⟨(blockIndex 37), (blockIndex 146), mark37, mark146, template88, [
       (EN.Certificate.SharedKeys.v20724, maskMove232), (EN.Certificate.SharedKeys.v21447,
       maskMove594)]⟩,
     ⟨(blockIndex 37), (blockIndex 148), mark37, mark148, template88, [
       (EN.Certificate.SharedKeys.v20725, maskMove232), (EN.Certificate.SharedKeys.v21448,
       maskMove594)]⟩,
     ⟨(blockIndex 37), (blockIndex 149), mark37, mark149, template88, [
       (EN.Certificate.SharedKeys.v20726, maskMove232), (EN.Certificate.SharedKeys.v21449,
       maskMove594)]⟩,
     ⟨(blockIndex 37), (blockIndex 161), mark37, mark161, template89, [
       (EN.Certificate.SharedKeys.v20779, maskMove241), (EN.Certificate.SharedKeys.v21497,
       maskMove606)]⟩,
     ⟨(blockIndex 37), (blockIndex 162), mark37, mark162, template89, [
       (EN.Certificate.SharedKeys.v20781, maskMove241), (EN.Certificate.SharedKeys.v21499,
       maskMove606)]⟩,
     ⟨(blockIndex 37), (blockIndex 164), mark37, mark164, template89, [
       (EN.Certificate.SharedKeys.v20782, maskMove241), (EN.Certificate.SharedKeys.v21500,
       maskMove606)]⟩,
     ⟨(blockIndex 37), (blockIndex 165), mark37, mark165, template89, [
       (EN.Certificate.SharedKeys.v20780, maskMove241), (EN.Certificate.SharedKeys.v21498,
       maskMove606)]⟩,
     ⟨(blockIndex 37), (blockIndex 170), mark37, mark170, template89, [
       (EN.Certificate.SharedKeys.v20783, maskMove241), (EN.Certificate.SharedKeys.v21501,
       maskMove606)]⟩,
     ⟨(blockIndex 37), (blockIndex 295), mark37, mark295, template90, [
       (EN.Certificate.SharedKeys.v21399, maskMove380), (EN.Certificate.SharedKeys.v21526,
       maskMove738)]⟩,
     ⟨(blockIndex 37), (blockIndex 296), mark37, mark296, template90, [
       (EN.Certificate.SharedKeys.v21400, maskMove380), (EN.Certificate.SharedKeys.v21527,
       maskMove738)]⟩,
     ⟨(blockIndex 37), (blockIndex 302), mark37, mark302, template90, [
       (EN.Certificate.SharedKeys.v21402, maskMove380), (EN.Certificate.SharedKeys.v21528,
       maskMove738)]⟩,
     ⟨(blockIndex 37), (blockIndex 305), mark37, mark305, template91, [
       (EN.Certificate.SharedKeys.v21443, maskMove382), (EN.Certificate.SharedKeys.v21537,
       maskMove741)]⟩] (by checked_rfl)

end Representatives1344

namespace Representatives1376


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 306), mark37, mark306, template91, [
      (EN.Certificate.SharedKeys.v21445, maskMove382), (EN.Certificate.SharedKeys.v21539,
      maskMove741)]⟩,
     ⟨(blockIndex 37), (blockIndex 309), mark37, mark309, template91, [
       (EN.Certificate.SharedKeys.v21444, maskMove382), (EN.Certificate.SharedKeys.v21538,
       maskMove741)]⟩,
     ⟨(blockIndex 37), (blockIndex 310), mark37, mark310, template91, [
       (EN.Certificate.SharedKeys.v21447, maskMove382), (EN.Certificate.SharedKeys.v21540,
       maskMove741)]⟩,
     ⟨(blockIndex 37), (blockIndex 313), mark37, mark313, template91, [
       (EN.Certificate.SharedKeys.v21449, maskMove382), (EN.Certificate.SharedKeys.v21541,
       maskMove741)]⟩,
     ⟨(blockIndex 37), (blockIndex 327), mark37, mark327, template92, [
       (EN.Certificate.SharedKeys.v21497, maskMove390), (EN.Certificate.SharedKeys.v21550,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 328), mark37, mark328, template92, [
       (EN.Certificate.SharedKeys.v21499, maskMove390), (EN.Certificate.SharedKeys.v21552,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 331), mark37, mark331, template92, [
       (EN.Certificate.SharedKeys.v21498, maskMove390), (EN.Certificate.SharedKeys.v21551,
       maskMove760)]⟩,
     ⟨(blockIndex 37), (blockIndex 336), mark37, mark336, template92, [
       (EN.Certificate.SharedKeys.v21501, maskMove390), (EN.Certificate.SharedKeys.v21553,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 38), mark38, mark38, template82, [
       (EN.Certificate.SharedKeys.v16136, maskMove140), (EN.Certificate.SharedKeys.v17647,
       maskMove516)]⟩,
     ⟨(blockIndex 38), (blockIndex 39), mark38, mark39, template82, [
       (EN.Certificate.SharedKeys.v16137, maskMove140), (EN.Certificate.SharedKeys.v17648,
       maskMove516)]⟩,
     ⟨(blockIndex 38), (blockIndex 41), mark38, mark41, template82, [
       (EN.Certificate.SharedKeys.v16137, maskMove141), (EN.Certificate.SharedKeys.v17642,
       maskMove517)]⟩,
     ⟨(blockIndex 38), (blockIndex 42), mark38, mark42, template82, [
       (EN.Certificate.SharedKeys.v16138, maskMove140), (EN.Certificate.SharedKeys.v17649,
       maskMove516)]⟩,
     ⟨(blockIndex 38), (blockIndex 43), mark38, mark43, template82, [
       (EN.Certificate.SharedKeys.v16139, maskMove140), (EN.Certificate.SharedKeys.v17650,
       maskMove516)]⟩,
     ⟨(blockIndex 38), (blockIndex 45), mark38, mark45, template82, [
       (EN.Certificate.SharedKeys.v16139, maskMove141), (EN.Certificate.SharedKeys.v17645,
       maskMove518)]⟩,
     ⟨(blockIndex 38), (blockIndex 46), mark38, mark46, template83, [
       (EN.Certificate.SharedKeys.v04471, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 47), mark38, mark47, template84, [
       (EN.Certificate.SharedKeys.v17528, maskMove147), (EN.Certificate.SharedKeys.v20672,
       maskMove521)]⟩,
     ⟨(blockIndex 38), (blockIndex 48), mark38, mark48, template83, [
       (EN.Certificate.SharedKeys.v04476, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 49), mark38, mark49, template84, [
       (EN.Certificate.SharedKeys.v17531, maskMove147), (EN.Certificate.SharedKeys.v20675,
       maskMove521)]⟩,
     ⟨(blockIndex 38), (blockIndex 50), mark38, mark50, template83, [
       (EN.Certificate.SharedKeys.v04481, maskMove24)]⟩,
     ⟨(blockIndex 38), (blockIndex 51), mark38, mark51, template84, [
       (EN.Certificate.SharedKeys.v17532, maskMove147), (EN.Certificate.SharedKeys.v20677,
       maskMove521)]⟩,
     ⟨(blockIndex 38), (blockIndex 54), mark38, mark54, template83, [
       (EN.Certificate.SharedKeys.v04486, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 55), mark38, mark55, template84, [
       (EN.Certificate.SharedKeys.v17533, maskMove147), (EN.Certificate.SharedKeys.v20678,
       maskMove521)]⟩,
     ⟨(blockIndex 38), (blockIndex 56), mark38, mark56, template83, [
       (EN.Certificate.SharedKeys.v04490, maskMove30)]⟩,
     ⟨(blockIndex 38), (blockIndex 57), mark38, mark57, template84, [
       (EN.Certificate.SharedKeys.v17534, maskMove147), (EN.Certificate.SharedKeys.v20680,
       maskMove521)]⟩,
     ⟨(blockIndex 38), (blockIndex 60), mark38, mark60, template84, [
       (EN.Certificate.SharedKeys.v17535, maskMove147), (EN.Certificate.SharedKeys.v20681,
       maskMove521)]⟩,
     ⟨(blockIndex 38), (blockIndex 61), mark38, mark61, template85, [
       (EN.Certificate.SharedKeys.v17593, maskMove151), (EN.Certificate.SharedKeys.v20722,
       maskMove523)]⟩,
     ⟨(blockIndex 38), (blockIndex 62), mark38, mark62, template85, [
       (EN.Certificate.SharedKeys.v17599, maskMove151), (EN.Certificate.SharedKeys.v20733,
       maskMove523)]⟩,
     ⟨(blockIndex 38), (blockIndex 63), mark38, mark63, template85, [
       (EN.Certificate.SharedKeys.v17601, maskMove151), (EN.Certificate.SharedKeys.v20735,
       maskMove523)]⟩,
     ⟨(blockIndex 38), (blockIndex 65), mark38, mark65, template85, [
       (EN.Certificate.SharedKeys.v17600, maskMove151), (EN.Certificate.SharedKeys.v20728,
       maskMove523)]⟩,
     ⟨(blockIndex 38), (blockIndex 66), mark38, mark66, template85, [
       (EN.Certificate.SharedKeys.v17602, maskMove151), (EN.Certificate.SharedKeys.v20736,
       maskMove523)]⟩,
     ⟨(blockIndex 38), (blockIndex 67), mark38, mark67, template85, [
       (EN.Certificate.SharedKeys.v17603, maskMove151), (EN.Certificate.SharedKeys.v20738,
       maskMove523)]⟩,
     ⟨(blockIndex 38), (blockIndex 69), mark38, mark69, template85, [
       (EN.Certificate.SharedKeys.v17604, maskMove151), (EN.Certificate.SharedKeys.v20739,
       maskMove523)]⟩] (by checked_rfl)

end Representatives1376

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1408


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 70), mark38, mark70, template93, [
      (EN.Certificate.SharedKeys.v17596, maskMove157), (EN.Certificate.SharedKeys.v20724,
      maskMove527)]⟩,
     ⟨(blockIndex 38), (blockIndex 71), mark38, mark71, template93, [
       (EN.Certificate.SharedKeys.v17616, maskMove157), (EN.Certificate.SharedKeys.v20747,
       maskMove527)]⟩,
     ⟨(blockIndex 38), (blockIndex 72), mark38, mark72, template93, [
       (EN.Certificate.SharedKeys.v17617, maskMove157), (EN.Certificate.SharedKeys.v20749,
       maskMove527)]⟩,
     ⟨(blockIndex 38), (blockIndex 74), mark38, mark74, template93, [
       (EN.Certificate.SharedKeys.v17602, maskMove157), (EN.Certificate.SharedKeys.v20736,
       maskMove527)]⟩,
     ⟨(blockIndex 38), (blockIndex 75), mark38, mark75, template93, [
       (EN.Certificate.SharedKeys.v17612, maskMove157), (EN.Certificate.SharedKeys.v20743,
       maskMove527)]⟩,
     ⟨(blockIndex 38), (blockIndex 77), mark38, mark77, template93, [
       (EN.Certificate.SharedKeys.v17607, maskMove157), (EN.Certificate.SharedKeys.v20730,
       maskMove527)]⟩,
     ⟨(blockIndex 38), (blockIndex 78), mark38, mark78, template93, [
       (EN.Certificate.SharedKeys.v17618, maskMove157), (EN.Certificate.SharedKeys.v20750,
       maskMove527)]⟩,
     ⟨(blockIndex 38), (blockIndex 79), mark38, mark79, template86, [
       (EN.Certificate.SharedKeys.v17637, maskMove160), (EN.Certificate.SharedKeys.v20781,
       maskMove529)]⟩,
     ⟨(blockIndex 38), (blockIndex 80), mark38, mark80, template86, [
       (EN.Certificate.SharedKeys.v17640, maskMove160), (EN.Certificate.SharedKeys.v20791,
       maskMove529)]⟩,
     ⟨(blockIndex 38), (blockIndex 81), mark38, mark81, template86, [
       (EN.Certificate.SharedKeys.v17642, maskMove160), (EN.Certificate.SharedKeys.v20793,
       maskMove529)]⟩,
     ⟨(blockIndex 38), (blockIndex 83), mark38, mark83, template86, [
       (EN.Certificate.SharedKeys.v17641, maskMove160), (EN.Certificate.SharedKeys.v20785,
       maskMove529)]⟩,
     ⟨(blockIndex 38), (blockIndex 84), mark38, mark84, template86, [
       (EN.Certificate.SharedKeys.v17643, maskMove160), (EN.Certificate.SharedKeys.v20794,
       maskMove529)]⟩,
     ⟨(blockIndex 38), (blockIndex 85), mark38, mark85, template86, [
       (EN.Certificate.SharedKeys.v17645, maskMove160), (EN.Certificate.SharedKeys.v20796,
       maskMove529)]⟩,
     ⟨(blockIndex 38), (blockIndex 87), mark38, mark87, template86, [
       (EN.Certificate.SharedKeys.v17644, maskMove160), (EN.Certificate.SharedKeys.v20788,
       maskMove531)]⟩,
     ⟨(blockIndex 38), (blockIndex 88), mark38, mark88, template86, [
       (EN.Certificate.SharedKeys.v17646, maskMove160), (EN.Certificate.SharedKeys.v20797,
       maskMove529)]⟩,
     ⟨(blockIndex 38), (blockIndex 89), mark38, mark89, template94, [
       (EN.Certificate.SharedKeys.v04470, maskMove23)]⟩,
     ⟨(blockIndex 38), (blockIndex 90), mark38, mark90, template95, [
       (EN.Certificate.SharedKeys.v17529, maskMove191), (EN.Certificate.SharedKeys.v20673,
       maskMove561)]⟩,
     ⟨(blockIndex 38), (blockIndex 91), mark38, mark91, template94, [
       (EN.Certificate.SharedKeys.v04475, maskMove23)]⟩,
     ⟨(blockIndex 38), (blockIndex 92), mark38, mark92, template95, [
       (EN.Certificate.SharedKeys.v17536, maskMove191), (EN.Certificate.SharedKeys.v20683,
       maskMove561)]⟩,
     ⟨(blockIndex 38), (blockIndex 93), mark38, mark93, template94, [
       (EN.Certificate.SharedKeys.v04481, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 94), mark38, mark94, template95, [
       (EN.Certificate.SharedKeys.v17532, maskMove191), (EN.Certificate.SharedKeys.v20677,
       maskMove561)]⟩,
     ⟨(blockIndex 38), (blockIndex 95), mark38, mark95, template94, [
       (EN.Certificate.SharedKeys.v04480, maskMove22)]⟩,
     ⟨(blockIndex 38), (blockIndex 96), mark38, mark96, template95, [
       (EN.Certificate.SharedKeys.v17537, maskMove191), (EN.Certificate.SharedKeys.v20684,
       maskMove561)]⟩,
     ⟨(blockIndex 38), (blockIndex 97), mark38, mark97, template94, [
       (EN.Certificate.SharedKeys.v04485, maskMove23)]⟩,
     ⟨(blockIndex 38), (blockIndex 98), mark38, mark98, template95, [
       (EN.Certificate.SharedKeys.v17538, maskMove191), (EN.Certificate.SharedKeys.v20685,
       maskMove561)]⟩,
     ⟨(blockIndex 38), (blockIndex 99), mark38, mark99, template94, [
       (EN.Certificate.SharedKeys.v04490, maskMove20)]⟩,
     ⟨(blockIndex 38), (blockIndex 100), mark38, mark100, template95, [
       (EN.Certificate.SharedKeys.v17534, maskMove192), (EN.Certificate.SharedKeys.v20680,
       maskMove562)]⟩,
     ⟨(blockIndex 38), (blockIndex 101), mark38, mark101, template94, [
       (EN.Certificate.SharedKeys.v04489, maskMove22)]⟩,
     ⟨(blockIndex 38), (blockIndex 102), mark38, mark102, template95, [
       (EN.Certificate.SharedKeys.v17539, maskMove191), (EN.Certificate.SharedKeys.v20686,
       maskMove561)]⟩,
     ⟨(blockIndex 38), (blockIndex 103), mark38, mark103, template95, [
       (EN.Certificate.SharedKeys.v17540, maskMove191), (EN.Certificate.SharedKeys.v20687,
       maskMove561)]⟩,
     ⟨(blockIndex 38), (blockIndex 104), mark38, mark104, template96, [
       (EN.Certificate.SharedKeys.v17595, maskMove193), (EN.Certificate.SharedKeys.v20723,
       maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 105), mark38, mark105, template96, [
       (EN.Certificate.SharedKeys.v17610, maskMove193), (EN.Certificate.SharedKeys.v20741,
       maskMove563)]⟩] (by checked_rfl)

end Representatives1408

namespace Representatives1440


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 106), mark38, mark106, template96, [
      (EN.Certificate.SharedKeys.v17601, maskMove193), (EN.Certificate.SharedKeys.v20735,
      maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 107), mark38, mark107, template96, [
       (EN.Certificate.SharedKeys.v17611, maskMove193), (EN.Certificate.SharedKeys.v20742,
       maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 108), mark38, mark108, template96, [
       (EN.Certificate.SharedKeys.v17606, maskMove193), (EN.Certificate.SharedKeys.v20729,
       maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 109), mark38, mark109, template96, [
       (EN.Certificate.SharedKeys.v17613, maskMove193), (EN.Certificate.SharedKeys.v20744,
       maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 110), mark38, mark110, template96, [
       (EN.Certificate.SharedKeys.v17612, maskMove193), (EN.Certificate.SharedKeys.v20743,
       maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 111), mark38, mark111, template96, [
       (EN.Certificate.SharedKeys.v17614, maskMove193), (EN.Certificate.SharedKeys.v20745,
       maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 112), mark38, mark112, template96, [
       (EN.Certificate.SharedKeys.v17615, maskMove193), (EN.Certificate.SharedKeys.v20746,
       maskMove563)]⟩,
     ⟨(blockIndex 38), (blockIndex 113), mark38, mark113, template97, [
       (EN.Certificate.SharedKeys.v17597, maskMove199), (EN.Certificate.SharedKeys.v20725,
       maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 114), mark38, mark114, template97, [
       (EN.Certificate.SharedKeys.v17619, maskMove199), (EN.Certificate.SharedKeys.v20752,
       maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 115), mark38, mark115, template97, [
       (EN.Certificate.SharedKeys.v17617, maskMove199), (EN.Certificate.SharedKeys.v20749,
       maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 116), mark38, mark116, template97, [
       (EN.Certificate.SharedKeys.v17620, maskMove199), (EN.Certificate.SharedKeys.v20753,
       maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 117), mark38, mark117, template97, [
       (EN.Certificate.SharedKeys.v17613, maskMove199), (EN.Certificate.SharedKeys.v20744,
       maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 118), mark38, mark118, template97, [
       (EN.Certificate.SharedKeys.v17603, maskMove199), (EN.Certificate.SharedKeys.v20738,
       maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 119), mark38, mark119, template97, [
       (EN.Certificate.SharedKeys.v17614, maskMove200), (EN.Certificate.SharedKeys.v20745,
       maskMove569)]⟩,
     ⟨(blockIndex 38), (blockIndex 120), mark38, mark120, template97, [
       (EN.Certificate.SharedKeys.v17608, maskMove199), (EN.Certificate.SharedKeys.v20731,
       maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 121), mark38, mark121, template97, [
       (EN.Certificate.SharedKeys.v17621, maskMove199), (EN.Certificate.SharedKeys.v20754,
       maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 122), mark38, mark122, template98, [
       (EN.Certificate.SharedKeys.v17638, maskMove201), (EN.Certificate.SharedKeys.v20782,
       maskMove570)]⟩,
     ⟨(blockIndex 38), (blockIndex 123), mark38, mark123, template98, [
       (EN.Certificate.SharedKeys.v17647, maskMove201), (EN.Certificate.SharedKeys.v20799,
       maskMove570)]⟩,
     ⟨(blockIndex 38), (blockIndex 124), mark38, mark124, template98, [
       (EN.Certificate.SharedKeys.v17642, maskMove201), (EN.Certificate.SharedKeys.v20793,
       maskMove570)]⟩,
     ⟨(blockIndex 38), (blockIndex 125), mark38, mark125, template98, [
       (EN.Certificate.SharedKeys.v17648, maskMove201), (EN.Certificate.SharedKeys.v20800,
       maskMove570)]⟩,
     ⟨(blockIndex 38), (blockIndex 126), mark38, mark126, template98, [
       (EN.Certificate.SharedKeys.v17642, maskMove202), (EN.Certificate.SharedKeys.v20786,
       maskMove570)]⟩,
     ⟨(blockIndex 38), (blockIndex 127), mark38, mark127, template98, [
       (EN.Certificate.SharedKeys.v17649, maskMove201), (EN.Certificate.SharedKeys.v20801,
       maskMove570)]⟩,
     ⟨(blockIndex 38), (blockIndex 128), mark38, mark128, template98, [
       (EN.Certificate.SharedKeys.v17645, maskMove203), (EN.Certificate.SharedKeys.v20796,
       maskMove571)]⟩,
     ⟨(blockIndex 38), (blockIndex 129), mark38, mark129, template98, [
       (EN.Certificate.SharedKeys.v17650, maskMove201), (EN.Certificate.SharedKeys.v20802,
       maskMove570)]⟩,
     ⟨(blockIndex 38), (blockIndex 130), mark38, mark130, template98, [
       (EN.Certificate.SharedKeys.v17645, maskMove204), (EN.Certificate.SharedKeys.v20789,
       maskMove571)]⟩,
     ⟨(blockIndex 38), (blockIndex 131), mark38, mark131, template98, [
       (EN.Certificate.SharedKeys.v17651, maskMove201), (EN.Certificate.SharedKeys.v20803,
       maskMove570)]⟩,
     ⟨(blockIndex 38), (blockIndex 132), mark38, mark132, template87, [
       (EN.Certificate.SharedKeys.v20672, maskMove229), (EN.Certificate.SharedKeys.v21400,
       maskMove591)]⟩,
     ⟨(blockIndex 38), (blockIndex 133), mark38, mark133, template87, [
       (EN.Certificate.SharedKeys.v20675, maskMove229), (EN.Certificate.SharedKeys.v21403,
       maskMove591)]⟩,
     ⟨(blockIndex 38), (blockIndex 134), mark38, mark134, template87, [
       (EN.Certificate.SharedKeys.v20676, maskMove229), (EN.Certificate.SharedKeys.v21404,
       maskMove591)]⟩,
     ⟨(blockIndex 38), (blockIndex 135), mark38, mark135, template87, [
       (EN.Certificate.SharedKeys.v20677, maskMove229), (EN.Certificate.SharedKeys.v21405,
       maskMove591)]⟩,
     ⟨(blockIndex 38), (blockIndex 136), mark38, mark136, template87, [
       (EN.Certificate.SharedKeys.v20678, maskMove229), (EN.Certificate.SharedKeys.v21406,
       maskMove591)]⟩,
     ⟨(blockIndex 38), (blockIndex 137), mark38, mark137, template87, [
       (EN.Certificate.SharedKeys.v20679, maskMove229), (EN.Certificate.SharedKeys.v21407,
       maskMove591)]⟩] (by checked_rfl)

end Representatives1440

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1472


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 138), mark38, mark138, template87, [
      (EN.Certificate.SharedKeys.v20680, maskMove229), (EN.Certificate.SharedKeys.v21408,
      maskMove591)]⟩,
     ⟨(blockIndex 38), (blockIndex 139), mark38, mark139, template87, [
       (EN.Certificate.SharedKeys.v20681, maskMove229), (EN.Certificate.SharedKeys.v21409,
       maskMove591)]⟩,
     ⟨(blockIndex 38), (blockIndex 140), mark38, mark140, template87, [
       (EN.Certificate.SharedKeys.v20682, maskMove229), (EN.Certificate.SharedKeys.v21410,
       maskMove591)]⟩,
     ⟨(blockIndex 38), (blockIndex 141), mark38, mark141, template88, [
       (EN.Certificate.SharedKeys.v20722, maskMove232), (EN.Certificate.SharedKeys.v21445,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 142), mark38, mark142, template88, [
       (EN.Certificate.SharedKeys.v20733, maskMove232), (EN.Certificate.SharedKeys.v21456,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 143), mark38, mark143, template88, [
       (EN.Certificate.SharedKeys.v20734, maskMove232), (EN.Certificate.SharedKeys.v21457,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 144), mark38, mark144, template88, [
       (EN.Certificate.SharedKeys.v20735, maskMove232), (EN.Certificate.SharedKeys.v21458,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 145), mark38, mark145, template88, [
       (EN.Certificate.SharedKeys.v20728, maskMove232), (EN.Certificate.SharedKeys.v21451,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 146), mark38, mark146, template88, [
       (EN.Certificate.SharedKeys.v20736, maskMove232), (EN.Certificate.SharedKeys.v21459,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 147), mark38, mark147, template88, [
       (EN.Certificate.SharedKeys.v20737, maskMove232), (EN.Certificate.SharedKeys.v21460,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 148), mark38, mark148, template88, [
       (EN.Certificate.SharedKeys.v20738, maskMove232), (EN.Certificate.SharedKeys.v21461,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 149), mark38, mark149, template88, [
       (EN.Certificate.SharedKeys.v20739, maskMove232), (EN.Certificate.SharedKeys.v21462,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 150), mark38, mark150, template88, [
       (EN.Certificate.SharedKeys.v20740, maskMove232), (EN.Certificate.SharedKeys.v21463,
       maskMove594)]⟩,
     ⟨(blockIndex 38), (blockIndex 151), mark38, mark151, template99, [
       (EN.Certificate.SharedKeys.v20724, maskMove238), (EN.Certificate.SharedKeys.v21447,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 152), mark38, mark152, template99, [
       (EN.Certificate.SharedKeys.v20747, maskMove238), (EN.Certificate.SharedKeys.v21468,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 153), mark38, mark153, template99, [
       (EN.Certificate.SharedKeys.v20748, maskMove238), (EN.Certificate.SharedKeys.v21469,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 154), mark38, mark154, template99, [
       (EN.Certificate.SharedKeys.v20749, maskMove238), (EN.Certificate.SharedKeys.v21470,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 155), mark38, mark155, template99, [
       (EN.Certificate.SharedKeys.v20736, maskMove238), (EN.Certificate.SharedKeys.v21459,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 156), mark38, mark156, template99, [
       (EN.Certificate.SharedKeys.v20737, maskMove240), (EN.Certificate.SharedKeys.v21460,
       maskMove604)]⟩,
     ⟨(blockIndex 38), (blockIndex 157), mark38, mark157, template99, [
       (EN.Certificate.SharedKeys.v20743, maskMove238), (EN.Certificate.SharedKeys.v21465,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 158), mark38, mark158, template99, [
       (EN.Certificate.SharedKeys.v20730, maskMove238), (EN.Certificate.SharedKeys.v21453,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 159), mark38, mark159, template99, [
       (EN.Certificate.SharedKeys.v20750, maskMove238), (EN.Certificate.SharedKeys.v21471,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 160), mark38, mark160, template99, [
       (EN.Certificate.SharedKeys.v20751, maskMove238), (EN.Certificate.SharedKeys.v21472,
       maskMove602)]⟩,
     ⟨(blockIndex 38), (blockIndex 161), mark38, mark161, template89, [
       (EN.Certificate.SharedKeys.v20781, maskMove241), (EN.Certificate.SharedKeys.v21499,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 162), mark38, mark162, template89, [
       (EN.Certificate.SharedKeys.v20791, maskMove241), (EN.Certificate.SharedKeys.v21509,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 163), mark38, mark163, template89, [
       (EN.Certificate.SharedKeys.v20792, maskMove241), (EN.Certificate.SharedKeys.v21510,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 164), mark38, mark164, template89, [
       (EN.Certificate.SharedKeys.v20793, maskMove241), (EN.Certificate.SharedKeys.v21511,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 165), mark38, mark165, template89, [
       (EN.Certificate.SharedKeys.v20785, maskMove241), (EN.Certificate.SharedKeys.v21503,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 166), mark38, mark166, template89, [
       (EN.Certificate.SharedKeys.v20794, maskMove241), (EN.Certificate.SharedKeys.v21512,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 167), mark38, mark167, template89, [
       (EN.Certificate.SharedKeys.v20795, maskMove241), (EN.Certificate.SharedKeys.v21513,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 168), mark38, mark168, template89, [
       (EN.Certificate.SharedKeys.v20796, maskMove241), (EN.Certificate.SharedKeys.v21514,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 169), mark38, mark169, template89, [
       (EN.Certificate.SharedKeys.v20788, maskMove243), (EN.Certificate.SharedKeys.v21506,
       maskMove609)]⟩] (by checked_rfl)

end Representatives1472

namespace Representatives1504


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 170), mark38, mark170, template89, [
      (EN.Certificate.SharedKeys.v20797, maskMove241), (EN.Certificate.SharedKeys.v21515,
      maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 171), mark38, mark171, template89, [
       (EN.Certificate.SharedKeys.v20798, maskMove241), (EN.Certificate.SharedKeys.v21516,
       maskMove606)]⟩,
     ⟨(blockIndex 38), (blockIndex 255), mark38, mark255, template100, [
       (EN.Certificate.SharedKeys.v20673, maskMove340), (EN.Certificate.SharedKeys.v21401,
       maskMove698)]⟩,
     ⟨(blockIndex 38), (blockIndex 256), mark38, mark256, template100, [
       (EN.Certificate.SharedKeys.v20683, maskMove340), (EN.Certificate.SharedKeys.v21411,
       maskMove698)]⟩,
     ⟨(blockIndex 38), (blockIndex 257), mark38, mark257, template100, [
       (EN.Certificate.SharedKeys.v20677, maskMove340), (EN.Certificate.SharedKeys.v21405,
       maskMove698)]⟩,
     ⟨(blockIndex 38), (blockIndex 259), mark38, mark259, template100, [
       (EN.Certificate.SharedKeys.v20685, maskMove340), (EN.Certificate.SharedKeys.v21412,
       maskMove698)]⟩,
     ⟨(blockIndex 38), (blockIndex 260), mark38, mark260, template100, [
       (EN.Certificate.SharedKeys.v20680, maskMove341), (EN.Certificate.SharedKeys.v21408,
       maskMove699)]⟩,
     ⟨(blockIndex 38), (blockIndex 262), mark38, mark262, template100, [
       (EN.Certificate.SharedKeys.v20687, maskMove340), (EN.Certificate.SharedKeys.v21413,
       maskMove698)]⟩,
     ⟨(blockIndex 38), (blockIndex 264), mark38, mark264, template101, [
       (EN.Certificate.SharedKeys.v20723, maskMove342), (EN.Certificate.SharedKeys.v21446,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 265), mark38, mark265, template101, [
       (EN.Certificate.SharedKeys.v20741, maskMove342), (EN.Certificate.SharedKeys.v21464,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 266), mark38, mark266, template101, [
       (EN.Certificate.SharedKeys.v20735, maskMove342), (EN.Certificate.SharedKeys.v21458,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 268), mark38, mark268, template101, [
       (EN.Certificate.SharedKeys.v20729, maskMove342), (EN.Certificate.SharedKeys.v21452,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 269), mark38, mark269, template101, [
       (EN.Certificate.SharedKeys.v20744, maskMove342), (EN.Certificate.SharedKeys.v21466,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 270), mark38, mark270, template101, [
       (EN.Certificate.SharedKeys.v20743, maskMove342), (EN.Certificate.SharedKeys.v21465,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 272), mark38, mark272, template101, [
       (EN.Certificate.SharedKeys.v20746, maskMove342), (EN.Certificate.SharedKeys.v21467,
       maskMove700)]⟩,
     ⟨(blockIndex 38), (blockIndex 274), mark38, mark274, template102, [
       (EN.Certificate.SharedKeys.v20725, maskMove345), (EN.Certificate.SharedKeys.v21448,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 275), mark38, mark275, template102, [
       (EN.Certificate.SharedKeys.v20752, maskMove345), (EN.Certificate.SharedKeys.v21473,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 276), mark38, mark276, template102, [
       (EN.Certificate.SharedKeys.v20749, maskMove345), (EN.Certificate.SharedKeys.v21470,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 278), mark38, mark278, template102, [
       (EN.Certificate.SharedKeys.v20744, maskMove345), (EN.Certificate.SharedKeys.v21466,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 279), mark38, mark279, template102, [
       (EN.Certificate.SharedKeys.v20738, maskMove345), (EN.Certificate.SharedKeys.v21461,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 281), mark38, mark281, template102, [
       (EN.Certificate.SharedKeys.v20731, maskMove345), (EN.Certificate.SharedKeys.v21454,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 282), mark38, mark282, template102, [
       (EN.Certificate.SharedKeys.v20754, maskMove345), (EN.Certificate.SharedKeys.v21474,
       maskMove704)]⟩,
     ⟨(blockIndex 38), (blockIndex 284), mark38, mark284, template103, [
       (EN.Certificate.SharedKeys.v20782, maskMove346), (EN.Certificate.SharedKeys.v21500,
       maskMove705)]⟩,
     ⟨(blockIndex 38), (blockIndex 285), mark38, mark285, template103, [
       (EN.Certificate.SharedKeys.v20799, maskMove346), (EN.Certificate.SharedKeys.v21517,
       maskMove705)]⟩,
     ⟨(blockIndex 38), (blockIndex 286), mark38, mark286, template103, [
       (EN.Certificate.SharedKeys.v20793, maskMove346), (EN.Certificate.SharedKeys.v21511,
       maskMove705)]⟩,
     ⟨(blockIndex 38), (blockIndex 288), mark38, mark288, template103, [
       (EN.Certificate.SharedKeys.v20786, maskMove346), (EN.Certificate.SharedKeys.v21504,
       maskMove705)]⟩,
     ⟨(blockIndex 38), (blockIndex 289), mark38, mark289, template103, [
       (EN.Certificate.SharedKeys.v20801, maskMove346), (EN.Certificate.SharedKeys.v21518,
       maskMove705)]⟩,
     ⟨(blockIndex 38), (blockIndex 290), mark38, mark290, template103, [
       (EN.Certificate.SharedKeys.v20796, maskMove347), (EN.Certificate.SharedKeys.v21514,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 292), mark38, mark292, template103, [
       (EN.Certificate.SharedKeys.v20789, maskMove347), (EN.Certificate.SharedKeys.v21507,
       maskMove706)]⟩,
     ⟨(blockIndex 38), (blockIndex 293), mark38, mark293, template103, [
       (EN.Certificate.SharedKeys.v20803, maskMove346), (EN.Certificate.SharedKeys.v21519,
       maskMove705)]⟩,
     ⟨(blockIndex 38), (blockIndex 295), mark38, mark295, template90, [
       (EN.Certificate.SharedKeys.v21400, maskMove380), (EN.Certificate.SharedKeys.v21527,
       maskMove738)]⟩,
     ⟨(blockIndex 38), (blockIndex 296), mark38, mark296, template90, [
       (EN.Certificate.SharedKeys.v21403, maskMove380), (EN.Certificate.SharedKeys.v21529,
       maskMove738)]⟩] (by checked_rfl)

end Representatives1504

end EN.Certificate.ReplayFlagActions.Block334
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock334.B0003 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1536


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 297), mark38, mark297, template90, [
      (EN.Certificate.SharedKeys.v21404, maskMove380), (EN.Certificate.SharedKeys.v21530,
      maskMove738)]⟩,
     ⟨(blockIndex 38), (blockIndex 299), mark38, mark299, template90, [
       (EN.Certificate.SharedKeys.v21406, maskMove380), (EN.Certificate.SharedKeys.v21531,
       maskMove738)]⟩,
     ⟨(blockIndex 38), (blockIndex 300), mark38, mark300, template90, [
       (EN.Certificate.SharedKeys.v21407, maskMove380), (EN.Certificate.SharedKeys.v21532,
       maskMove738)]⟩,
     ⟨(blockIndex 38), (blockIndex 302), mark38, mark302, template90, [
       (EN.Certificate.SharedKeys.v21409, maskMove380), (EN.Certificate.SharedKeys.v21533,
       maskMove738)]⟩,
     ⟨(blockIndex 38), (blockIndex 303), mark38, mark303, template90, [
       (EN.Certificate.SharedKeys.v21410, maskMove380), (EN.Certificate.SharedKeys.v21534,
       maskMove738)]⟩,
     ⟨(blockIndex 38), (blockIndex 305), mark38, mark305, template91, [
       (EN.Certificate.SharedKeys.v21445, maskMove382), (EN.Certificate.SharedKeys.v21539,
       maskMove741)]⟩,
     ⟨(blockIndex 38), (blockIndex 306), mark38, mark306, template91, [
       (EN.Certificate.SharedKeys.v21456, maskMove382), (EN.Certificate.SharedKeys.v21542,
       maskMove741)]⟩,
     ⟨(blockIndex 38), (blockIndex 307), mark38, mark307, template91, [
       (EN.Certificate.SharedKeys.v21457, maskMove382), (EN.Certificate.SharedKeys.v21543,
       maskMove741)]⟩,
     ⟨(blockIndex 38), (blockIndex 309), mark38, mark309, template91, [
       (EN.Certificate.SharedKeys.v21451, maskMove382), (EN.Certificate.SharedKeys.v21539,
       maskMove744)]⟩,
     ⟨(blockIndex 38), (blockIndex 310), mark38, mark310, template91, [
       (EN.Certificate.SharedKeys.v21459, maskMove382), (EN.Certificate.SharedKeys.v21544,
       maskMove741)]⟩,
     ⟨(blockIndex 38), (blockIndex 311), mark38, mark311, template91, [
       (EN.Certificate.SharedKeys.v21460, maskMove382), (EN.Certificate.SharedKeys.v21545,
       maskMove741)]⟩,
     ⟨(blockIndex 38), (blockIndex 313), mark38, mark313, template91, [
       (EN.Certificate.SharedKeys.v21462, maskMove382), (EN.Certificate.SharedKeys.v21544,
       maskMove744)]⟩,
     ⟨(blockIndex 38), (blockIndex 314), mark38, mark314, template91, [
       (EN.Certificate.SharedKeys.v21463, maskMove382), (EN.Certificate.SharedKeys.v21545,
       maskMove744)]⟩,
     ⟨(blockIndex 38), (blockIndex 316), mark38, mark316, template104, [
       (EN.Certificate.SharedKeys.v21447, maskMove388), (EN.Certificate.SharedKeys.v21540,
       maskMove754)]⟩,
     ⟨(blockIndex 38), (blockIndex 317), mark38, mark317, template104, [
       (EN.Certificate.SharedKeys.v21468, maskMove388), (EN.Certificate.SharedKeys.v21546,
       maskMove754)]⟩,
     ⟨(blockIndex 38), (blockIndex 318), mark38, mark318, template104, [
       (EN.Certificate.SharedKeys.v21469, maskMove388), (EN.Certificate.SharedKeys.v21547,
       maskMove754)]⟩,
     ⟨(blockIndex 38), (blockIndex 320), mark38, mark320, template104, [
       (EN.Certificate.SharedKeys.v21459, maskMove388), (EN.Certificate.SharedKeys.v21544,
       maskMove754)]⟩,
     ⟨(blockIndex 38), (blockIndex 321), mark38, mark321, template104, [
       (EN.Certificate.SharedKeys.v21460, maskMove389), (EN.Certificate.SharedKeys.v21545,
       maskMove756)]⟩,
     ⟨(blockIndex 38), (blockIndex 323), mark38, mark323, template104, [
       (EN.Certificate.SharedKeys.v21453, maskMove388), (EN.Certificate.SharedKeys.v21541,
       maskMove758)]⟩,
     ⟨(blockIndex 38), (blockIndex 324), mark38, mark324, template104, [
       (EN.Certificate.SharedKeys.v21471, maskMove388), (EN.Certificate.SharedKeys.v21548,
       maskMove754)]⟩,
     ⟨(blockIndex 38), (blockIndex 325), mark38, mark325, template104, [
       (EN.Certificate.SharedKeys.v21472, maskMove388), (EN.Certificate.SharedKeys.v21549,
       maskMove754)]⟩,
     ⟨(blockIndex 38), (blockIndex 327), mark38, mark327, template92, [
       (EN.Certificate.SharedKeys.v21499, maskMove390), (EN.Certificate.SharedKeys.v21552,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 328), mark38, mark328, template92, [
       (EN.Certificate.SharedKeys.v21509, maskMove390), (EN.Certificate.SharedKeys.v21554,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 329), mark38, mark329, template92, [
       (EN.Certificate.SharedKeys.v21510, maskMove390), (EN.Certificate.SharedKeys.v21555,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 331), mark38, mark331, template92, [
       (EN.Certificate.SharedKeys.v21503, maskMove390), (EN.Certificate.SharedKeys.v21552,
       maskMove763)]⟩,
     ⟨(blockIndex 38), (blockIndex 332), mark38, mark332, template92, [
       (EN.Certificate.SharedKeys.v21512, maskMove390), (EN.Certificate.SharedKeys.v21556,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 333), mark38, mark333, template92, [
       (EN.Certificate.SharedKeys.v21513, maskMove390), (EN.Certificate.SharedKeys.v21557,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 335), mark38, mark335, template92, [
       (EN.Certificate.SharedKeys.v21506, maskMove391), (EN.Certificate.SharedKeys.v21553,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 336), mark38, mark336, template92, [
       (EN.Certificate.SharedKeys.v21515, maskMove390), (EN.Certificate.SharedKeys.v21556,
       maskMove763)]⟩,
     ⟨(blockIndex 38), (blockIndex 337), mark38, mark337, template92, [
       (EN.Certificate.SharedKeys.v21516, maskMove390), (EN.Certificate.SharedKeys.v21557,
       maskMove763)]⟩,
     ⟨(blockIndex 41), (blockIndex 41), mark41, mark41, template82, [
       (EN.Certificate.SharedKeys.v16137, maskMove144), (EN.Certificate.SharedKeys.v17641,
       maskMove516)]⟩,
     ⟨(blockIndex 41), (blockIndex 45), mark41, mark45, template82, [
       (EN.Certificate.SharedKeys.v16139, maskMove143), (EN.Certificate.SharedKeys.v17644,
       maskMove516)]⟩] (by checked_rfl)

end Representatives1536

namespace Representatives1568


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 46), mark41, mark46, template83, [
      (EN.Certificate.SharedKeys.v04470, maskMove27)]⟩,
     ⟨(blockIndex 41), (blockIndex 47), mark41, mark47, template84, [
       (EN.Certificate.SharedKeys.v17529, maskMove149), (EN.Certificate.SharedKeys.v20672,
       maskMove522)]⟩,
     ⟨(blockIndex 41), (blockIndex 48), mark41, mark48, template83, [
       (EN.Certificate.SharedKeys.v04481, maskMove25)]⟩,
     ⟨(blockIndex 41), (blockIndex 49), mark41, mark49, template84, [
       (EN.Certificate.SharedKeys.v17532, maskMove149), (EN.Certificate.SharedKeys.v20676,
       maskMove521)]⟩,
     ⟨(blockIndex 41), (blockIndex 50), mark41, mark50, template83, [
       (EN.Certificate.SharedKeys.v04480, maskMove27)]⟩,
     ⟨(blockIndex 41), (blockIndex 51), mark41, mark51, template84, [
       (EN.Certificate.SharedKeys.v17537, maskMove148), (EN.Certificate.SharedKeys.v20677,
       maskMove522)]⟩,
     ⟨(blockIndex 41), (blockIndex 54), mark41, mark54, template83, [
       (EN.Certificate.SharedKeys.v04490, maskMove25)]⟩,
     ⟨(blockIndex 41), (blockIndex 55), mark41, mark55, template84, [
       (EN.Certificate.SharedKeys.v17534, maskMove150), (EN.Certificate.SharedKeys.v20679,
       maskMove522)]⟩,
     ⟨(blockIndex 41), (blockIndex 56), mark41, mark56, template83, [
       (EN.Certificate.SharedKeys.v04489, maskMove27)]⟩,
     ⟨(blockIndex 41), (blockIndex 57), mark41, mark57, template84, [
       (EN.Certificate.SharedKeys.v17539, maskMove149), (EN.Certificate.SharedKeys.v20680,
       maskMove522)]⟩,
     ⟨(blockIndex 41), (blockIndex 60), mark41, mark60, template84, [
       (EN.Certificate.SharedKeys.v17540, maskMove149), (EN.Certificate.SharedKeys.v20682,
       maskMove522)]⟩,
     ⟨(blockIndex 41), (blockIndex 61), mark41, mark61, template85, [
       (EN.Certificate.SharedKeys.v17595, maskMove153), (EN.Certificate.SharedKeys.v20722,
       maskMove524)]⟩,
     ⟨(blockIndex 41), (blockIndex 62), mark41, mark62, template85, [
       (EN.Certificate.SharedKeys.v17601, maskMove153), (EN.Certificate.SharedKeys.v20734,
       maskMove523)]⟩,
     ⟨(blockIndex 41), (blockIndex 63), mark41, mark63, template85, [
       (EN.Certificate.SharedKeys.v17611, maskMove152), (EN.Certificate.SharedKeys.v20735,
       maskMove524)]⟩,
     ⟨(blockIndex 41), (blockIndex 65), mark41, mark65, template85, [
       (EN.Certificate.SharedKeys.v17606, maskMove153), (EN.Certificate.SharedKeys.v20728,
       maskMove524)]⟩,
     ⟨(blockIndex 41), (blockIndex 66), mark41, mark66, template85, [
       (EN.Certificate.SharedKeys.v17612, maskMove153), (EN.Certificate.SharedKeys.v20737,
       maskMove524)]⟩,
     ⟨(blockIndex 41), (blockIndex 67), mark41, mark67, template85, [
       (EN.Certificate.SharedKeys.v17614, maskMove153), (EN.Certificate.SharedKeys.v20738,
       maskMove524)]⟩,
     ⟨(blockIndex 41), (blockIndex 69), mark41, mark69, template85, [
       (EN.Certificate.SharedKeys.v17615, maskMove153), (EN.Certificate.SharedKeys.v20740,
       maskMove524)]⟩,
     ⟨(blockIndex 41), (blockIndex 70), mark41, mark70, template93, [
       (EN.Certificate.SharedKeys.v17597, maskMove159), (EN.Certificate.SharedKeys.v20724,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 71), mark41, mark71, template93, [
       (EN.Certificate.SharedKeys.v17617, maskMove159), (EN.Certificate.SharedKeys.v20748,
       maskMove527)]⟩,
     ⟨(blockIndex 41), (blockIndex 72), mark41, mark72, template93, [
       (EN.Certificate.SharedKeys.v17620, maskMove158), (EN.Certificate.SharedKeys.v20749,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 74), mark41, mark74, template93, [
       (EN.Certificate.SharedKeys.v17603, maskMove159), (EN.Certificate.SharedKeys.v20737,
       maskMove527)]⟩,
     ⟨(blockIndex 41), (blockIndex 75), mark41, mark75, template93, [
       (EN.Certificate.SharedKeys.v17614, maskMove158), (EN.Certificate.SharedKeys.v20743,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 77), mark41, mark77, template93, [
       (EN.Certificate.SharedKeys.v17608, maskMove159), (EN.Certificate.SharedKeys.v20730,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 78), mark41, mark78, template93, [
       (EN.Certificate.SharedKeys.v17621, maskMove159), (EN.Certificate.SharedKeys.v20751,
       maskMove528)]⟩,
     ⟨(blockIndex 41), (blockIndex 79), mark41, mark79, template86, [
       (EN.Certificate.SharedKeys.v17638, maskMove162), (EN.Certificate.SharedKeys.v20781,
       maskMove530)]⟩,
     ⟨(blockIndex 41), (blockIndex 80), mark41, mark80, template86, [
       (EN.Certificate.SharedKeys.v17642, maskMove162), (EN.Certificate.SharedKeys.v20792,
       maskMove529)]⟩,
     ⟨(blockIndex 41), (blockIndex 81), mark41, mark81, template86, [
       (EN.Certificate.SharedKeys.v17648, maskMove161), (EN.Certificate.SharedKeys.v20793,
       maskMove530)]⟩,
     ⟨(blockIndex 41), (blockIndex 83), mark41, mark83, template86, [
       (EN.Certificate.SharedKeys.v17642, maskMove164), (EN.Certificate.SharedKeys.v20785,
       maskMove530)]⟩,
     ⟨(blockIndex 41), (blockIndex 84), mark41, mark84, template86, [
       (EN.Certificate.SharedKeys.v17645, maskMove165), (EN.Certificate.SharedKeys.v20795,
       maskMove530)]⟩,
     ⟨(blockIndex 41), (blockIndex 85), mark41, mark85, template86, [
       (EN.Certificate.SharedKeys.v17650, maskMove162), (EN.Certificate.SharedKeys.v20796,
       maskMove530)]⟩,
     ⟨(blockIndex 41), (blockIndex 87), mark41, mark87, template86, [
       (EN.Certificate.SharedKeys.v17645, maskMove166), (EN.Certificate.SharedKeys.v20788,
       maskMove532)]⟩] (by checked_rfl)

end Representatives1568

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1600


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 88), mark41, mark88, template86, [
      (EN.Certificate.SharedKeys.v17651, maskMove162), (EN.Certificate.SharedKeys.v20798,
      maskMove530)]⟩,
     ⟨(blockIndex 41), (blockIndex 132), mark41, mark132, template87, [
       (EN.Certificate.SharedKeys.v20673, maskMove230), (EN.Certificate.SharedKeys.v21400,
       maskMove593)]⟩,
     ⟨(blockIndex 41), (blockIndex 133), mark41, mark133, template87, [
       (EN.Certificate.SharedKeys.v20677, maskMove230), (EN.Certificate.SharedKeys.v21404,
       maskMove592)]⟩,
     ⟨(blockIndex 41), (blockIndex 135), mark41, mark135, template87, [
       (EN.Certificate.SharedKeys.v20684, maskMove229), (EN.Certificate.SharedKeys.v21405,
       maskMove593)]⟩,
     ⟨(blockIndex 41), (blockIndex 136), mark41, mark136, template87, [
       (EN.Certificate.SharedKeys.v20680, maskMove231), (EN.Certificate.SharedKeys.v21407,
       maskMove593)]⟩,
     ⟨(blockIndex 41), (blockIndex 138), mark41, mark138, template87, [
       (EN.Certificate.SharedKeys.v20686, maskMove230), (EN.Certificate.SharedKeys.v21408,
       maskMove593)]⟩,
     ⟨(blockIndex 41), (blockIndex 139), mark41, mark139, template87, [
       (EN.Certificate.SharedKeys.v20687, maskMove230), (EN.Certificate.SharedKeys.v21410,
       maskMove593)]⟩,
     ⟨(blockIndex 41), (blockIndex 141), mark41, mark141, template88, [
       (EN.Certificate.SharedKeys.v20723, maskMove233), (EN.Certificate.SharedKeys.v21445,
       maskMove596)]⟩,
     ⟨(blockIndex 41), (blockIndex 142), mark41, mark142, template88, [
       (EN.Certificate.SharedKeys.v20735, maskMove233), (EN.Certificate.SharedKeys.v21457,
       maskMove595)]⟩,
     ⟨(blockIndex 41), (blockIndex 144), mark41, mark144, template88, [
       (EN.Certificate.SharedKeys.v20742, maskMove232), (EN.Certificate.SharedKeys.v21458,
       maskMove596)]⟩,
     ⟨(blockIndex 41), (blockIndex 145), mark41, mark145, template88, [
       (EN.Certificate.SharedKeys.v20729, maskMove233), (EN.Certificate.SharedKeys.v21451,
       maskMove596)]⟩,
     ⟨(blockIndex 41), (blockIndex 146), mark41, mark146, template88, [
       (EN.Certificate.SharedKeys.v20743, maskMove233), (EN.Certificate.SharedKeys.v21460,
       maskMove596)]⟩,
     ⟨(blockIndex 41), (blockIndex 148), mark41, mark148, template88, [
       (EN.Certificate.SharedKeys.v20745, maskMove233), (EN.Certificate.SharedKeys.v21461,
       maskMove596)]⟩,
     ⟨(blockIndex 41), (blockIndex 149), mark41, mark149, template88, [
       (EN.Certificate.SharedKeys.v20746, maskMove233), (EN.Certificate.SharedKeys.v21463,
       maskMove596)]⟩,
     ⟨(blockIndex 41), (blockIndex 151), mark41, mark151, template99, [
       (EN.Certificate.SharedKeys.v20725, maskMove239), (EN.Certificate.SharedKeys.v21447,
       maskMove605)]⟩,
     ⟨(blockIndex 41), (blockIndex 152), mark41, mark152, template99, [
       (EN.Certificate.SharedKeys.v20749, maskMove239), (EN.Certificate.SharedKeys.v21469,
       maskMove603)]⟩,
     ⟨(blockIndex 41), (blockIndex 154), mark41, mark154, template99, [
       (EN.Certificate.SharedKeys.v20753, maskMove238), (EN.Certificate.SharedKeys.v21470,
       maskMove605)]⟩,
     ⟨(blockIndex 41), (blockIndex 155), mark41, mark155, template99, [
       (EN.Certificate.SharedKeys.v20738, maskMove239), (EN.Certificate.SharedKeys.v21460,
       maskMove603)]⟩,
     ⟨(blockIndex 41), (blockIndex 157), mark41, mark157, template99, [
       (EN.Certificate.SharedKeys.v20745, maskMove238), (EN.Certificate.SharedKeys.v21465,
       maskMove605)]⟩,
     ⟨(blockIndex 41), (blockIndex 158), mark41, mark158, template99, [
       (EN.Certificate.SharedKeys.v20731, maskMove239), (EN.Certificate.SharedKeys.v21453,
       maskMove605)]⟩,
     ⟨(blockIndex 41), (blockIndex 159), mark41, mark159, template99, [
       (EN.Certificate.SharedKeys.v20754, maskMove239), (EN.Certificate.SharedKeys.v21472,
       maskMove605)]⟩,
     ⟨(blockIndex 41), (blockIndex 161), mark41, mark161, template89, [
       (EN.Certificate.SharedKeys.v20782, maskMove242), (EN.Certificate.SharedKeys.v21499,
       maskMove608)]⟩,
     ⟨(blockIndex 41), (blockIndex 162), mark41, mark162, template89, [
       (EN.Certificate.SharedKeys.v20793, maskMove242), (EN.Certificate.SharedKeys.v21510,
       maskMove607)]⟩,
     ⟨(blockIndex 41), (blockIndex 164), mark41, mark164, template89, [
       (EN.Certificate.SharedKeys.v20800, maskMove241), (EN.Certificate.SharedKeys.v21511,
       maskMove608)]⟩,
     ⟨(blockIndex 41), (blockIndex 165), mark41, mark165, template89, [
       (EN.Certificate.SharedKeys.v20786, maskMove242), (EN.Certificate.SharedKeys.v21503,
       maskMove608)]⟩,
     ⟨(blockIndex 41), (blockIndex 166), mark41, mark166, template89, [
       (EN.Certificate.SharedKeys.v20796, maskMove244), (EN.Certificate.SharedKeys.v21513,
       maskMove608)]⟩,
     ⟨(blockIndex 41), (blockIndex 168), mark41, mark168, template89, [
       (EN.Certificate.SharedKeys.v20802, maskMove242), (EN.Certificate.SharedKeys.v21514,
       maskMove608)]⟩,
     ⟨(blockIndex 41), (blockIndex 169), mark41, mark169, template89, [
       (EN.Certificate.SharedKeys.v20789, maskMove244), (EN.Certificate.SharedKeys.v21506,
       maskMove610)]⟩,
     ⟨(blockIndex 41), (blockIndex 170), mark41, mark170, template89, [
       (EN.Certificate.SharedKeys.v20803, maskMove242), (EN.Certificate.SharedKeys.v21516,
       maskMove608)]⟩,
     ⟨(blockIndex 41), (blockIndex 295), mark41, mark295, template90, [
       (EN.Certificate.SharedKeys.v21401, maskMove380), (EN.Certificate.SharedKeys.v21527,
       maskMove740)]⟩,
     ⟨(blockIndex 41), (blockIndex 296), mark41, mark296, template90, [
       (EN.Certificate.SharedKeys.v21405, maskMove380), (EN.Certificate.SharedKeys.v21530,
       maskMove739)]⟩,
     ⟨(blockIndex 41), (blockIndex 299), mark41, mark299, template90, [
       (EN.Certificate.SharedKeys.v21408, maskMove381), (EN.Certificate.SharedKeys.v21532,
       maskMove740)]⟩] (by checked_rfl)

end Representatives1600

namespace Representatives1632


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 302), mark41, mark302, template90, [
      (EN.Certificate.SharedKeys.v21413, maskMove380), (EN.Certificate.SharedKeys.v21534,
      maskMove740)]⟩,
     ⟨(blockIndex 41), (blockIndex 305), mark41, mark305, template91, [
       (EN.Certificate.SharedKeys.v21446, maskMove382), (EN.Certificate.SharedKeys.v21539,
       maskMove743)]⟩,
     ⟨(blockIndex 41), (blockIndex 306), mark41, mark306, template91, [
       (EN.Certificate.SharedKeys.v21458, maskMove382), (EN.Certificate.SharedKeys.v21543,
       maskMove742)]⟩,
     ⟨(blockIndex 41), (blockIndex 309), mark41, mark309, template91, [
       (EN.Certificate.SharedKeys.v21452, maskMove382), (EN.Certificate.SharedKeys.v21539,
       maskMove745)]⟩,
     ⟨(blockIndex 41), (blockIndex 310), mark41, mark310, template91, [
       (EN.Certificate.SharedKeys.v21465, maskMove382), (EN.Certificate.SharedKeys.v21545,
       maskMove743)]⟩,
     ⟨(blockIndex 41), (blockIndex 313), mark41, mark313, template91, [
       (EN.Certificate.SharedKeys.v21467, maskMove382), (EN.Certificate.SharedKeys.v21545,
       maskMove745)]⟩,
     ⟨(blockIndex 41), (blockIndex 316), mark41, mark316, template104, [
       (EN.Certificate.SharedKeys.v21448, maskMove388), (EN.Certificate.SharedKeys.v21540,
       maskMove757)]⟩,
     ⟨(blockIndex 41), (blockIndex 317), mark41, mark317, template104, [
       (EN.Certificate.SharedKeys.v21470, maskMove388), (EN.Certificate.SharedKeys.v21547,
       maskMove755)]⟩,
     ⟨(blockIndex 41), (blockIndex 320), mark41, mark320, template104, [
       (EN.Certificate.SharedKeys.v21461, maskMove388), (EN.Certificate.SharedKeys.v21545,
       maskMove755)]⟩,
     ⟨(blockIndex 41), (blockIndex 323), mark41, mark323, template104, [
       (EN.Certificate.SharedKeys.v21454, maskMove388), (EN.Certificate.SharedKeys.v21541,
       maskMove759)]⟩,
     ⟨(blockIndex 41), (blockIndex 324), mark41, mark324, template104, [
       (EN.Certificate.SharedKeys.v21474, maskMove388), (EN.Certificate.SharedKeys.v21549,
       maskMove757)]⟩,
     ⟨(blockIndex 41), (blockIndex 327), mark41, mark327, template92, [
       (EN.Certificate.SharedKeys.v21500, maskMove390), (EN.Certificate.SharedKeys.v21552,
       maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 328), mark41, mark328, template92, [
       (EN.Certificate.SharedKeys.v21511, maskMove390), (EN.Certificate.SharedKeys.v21555,
       maskMove761)]⟩,
     ⟨(blockIndex 41), (blockIndex 331), mark41, mark331, template92, [
       (EN.Certificate.SharedKeys.v21504, maskMove390), (EN.Certificate.SharedKeys.v21552,
       maskMove764)]⟩,
     ⟨(blockIndex 41), (blockIndex 332), mark41, mark332, template92, [
       (EN.Certificate.SharedKeys.v21514, maskMove391), (EN.Certificate.SharedKeys.v21557,
       maskMove762)]⟩,
     ⟨(blockIndex 41), (blockIndex 335), mark41, mark335, template92, [
       (EN.Certificate.SharedKeys.v21507, maskMove391), (EN.Certificate.SharedKeys.v21553,
       maskMove766)]⟩,
     ⟨(blockIndex 41), (blockIndex 336), mark41, mark336, template92, [
       (EN.Certificate.SharedKeys.v21519, maskMove390), (EN.Certificate.SharedKeys.v21557,
       maskMove764)]⟩,
     ⟨(blockIndex 46), (blockIndex 46), mark46, mark46, template105, [
       (EN.Certificate.SharedKeys.v01753, maskMove5)]⟩,
     ⟨(blockIndex 46), (blockIndex 47), mark46, mark47, template106, [
       (EN.Certificate.SharedKeys.v07477, maskMove32)]⟩,
     ⟨(blockIndex 46), (blockIndex 48), mark46, mark48, template105, [
       (EN.Certificate.SharedKeys.v01765, maskMove0)]⟩,
     ⟨(blockIndex 46), (blockIndex 49), mark46, mark49, template106, [
       (EN.Certificate.SharedKeys.v07482, maskMove32)]⟩,
     ⟨(blockIndex 46), (blockIndex 50), mark46, mark50, template105, [
       (EN.Certificate.SharedKeys.v01761, maskMove4)]⟩,
     ⟨(blockIndex 46), (blockIndex 51), mark46, mark51, template106, [
       (EN.Certificate.SharedKeys.v07489, maskMove32)]⟩,
     ⟨(blockIndex 46), (blockIndex 60), mark46, mark60, template106, [
       (EN.Certificate.SharedKeys.v07495, maskMove32)]⟩,
     ⟨(blockIndex 46), (blockIndex 61), mark46, mark61, template107, [
       (EN.Certificate.SharedKeys.v07870, maskMove35)]⟩,
     ⟨(blockIndex 46), (blockIndex 62), mark46, mark62, template107, [
       (EN.Certificate.SharedKeys.v07876, maskMove35)]⟩,
     ⟨(blockIndex 46), (blockIndex 63), mark46, mark63, template107, [
       (EN.Certificate.SharedKeys.v07889, maskMove35)]⟩,
     ⟨(blockIndex 46), (blockIndex 65), mark46, mark65, template107, [
       (EN.Certificate.SharedKeys.v07882, maskMove35)]⟩,
     ⟨(blockIndex 46), (blockIndex 66), mark46, mark66, template107, [
       (EN.Certificate.SharedKeys.v07895, maskMove35)]⟩,
     ⟨(blockIndex 46), (blockIndex 67), mark46, mark67, template107, [
       (EN.Certificate.SharedKeys.v07902, maskMove35)]⟩,
     ⟨(blockIndex 46), (blockIndex 69), mark46, mark69, template107, [
       (EN.Certificate.SharedKeys.v07908, maskMove35)]⟩,
     ⟨(blockIndex 46), (blockIndex 79), mark46, mark79, template108, [
       (EN.Certificate.SharedKeys.v08139, maskMove39)]⟩] (by checked_rfl)

end Representatives1632

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1664


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 80), mark46, mark80, template108, [
      (EN.Certificate.SharedKeys.v08144, maskMove38)]⟩,
     ⟨(blockIndex 46), (blockIndex 81), mark46, mark81, template108, [
       (EN.Certificate.SharedKeys.v08150, maskMove39)]⟩,
     ⟨(blockIndex 46), (blockIndex 83), mark46, mark83, template108, [
       (EN.Certificate.SharedKeys.v08143, maskMove39)]⟩,
     ⟨(blockIndex 46), (blockIndex 88), mark46, mark88, template108, [
       (EN.Certificate.SharedKeys.v08155, maskMove39)]⟩,
     ⟨(blockIndex 46), (blockIndex 89), mark46, mark89, template109, [
       (EN.Certificate.SharedKeys.v01754, maskMove3)]⟩,
     ⟨(blockIndex 46), (blockIndex 90), mark46, mark90, template110, [
       (EN.Certificate.SharedKeys.v07475, maskMove43)]⟩,
     ⟨(blockIndex 46), (blockIndex 91), mark46, mark91, template109, [
       (EN.Certificate.SharedKeys.v01764, maskMove1)]⟩,
     ⟨(blockIndex 46), (blockIndex 92), mark46, mark92, template110, [
       (EN.Certificate.SharedKeys.v07487, maskMove42)]⟩,
     ⟨(blockIndex 46), (blockIndex 93), mark46, mark93, template109, [
       (EN.Certificate.SharedKeys.v01764, maskMove4)]⟩,
     ⟨(blockIndex 46), (blockIndex 94), mark46, mark94, template110, [
       (EN.Certificate.SharedKeys.v07480, maskMove43)]⟩,
     ⟨(blockIndex 46), (blockIndex 95), mark46, mark95, template109, [
       (EN.Certificate.SharedKeys.v01762, maskMove3)]⟩,
     ⟨(blockIndex 46), (blockIndex 96), mark46, mark96, template110, [
       (EN.Certificate.SharedKeys.v07486, maskMove43)]⟩,
     ⟨(blockIndex 46), (blockIndex 103), mark46, mark103, template110, [
       (EN.Certificate.SharedKeys.v07493, maskMove43)]⟩,
     ⟨(blockIndex 46), (blockIndex 104), mark46, mark104, template111, [
       (EN.Certificate.SharedKeys.v07868, maskMove47)]⟩,
     ⟨(blockIndex 46), (blockIndex 105), mark46, mark105, template111, [
       (EN.Certificate.SharedKeys.v07887, maskMove46)]⟩,
     ⟨(blockIndex 46), (blockIndex 106), mark46, mark106, template111, [
       (EN.Certificate.SharedKeys.v07874, maskMove47)]⟩,
     ⟨(blockIndex 46), (blockIndex 107), mark46, mark107, template111, [
       (EN.Certificate.SharedKeys.v07886, maskMove47)]⟩,
     ⟨(blockIndex 46), (blockIndex 108), mark46, mark108, template111, [
       (EN.Certificate.SharedKeys.v07880, maskMove47)]⟩,
     ⟨(blockIndex 46), (blockIndex 109), mark46, mark109, template111, [
       (EN.Certificate.SharedKeys.v07900, maskMove46)]⟩,
     ⟨(blockIndex 46), (blockIndex 110), mark46, mark110, template111, [
       (EN.Certificate.SharedKeys.v07893, maskMove47)]⟩,
     ⟨(blockIndex 46), (blockIndex 111), mark46, mark111, template111, [
       (EN.Certificate.SharedKeys.v07899, maskMove47)]⟩,
     ⟨(blockIndex 46), (blockIndex 112), mark46, mark112, template111, [
       (EN.Certificate.SharedKeys.v07906, maskMove47)]⟩,
     ⟨(blockIndex 46), (blockIndex 122), mark46, mark122, template112, [
       (EN.Certificate.SharedKeys.v08138, maskMove52)]⟩,
     ⟨(blockIndex 46), (blockIndex 123), mark46, mark123, template112, [
       (EN.Certificate.SharedKeys.v08149, maskMove50)]⟩,
     ⟨(blockIndex 46), (blockIndex 124), mark46, mark124, template112, [
       (EN.Certificate.SharedKeys.v08142, maskMove52)]⟩,
     ⟨(blockIndex 46), (blockIndex 125), mark46, mark125, template112, [
       (EN.Certificate.SharedKeys.v08148, maskMove52)]⟩,
     ⟨(blockIndex 46), (blockIndex 126), mark46, mark126, template112, [
       (EN.Certificate.SharedKeys.v08142, maskMove53)]⟩,
     ⟨(blockIndex 46), (blockIndex 131), mark46, mark131, template112, [
       (EN.Certificate.SharedKeys.v08154, maskMove52)]⟩,
     ⟨(blockIndex 46), (blockIndex 132), mark46, mark132, template113, [
       (EN.Certificate.SharedKeys.v10973, maskMove58)]⟩,
     ⟨(blockIndex 46), (blockIndex 133), mark46, mark133, template113, [
       (EN.Certificate.SharedKeys.v10979, maskMove57)]⟩,
     ⟨(blockIndex 46), (blockIndex 134), mark46, mark134, template113, [
       (EN.Certificate.SharedKeys.v10978, maskMove58)]⟩,
     ⟨(blockIndex 46), (blockIndex 135), mark46, mark135, template113, [
       (EN.Certificate.SharedKeys.v10985, maskMove58)]⟩] (by checked_rfl)

end Representatives1664

namespace Representatives1696


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 139), mark46, mark139, template113, [
      (EN.Certificate.SharedKeys.v10992, maskMove57)]⟩,
     ⟨(blockIndex 46), (blockIndex 140), mark46, mark140, template113, [
       (EN.Certificate.SharedKeys.v10991, maskMove58)]⟩,
     ⟨(blockIndex 46), (blockIndex 141), mark46, mark141, template114, [
       (EN.Certificate.SharedKeys.v11258, maskMove62)]⟩,
     ⟨(blockIndex 46), (blockIndex 142), mark46, mark142, template114, [
       (EN.Certificate.SharedKeys.v11271, maskMove61)]⟩,
     ⟨(blockIndex 46), (blockIndex 143), mark46, mark143, template114, [
       (EN.Certificate.SharedKeys.v11270, maskMove62)]⟩,
     ⟨(blockIndex 46), (blockIndex 144), mark46, mark144, template114, [
       (EN.Certificate.SharedKeys.v11277, maskMove62)]⟩,
     ⟨(blockIndex 46), (blockIndex 145), mark46, mark145, template114, [
       (EN.Certificate.SharedKeys.v11264, maskMove62)]⟩,
     ⟨(blockIndex 46), (blockIndex 146), mark46, mark146, template114, [
       (EN.Certificate.SharedKeys.v11284, maskMove61)]⟩,
     ⟨(blockIndex 46), (blockIndex 147), mark46, mark147, template114, [
       (EN.Certificate.SharedKeys.v11283, maskMove62)]⟩,
     ⟨(blockIndex 46), (blockIndex 148), mark46, mark148, template114, [
       (EN.Certificate.SharedKeys.v11290, maskMove62)]⟩,
     ⟨(blockIndex 46), (blockIndex 149), mark46, mark149, template114, [
       (EN.Certificate.SharedKeys.v11297, maskMove61)]⟩,
     ⟨(blockIndex 46), (blockIndex 150), mark46, mark150, template114, [
       (EN.Certificate.SharedKeys.v11296, maskMove62)]⟩,
     ⟨(blockIndex 46), (blockIndex 161), mark46, mark161, template115, [
       (EN.Certificate.SharedKeys.v11608, maskMove66)]⟩,
     ⟨(blockIndex 46), (blockIndex 162), mark46, mark162, template115, [
       (EN.Certificate.SharedKeys.v11620, maskMove65)]⟩,
     ⟨(blockIndex 46), (blockIndex 163), mark46, mark163, template115, [
       (EN.Certificate.SharedKeys.v11619, maskMove66)]⟩,
     ⟨(blockIndex 46), (blockIndex 164), mark46, mark164, template115, [
       (EN.Certificate.SharedKeys.v11626, maskMove66)]⟩,
     ⟨(blockIndex 46), (blockIndex 165), mark46, mark165, template115, [
       (EN.Certificate.SharedKeys.v11613, maskMove66)]⟩,
     ⟨(blockIndex 46), (blockIndex 170), mark46, mark170, template115, [
       (EN.Certificate.SharedKeys.v11633, maskMove65)]⟩,
     ⟨(blockIndex 46), (blockIndex 171), mark46, mark171, template115, [
       (EN.Certificate.SharedKeys.v11632, maskMove66)]⟩,
     ⟨(blockIndex 46), (blockIndex 255), mark46, mark255, template116, [
       (EN.Certificate.SharedKeys.v10972, maskMove89)]⟩,
     ⟨(blockIndex 46), (blockIndex 256), mark46, mark256, template116, [
       (EN.Certificate.SharedKeys.v10984, maskMove89)]⟩,
     ⟨(blockIndex 46), (blockIndex 257), mark46, mark257, template116, [
       (EN.Certificate.SharedKeys.v10977, maskMove89)]⟩,
     ⟨(blockIndex 46), (blockIndex 262), mark46, mark262, template116, [
       (EN.Certificate.SharedKeys.v10990, maskMove89)]⟩,
     ⟨(blockIndex 46), (blockIndex 264), mark46, mark264, template117, [
       (EN.Certificate.SharedKeys.v11257, maskMove91)]⟩,
     ⟨(blockIndex 46), (blockIndex 265), mark46, mark265, template117, [
       (EN.Certificate.SharedKeys.v11276, maskMove91)]⟩,
     ⟨(blockIndex 46), (blockIndex 266), mark46, mark266, template117, [
       (EN.Certificate.SharedKeys.v11269, maskMove91)]⟩,
     ⟨(blockIndex 46), (blockIndex 268), mark46, mark268, template117, [
       (EN.Certificate.SharedKeys.v11263, maskMove91)]⟩,
     ⟨(blockIndex 46), (blockIndex 269), mark46, mark269, template117, [
       (EN.Certificate.SharedKeys.v11289, maskMove91)]⟩,
     ⟨(blockIndex 46), (blockIndex 270), mark46, mark270, template117, [
       (EN.Certificate.SharedKeys.v11282, maskMove91)]⟩,
     ⟨(blockIndex 46), (blockIndex 272), mark46, mark272, template117, [
       (EN.Certificate.SharedKeys.v11295, maskMove91)]⟩,
     ⟨(blockIndex 46), (blockIndex 284), mark46, mark284, template118, [
       (EN.Certificate.SharedKeys.v11607, maskMove94)]⟩,
     ⟨(blockIndex 46), (blockIndex 285), mark46, mark285, template118, [
       (EN.Certificate.SharedKeys.v11625, maskMove94)]⟩] (by checked_rfl)

end Representatives1696

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1728


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 46), (blockIndex 286), mark46, mark286, template118, [
      (EN.Certificate.SharedKeys.v11618, maskMove94)]⟩,
     ⟨(blockIndex 46), (blockIndex 288), mark46, mark288, template118, [
       (EN.Certificate.SharedKeys.v11612, maskMove94)]⟩,
     ⟨(blockIndex 46), (blockIndex 293), mark46, mark293, template118, [
       (EN.Certificate.SharedKeys.v11631, maskMove94)]⟩,
     ⟨(blockIndex 46), (blockIndex 295), mark46, mark295, template119, [
       (EN.Certificate.SharedKeys.v11773, maskMove99)]⟩,
     ⟨(blockIndex 46), (blockIndex 296), mark46, mark296, template119, [
       (EN.Certificate.SharedKeys.v11778, maskMove96)]⟩,
     ⟨(blockIndex 46), (blockIndex 297), mark46, mark297, template119, [
       (EN.Certificate.SharedKeys.v11777, maskMove98)]⟩,
     ⟨(blockIndex 46), (blockIndex 302), mark46, mark302, template119, [
       (EN.Certificate.SharedKeys.v11784, maskMove96)]⟩,
     ⟨(blockIndex 46), (blockIndex 303), mark46, mark303, template119, [
       (EN.Certificate.SharedKeys.v11783, maskMove98)]⟩,
     ⟨(blockIndex 46), (blockIndex 305), mark46, mark305, template120, [
       (EN.Certificate.SharedKeys.v11833, maskMove105)]⟩,
     ⟨(blockIndex 46), (blockIndex 306), mark46, mark306, template120, [
       (EN.Certificate.SharedKeys.v11843, maskMove102)]⟩,
     ⟨(blockIndex 46), (blockIndex 307), mark46, mark307, template120, [
       (EN.Certificate.SharedKeys.v11842, maskMove104)]⟩,
     ⟨(blockIndex 46), (blockIndex 309), mark46, mark309, template120, [
       (EN.Certificate.SharedKeys.v11838, maskMove105)]⟩,
     ⟨(blockIndex 46), (blockIndex 310), mark46, mark310, template120, [
       (EN.Certificate.SharedKeys.v11849, maskMove102)]⟩,
     ⟨(blockIndex 46), (blockIndex 311), mark46, mark311, template120, [
       (EN.Certificate.SharedKeys.v11848, maskMove104)]⟩,
     ⟨(blockIndex 46), (blockIndex 313), mark46, mark313, template120, [
       (EN.Certificate.SharedKeys.v11855, maskMove102)]⟩,
     ⟨(blockIndex 46), (blockIndex 314), mark46, mark314, template120, [
       (EN.Certificate.SharedKeys.v11854, maskMove104)]⟩,
     ⟨(blockIndex 46), (blockIndex 327), mark46, mark327, template121, [
       (EN.Certificate.SharedKeys.v11905, maskMove119)]⟩,
     ⟨(blockIndex 46), (blockIndex 328), mark46, mark328, template121, [
       (EN.Certificate.SharedKeys.v11914, maskMove116)]⟩,
     ⟨(blockIndex 46), (blockIndex 329), mark46, mark329, template121, [
       (EN.Certificate.SharedKeys.v11913, maskMove118)]⟩,
     ⟨(blockIndex 46), (blockIndex 331), mark46, mark331, template121, [
       (EN.Certificate.SharedKeys.v11909, maskMove119)]⟩,
     ⟨(blockIndex 46), (blockIndex 336), mark46, mark336, template121, [
       (EN.Certificate.SharedKeys.v11920, maskMove116)]⟩,
     ⟨(blockIndex 46), (blockIndex 337), mark46, mark337, template121, [
       (EN.Certificate.SharedKeys.v11919, maskMove118)]⟩,
     ⟨(blockIndex 47), (blockIndex 47), mark47, mark47, template122, [
       (EN.Certificate.SharedKeys.v17761, maskMove167), (EN.Certificate.SharedKeys.v23627,
       maskMove533)]⟩,
     ⟨(blockIndex 47), (blockIndex 48), mark47, mark48, template123, [
       (EN.Certificate.SharedKeys.v07482, maskMove32)]⟩,
     ⟨(blockIndex 47), (blockIndex 49), mark47, mark49, template122, [
       (EN.Certificate.SharedKeys.v17754, maskMove167), (EN.Certificate.SharedKeys.v23628,
       maskMove533)]⟩,
     ⟨(blockIndex 47), (blockIndex 50), mark47, mark50, template123, [
       (EN.Certificate.SharedKeys.v07489, maskMove32)]⟩,
     ⟨(blockIndex 47), (blockIndex 51), mark47, mark51, template122, [
       (EN.Certificate.SharedKeys.v17762, maskMove167), (EN.Certificate.SharedKeys.v23629,
       maskMove533)]⟩,
     ⟨(blockIndex 47), (blockIndex 60), mark47, mark60, template122, [
       (EN.Certificate.SharedKeys.v17759, maskMove168), (EN.Certificate.SharedKeys.v23630,
       maskMove534)]⟩,
     ⟨(blockIndex 47), (blockIndex 61), mark47, mark61, template124, [
       (EN.Certificate.SharedKeys.v19492, maskMove169), (EN.Certificate.SharedKeys.v23728,
       maskMove535)]⟩,
     ⟨(blockIndex 47), (blockIndex 62), mark47, mark62, template124, [
       (EN.Certificate.SharedKeys.v19470, maskMove169), (EN.Certificate.SharedKeys.v23729,
       maskMove535)]⟩,
     ⟨(blockIndex 47), (blockIndex 63), mark47, mark63, template124, [
       (EN.Certificate.SharedKeys.v19493, maskMove169), (EN.Certificate.SharedKeys.v23731,
       maskMove535)]⟩,
     ⟨(blockIndex 47), (blockIndex 65), mark47, mark65, template124, [
       (EN.Certificate.SharedKeys.v19494, maskMove169), (EN.Certificate.SharedKeys.v23730,
       maskMove535)]⟩] (by checked_rfl)

end Representatives1728

namespace Representatives1760


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 47), (blockIndex 66), mark47, mark66, template124, [
      (EN.Certificate.SharedKeys.v19477, maskMove169), (EN.Certificate.SharedKeys.v23732,
      maskMove535)]⟩,
     ⟨(blockIndex 47), (blockIndex 67), mark47, mark67, template124, [
       (EN.Certificate.SharedKeys.v19495, maskMove169), (EN.Certificate.SharedKeys.v23733,
       maskMove535)]⟩,
     ⟨(blockIndex 47), (blockIndex 69), mark47, mark69, template124, [
       (EN.Certificate.SharedKeys.v19483, maskMove169), (EN.Certificate.SharedKeys.v23734,
       maskMove535)]⟩,
     ⟨(blockIndex 47), (blockIndex 79), mark47, mark79, template125, [
       (EN.Certificate.SharedKeys.v20385, maskMove180), (EN.Certificate.SharedKeys.v23932,
       maskMove543)]⟩,
     ⟨(blockIndex 47), (blockIndex 80), mark47, mark80, template125, [
       (EN.Certificate.SharedKeys.v20386, maskMove180), (EN.Certificate.SharedKeys.v23933,
       maskMove543)]⟩,
     ⟨(blockIndex 47), (blockIndex 81), mark47, mark81, template125, [
       (EN.Certificate.SharedKeys.v20388, maskMove180), (EN.Certificate.SharedKeys.v23934,
       maskMove543)]⟩,
     ⟨(blockIndex 47), (blockIndex 83), mark47, mark83, template125, [
       (EN.Certificate.SharedKeys.v20387, maskMove180), (EN.Certificate.SharedKeys.v23933,
       maskMove544)]⟩,
     ⟨(blockIndex 47), (blockIndex 88), mark47, mark88, template125, [
       (EN.Certificate.SharedKeys.v20389, maskMove180), (EN.Certificate.SharedKeys.v23935,
       maskMove543)]⟩,
     ⟨(blockIndex 47), (blockIndex 90), mark47, mark90, template126, [
       (EN.Certificate.SharedKeys.v22496, maskMove205), (EN.Certificate.SharedKeys.v29677,
       maskMove573)]⟩,
     ⟨(blockIndex 47), (blockIndex 91), mark47, mark91, template127, [
       (EN.Certificate.SharedKeys.v07480, maskMove33)]⟩,
     ⟨(blockIndex 47), (blockIndex 92), mark47, mark92, template126, [
       (EN.Certificate.SharedKeys.v22489, maskMove205), (EN.Certificate.SharedKeys.v29678,
       maskMove572)]⟩,
     ⟨(blockIndex 47), (blockIndex 93), mark47, mark93, template127, [
       (EN.Certificate.SharedKeys.v07487, maskMove32)]⟩,
     ⟨(blockIndex 47), (blockIndex 94), mark47, mark94, template126, [
       (EN.Certificate.SharedKeys.v22489, maskMove206), (EN.Certificate.SharedKeys.v29678,
       maskMove573)]⟩,
     ⟨(blockIndex 47), (blockIndex 95), mark47, mark95, template127, [
       (EN.Certificate.SharedKeys.v07486, maskMove33)]⟩,
     ⟨(blockIndex 47), (blockIndex 96), mark47, mark96, template126, [
       (EN.Certificate.SharedKeys.v22497, maskMove205), (EN.Certificate.SharedKeys.v29679,
       maskMove573)]⟩,
     ⟨(blockIndex 47), (blockIndex 103), mark47, mark103, template126, [
       (EN.Certificate.SharedKeys.v22494, maskMove206), (EN.Certificate.SharedKeys.v29681,
       maskMove572)]⟩,
     ⟨(blockIndex 47), (blockIndex 104), mark47, mark104, template128, [
       (EN.Certificate.SharedKeys.v24801, maskMove208), (EN.Certificate.SharedKeys.v29754,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 105), mark47, mark105, template128, [
       (EN.Certificate.SharedKeys.v24802, maskMove208), (EN.Certificate.SharedKeys.v29756,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 106), mark47, mark106, template128, [
       (EN.Certificate.SharedKeys.v24803, maskMove208), (EN.Certificate.SharedKeys.v29757,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 107), mark47, mark107, template128, [
       (EN.Certificate.SharedKeys.v24805, maskMove208), (EN.Certificate.SharedKeys.v29758,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 108), mark47, mark108, template128, [
       (EN.Certificate.SharedKeys.v24804, maskMove208), (EN.Certificate.SharedKeys.v29755,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 109), mark47, mark109, template128, [
       (EN.Certificate.SharedKeys.v24806, maskMove208), (EN.Certificate.SharedKeys.v29759,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 110), mark47, mark110, template128, [
       (EN.Certificate.SharedKeys.v24807, maskMove208), (EN.Certificate.SharedKeys.v29760,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 111), mark47, mark111, template128, [
       (EN.Certificate.SharedKeys.v24808, maskMove208), (EN.Certificate.SharedKeys.v29761,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 112), mark47, mark112, template128, [
       (EN.Certificate.SharedKeys.v24810, maskMove208), (EN.Certificate.SharedKeys.v29763,
       maskMove574)]⟩,
     ⟨(blockIndex 47), (blockIndex 122), mark47, mark122, template129, [
       (EN.Certificate.SharedKeys.v25333, maskMove214), (EN.Certificate.SharedKeys.v29942,
       maskMove580)]⟩,
     ⟨(blockIndex 47), (blockIndex 123), mark47, mark123, template129, [
       (EN.Certificate.SharedKeys.v25334, maskMove214), (EN.Certificate.SharedKeys.v29944,
       maskMove580)]⟩,
     ⟨(blockIndex 47), (blockIndex 124), mark47, mark124, template129, [
       (EN.Certificate.SharedKeys.v25335, maskMove214), (EN.Certificate.SharedKeys.v29945,
       maskMove580)]⟩,
     ⟨(blockIndex 47), (blockIndex 125), mark47, mark125, template129, [
       (EN.Certificate.SharedKeys.v25336, maskMove214), (EN.Certificate.SharedKeys.v29946,
       maskMove580)]⟩,
     ⟨(blockIndex 47), (blockIndex 126), mark47, mark126, template129, [
       (EN.Certificate.SharedKeys.v25335, maskMove215), (EN.Certificate.SharedKeys.v29943,
       maskMove580)]⟩,
     ⟨(blockIndex 47), (blockIndex 131), mark47, mark131, template129, [
       (EN.Certificate.SharedKeys.v25338, maskMove214), (EN.Certificate.SharedKeys.v29948,
       maskMove580)]⟩,
     ⟨(blockIndex 47), (blockIndex 132), mark47, mark132, template130, [
       (EN.Certificate.SharedKeys.v22839, maskMove245), (EN.Certificate.SharedKeys.v33119,
       maskMove611)]⟩] (by checked_rfl)

end Representatives1760

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1792


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 47), (blockIndex 133), mark47, mark133, template130, [
      (EN.Certificate.SharedKeys.v22816, maskMove245), (EN.Certificate.SharedKeys.v33120,
      maskMove611)]⟩,
     ⟨(blockIndex 47), (blockIndex 134), mark47, mark134, template130, [
       (EN.Certificate.SharedKeys.v22833, maskMove245), (EN.Certificate.SharedKeys.v33121,
       maskMove611)]⟩,
     ⟨(blockIndex 47), (blockIndex 135), mark47, mark135, template130, [
       (EN.Certificate.SharedKeys.v22840, maskMove245), (EN.Certificate.SharedKeys.v33122,
       maskMove611)]⟩,
     ⟨(blockIndex 47), (blockIndex 139), mark47, mark139, template130, [
       (EN.Certificate.SharedKeys.v22823, maskMove245), (EN.Certificate.SharedKeys.v33123,
       maskMove611)]⟩,
     ⟨(blockIndex 47), (blockIndex 140), mark47, mark140, template130, [
       (EN.Certificate.SharedKeys.v22837, maskMove245), (EN.Certificate.SharedKeys.v33125,
       maskMove611)]⟩,
     ⟨(blockIndex 47), (blockIndex 141), mark47, mark141, template131, [
       (EN.Certificate.SharedKeys.v26690, maskMove248), (EN.Certificate.SharedKeys.v33227,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 142), mark47, mark142, template131, [
       (EN.Certificate.SharedKeys.v26656, maskMove248), (EN.Certificate.SharedKeys.v33229,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 143), mark47, mark143, template131, [
       (EN.Certificate.SharedKeys.v26691, maskMove248), (EN.Certificate.SharedKeys.v33230,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 144), mark47, mark144, template131, [
       (EN.Certificate.SharedKeys.v26693, maskMove248), (EN.Certificate.SharedKeys.v33231,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 145), mark47, mark145, template131, [
       (EN.Certificate.SharedKeys.v26692, maskMove248), (EN.Certificate.SharedKeys.v33228,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 146), mark47, mark146, template131, [
       (EN.Certificate.SharedKeys.v26666, maskMove248), (EN.Certificate.SharedKeys.v33232,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 147), mark47, mark147, template131, [
       (EN.Certificate.SharedKeys.v26694, maskMove248), (EN.Certificate.SharedKeys.v33233,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 148), mark47, mark148, template131, [
       (EN.Certificate.SharedKeys.v26695, maskMove248), (EN.Certificate.SharedKeys.v33234,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 149), mark47, mark149, template131, [
       (EN.Certificate.SharedKeys.v26675, maskMove248), (EN.Certificate.SharedKeys.v33235,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 150), mark47, mark150, template131, [
       (EN.Certificate.SharedKeys.v26696, maskMove248), (EN.Certificate.SharedKeys.v33237,
       maskMove614)]⟩,
     ⟨(blockIndex 47), (blockIndex 161), mark47, mark161, template132, [
       (EN.Certificate.SharedKeys.v28957, maskMove256), (EN.Certificate.SharedKeys.v33877,
       maskMove623)]⟩,
     ⟨(blockIndex 47), (blockIndex 162), mark47, mark162, template132, [
       (EN.Certificate.SharedKeys.v28958, maskMove256), (EN.Certificate.SharedKeys.v33879,
       maskMove623)]⟩,
     ⟨(blockIndex 47), (blockIndex 163), mark47, mark163, template132, [
       (EN.Certificate.SharedKeys.v28960, maskMove256), (EN.Certificate.SharedKeys.v33880,
       maskMove623)]⟩,
     ⟨(blockIndex 47), (blockIndex 164), mark47, mark164, template132, [
       (EN.Certificate.SharedKeys.v28961, maskMove256), (EN.Certificate.SharedKeys.v33881,
       maskMove623)]⟩,
     ⟨(blockIndex 47), (blockIndex 165), mark47, mark165, template132, [
       (EN.Certificate.SharedKeys.v28959, maskMove256), (EN.Certificate.SharedKeys.v33878,
       maskMove623)]⟩,
     ⟨(blockIndex 47), (blockIndex 170), mark47, mark170, template132, [
       (EN.Certificate.SharedKeys.v28962, maskMove256), (EN.Certificate.SharedKeys.v33882,
       maskMove623)]⟩,
     ⟨(blockIndex 47), (blockIndex 171), mark47, mark171, template132, [
       (EN.Certificate.SharedKeys.v28964, maskMove256), (EN.Certificate.SharedKeys.v33884,
       maskMove623)]⟩,
     ⟨(blockIndex 47), (blockIndex 255), mark47, mark255, template133, [
       (EN.Certificate.SharedKeys.v30323, maskMove348), (EN.Certificate.SharedKeys.v35894,
       maskMove707)]⟩,
     ⟨(blockIndex 47), (blockIndex 256), mark47, mark256, template133, [
       (EN.Certificate.SharedKeys.v30308, maskMove348), (EN.Certificate.SharedKeys.v35895,
       maskMove707)]⟩,
     ⟨(blockIndex 47), (blockIndex 257), mark47, mark257, template133, [
       (EN.Certificate.SharedKeys.v30319, maskMove348), (EN.Certificate.SharedKeys.v35896,
       maskMove707)]⟩,
     ⟨(blockIndex 47), (blockIndex 262), mark47, mark262, template133, [
       (EN.Certificate.SharedKeys.v30322, maskMove348), (EN.Certificate.SharedKeys.v35889,
       maskMove707)]⟩,
     ⟨(blockIndex 47), (blockIndex 264), mark47, mark264, template134, [
       (EN.Certificate.SharedKeys.v34863, maskMove352), (EN.Certificate.SharedKeys.v35936,
       maskMove712)]⟩,
     ⟨(blockIndex 47), (blockIndex 265), mark47, mark265, template134, [
       (EN.Certificate.SharedKeys.v34865, maskMove352), (EN.Certificate.SharedKeys.v35937,
       maskMove712)]⟩,
     ⟨(blockIndex 47), (blockIndex 266), mark47, mark266, template134, [
       (EN.Certificate.SharedKeys.v34866, maskMove352), (EN.Certificate.SharedKeys.v35938,
       maskMove712)]⟩,
     ⟨(blockIndex 47), (blockIndex 268), mark47, mark268, template134, [
       (EN.Certificate.SharedKeys.v34864, maskMove352), (EN.Certificate.SharedKeys.v35912,
       maskMove712)]⟩,
     ⟨(blockIndex 47), (blockIndex 269), mark47, mark269, template134, [
       (EN.Certificate.SharedKeys.v34867, maskMove352), (EN.Certificate.SharedKeys.v35939,
       maskMove712)]⟩,
     ⟨(blockIndex 47), (blockIndex 270), mark47, mark270, template134, [
       (EN.Certificate.SharedKeys.v34868, maskMove352), (EN.Certificate.SharedKeys.v35940,
       maskMove712)]⟩] (by checked_rfl)

end Representatives1792

namespace Representatives1824


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 47), (blockIndex 272), mark47, mark272, template134, [
      (EN.Certificate.SharedKeys.v34869, maskMove352), (EN.Certificate.SharedKeys.v35928,
      maskMove712)]⟩,
     ⟨(blockIndex 47), (blockIndex 284), mark47, mark284, template135, [
       (EN.Certificate.SharedKeys.v35163, maskMove364), (EN.Certificate.SharedKeys.v35983,
       maskMove724)]⟩,
     ⟨(blockIndex 47), (blockIndex 285), mark47, mark285, template135, [
       (EN.Certificate.SharedKeys.v35165, maskMove364), (EN.Certificate.SharedKeys.v35984,
       maskMove724)]⟩,
     ⟨(blockIndex 47), (blockIndex 286), mark47, mark286, template135, [
       (EN.Certificate.SharedKeys.v35166, maskMove364), (EN.Certificate.SharedKeys.v35985,
       maskMove724)]⟩,
     ⟨(blockIndex 47), (blockIndex 288), mark47, mark288, template135, [
       (EN.Certificate.SharedKeys.v35164, maskMove364), (EN.Certificate.SharedKeys.v35964,
       maskMove724)]⟩,
     ⟨(blockIndex 47), (blockIndex 293), mark47, mark293, template135, [
       (EN.Certificate.SharedKeys.v35167, maskMove364), (EN.Certificate.SharedKeys.v35978,
       maskMove724)]⟩,
     ⟨(blockIndex 47), (blockIndex 295), mark47, mark295, template136, [
       (EN.Certificate.SharedKeys.v30658, maskMove392), (EN.Certificate.SharedKeys.v36018,
       maskMove767)]⟩,
     ⟨(blockIndex 47), (blockIndex 296), mark47, mark296, template136, [
       (EN.Certificate.SharedKeys.v30638, maskMove392), (EN.Certificate.SharedKeys.v36019,
       maskMove767)]⟩,
     ⟨(blockIndex 47), (blockIndex 297), mark47, mark297, template136, [
       (EN.Certificate.SharedKeys.v30654, maskMove392), (EN.Certificate.SharedKeys.v36020,
       maskMove767)]⟩,
     ⟨(blockIndex 47), (blockIndex 302), mark47, mark302, template136, [
       (EN.Certificate.SharedKeys.v30643, maskMove392), (EN.Certificate.SharedKeys.v36001,
       maskMove767)]⟩,
     ⟨(blockIndex 47), (blockIndex 303), mark47, mark303, template136, [
       (EN.Certificate.SharedKeys.v30657, maskMove392), (EN.Certificate.SharedKeys.v36013,
       maskMove767)]⟩,
     ⟨(blockIndex 47), (blockIndex 305), mark47, mark305, template137, [
       (EN.Certificate.SharedKeys.v35640, maskMove396), (EN.Certificate.SharedKeys.v36070,
       maskMove772)]⟩,
     ⟨(blockIndex 47), (blockIndex 306), mark47, mark306, template137, [
       (EN.Certificate.SharedKeys.v35642, maskMove396), (EN.Certificate.SharedKeys.v36071,
       maskMove772)]⟩,
     ⟨(blockIndex 47), (blockIndex 307), mark47, mark307, template137, [
       (EN.Certificate.SharedKeys.v35643, maskMove396), (EN.Certificate.SharedKeys.v36072,
       maskMove772)]⟩,
     ⟨(blockIndex 47), (blockIndex 309), mark47, mark309, template137, [
       (EN.Certificate.SharedKeys.v35641, maskMove396), (EN.Certificate.SharedKeys.v36037,
       maskMove772)]⟩,
     ⟨(blockIndex 47), (blockIndex 310), mark47, mark310, template137, [
       (EN.Certificate.SharedKeys.v35644, maskMove396), (EN.Certificate.SharedKeys.v36073,
       maskMove772)]⟩,
     ⟨(blockIndex 47), (blockIndex 311), mark47, mark311, template137, [
       (EN.Certificate.SharedKeys.v35645, maskMove396), (EN.Certificate.SharedKeys.v36074,
       maskMove772)]⟩,
     ⟨(blockIndex 47), (blockIndex 313), mark47, mark313, template137, [
       (EN.Certificate.SharedKeys.v35646, maskMove396), (EN.Certificate.SharedKeys.v36046,
       maskMove772)]⟩,
     ⟨(blockIndex 47), (blockIndex 314), mark47, mark314, template137, [
       (EN.Certificate.SharedKeys.v35647, maskMove396), (EN.Certificate.SharedKeys.v36062,
       maskMove772)]⟩,
     ⟨(blockIndex 47), (blockIndex 327), mark47, mark327, template138, [
       (EN.Certificate.SharedKeys.v35863, maskMove409), (EN.Certificate.SharedKeys.v36125,
       maskMove789)]⟩,
     ⟨(blockIndex 47), (blockIndex 328), mark47, mark328, template138, [
       (EN.Certificate.SharedKeys.v35865, maskMove409), (EN.Certificate.SharedKeys.v36126,
       maskMove789)]⟩,
     ⟨(blockIndex 47), (blockIndex 329), mark47, mark329, template138, [
       (EN.Certificate.SharedKeys.v35866, maskMove409), (EN.Certificate.SharedKeys.v36127,
       maskMove789)]⟩,
     ⟨(blockIndex 47), (blockIndex 331), mark47, mark331, template138, [
       (EN.Certificate.SharedKeys.v35864, maskMove409), (EN.Certificate.SharedKeys.v36099,
       maskMove789)]⟩,
     ⟨(blockIndex 47), (blockIndex 336), mark47, mark336, template138, [
       (EN.Certificate.SharedKeys.v35867, maskMove409), (EN.Certificate.SharedKeys.v36108,
       maskMove789)]⟩,
     ⟨(blockIndex 47), (blockIndex 337), mark47, mark337, template138, [
       (EN.Certificate.SharedKeys.v35868, maskMove409), (EN.Certificate.SharedKeys.v36120,
       maskMove789)]⟩,
     ⟨(blockIndex 48), (blockIndex 48), mark48, mark48, template105, [
       (EN.Certificate.SharedKeys.v01781, maskMove0)]⟩,
     ⟨(blockIndex 48), (blockIndex 49), mark48, mark49, template106, [
       (EN.Certificate.SharedKeys.v07500, maskMove32)]⟩,
     ⟨(blockIndex 48), (blockIndex 50), mark48, mark50, template105, [
       (EN.Certificate.SharedKeys.v01796, maskMove2)]⟩,
     ⟨(blockIndex 48), (blockIndex 51), mark48, mark51, template106, [
       (EN.Certificate.SharedKeys.v07507, maskMove32)]⟩,
     ⟨(blockIndex 48), (blockIndex 54), mark48, mark54, template105, [
       (EN.Certificate.SharedKeys.v01813, maskMove0)]⟩,
     ⟨(blockIndex 48), (blockIndex 55), mark48, mark55, template106, [
       (EN.Certificate.SharedKeys.v07513, maskMove32)]⟩,
     ⟨(blockIndex 48), (blockIndex 56), mark48, mark56, template105, [
       (EN.Certificate.SharedKeys.v01824, maskMove8)]⟩] (by checked_rfl)

end Representatives1824

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1856


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 57), mark48, mark57, template106, [
      (EN.Certificate.SharedKeys.v07519, maskMove32)]⟩,
     ⟨(blockIndex 48), (blockIndex 60), mark48, mark60, template106, [
       (EN.Certificate.SharedKeys.v07525, maskMove32)]⟩,
     ⟨(blockIndex 48), (blockIndex 61), mark48, mark61, template107, [
       (EN.Certificate.SharedKeys.v07876, maskMove35)]⟩,
     ⟨(blockIndex 48), (blockIndex 62), mark48, mark62, template107, [
       (EN.Certificate.SharedKeys.v07914, maskMove35)]⟩,
     ⟨(blockIndex 48), (blockIndex 63), mark48, mark63, template107, [
       (EN.Certificate.SharedKeys.v07927, maskMove35)]⟩,
     ⟨(blockIndex 48), (blockIndex 65), mark48, mark65, template107, [
       (EN.Certificate.SharedKeys.v07920, maskMove35)]⟩,
     ⟨(blockIndex 48), (blockIndex 66), mark48, mark66, template107, [
       (EN.Certificate.SharedKeys.v07933, maskMove35)]⟩,
     ⟨(blockIndex 48), (blockIndex 67), mark48, mark67, template107, [
       (EN.Certificate.SharedKeys.v07940, maskMove35)]⟩,
     ⟨(blockIndex 48), (blockIndex 69), mark48, mark69, template107, [
       (EN.Certificate.SharedKeys.v07946, maskMove35)]⟩,
     ⟨(blockIndex 48), (blockIndex 70), mark48, mark70, template139, [
       (EN.Certificate.SharedKeys.v07895, maskMove36)]⟩,
     ⟨(blockIndex 48), (blockIndex 71), mark48, mark71, template139, [
       (EN.Certificate.SharedKeys.v08025, maskMove36)]⟩,
     ⟨(blockIndex 48), (blockIndex 72), mark48, mark72, template139, [
       (EN.Certificate.SharedKeys.v08032, maskMove36)]⟩,
     ⟨(blockIndex 48), (blockIndex 74), mark48, mark74, template139, [
       (EN.Certificate.SharedKeys.v07933, maskMove36)]⟩,
     ⟨(blockIndex 48), (blockIndex 75), mark48, mark75, template139, [
       (EN.Certificate.SharedKeys.v07998, maskMove36)]⟩,
     ⟨(blockIndex 48), (blockIndex 77), mark48, mark77, template139, [
       (EN.Certificate.SharedKeys.v07965, maskMove36)]⟩,
     ⟨(blockIndex 48), (blockIndex 78), mark48, mark78, template139, [
       (EN.Certificate.SharedKeys.v08038, maskMove36)]⟩,
     ⟨(blockIndex 48), (blockIndex 79), mark48, mark79, template108, [
       (EN.Certificate.SharedKeys.v08144, maskMove38)]⟩,
     ⟨(blockIndex 48), (blockIndex 80), mark48, mark80, template108, [
       (EN.Certificate.SharedKeys.v08160, maskMove38)]⟩,
     ⟨(blockIndex 48), (blockIndex 81), mark48, mark81, template108, [
       (EN.Certificate.SharedKeys.v08172, maskMove38)]⟩,
     ⟨(blockIndex 48), (blockIndex 83), mark48, mark83, template108, [
       (EN.Certificate.SharedKeys.v08165, maskMove39)]⟩,
     ⟨(blockIndex 48), (blockIndex 84), mark48, mark84, template108, [
       (EN.Certificate.SharedKeys.v08178, maskMove38)]⟩,
     ⟨(blockIndex 48), (blockIndex 85), mark48, mark85, template108, [
       (EN.Certificate.SharedKeys.v08188, maskMove38)]⟩,
     ⟨(blockIndex 48), (blockIndex 87), mark48, mark87, template108, [
       (EN.Certificate.SharedKeys.v08182, maskMove41)]⟩,
     ⟨(blockIndex 48), (blockIndex 88), mark48, mark88, template108, [
       (EN.Certificate.SharedKeys.v08194, maskMove38)]⟩,
     ⟨(blockIndex 48), (blockIndex 91), mark48, mark91, template109, [
       (EN.Certificate.SharedKeys.v01780, maskMove1)]⟩,
     ⟨(blockIndex 48), (blockIndex 92), mark48, mark92, template110, [
       (EN.Certificate.SharedKeys.v07530, maskMove42)]⟩,
     ⟨(blockIndex 48), (blockIndex 93), mark48, mark93, template109, [
       (EN.Certificate.SharedKeys.v01797, maskMove0)]⟩,
     ⟨(blockIndex 48), (blockIndex 94), mark48, mark94, template110, [
       (EN.Certificate.SharedKeys.v07505, maskMove42)]⟩,
     ⟨(blockIndex 48), (blockIndex 95), mark48, mark95, template109, [
       (EN.Certificate.SharedKeys.v01795, maskMove3)]⟩,
     ⟨(blockIndex 48), (blockIndex 96), mark48, mark96, template110, [
       (EN.Certificate.SharedKeys.v07536, maskMove43)]⟩,
     ⟨(blockIndex 48), (blockIndex 97), mark48, mark97, template109, [
       (EN.Certificate.SharedKeys.v01812, maskMove1)]⟩,
     ⟨(blockIndex 48), (blockIndex 98), mark48, mark98, template110, [
       (EN.Certificate.SharedKeys.v07543, maskMove42)]⟩] (by checked_rfl)

end Representatives1856

namespace Representatives1888


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 99), mark48, mark99, template109, [
      (EN.Certificate.SharedKeys.v01825, maskMove0)]⟩,
     ⟨(blockIndex 48), (blockIndex 100), mark48, mark100, template110, [
       (EN.Certificate.SharedKeys.v07517, maskMove44)]⟩,
     ⟨(blockIndex 48), (blockIndex 101), mark48, mark101, template109, [
       (EN.Certificate.SharedKeys.v01823, maskMove9)]⟩,
     ⟨(blockIndex 48), (blockIndex 102), mark48, mark102, template110, [
       (EN.Certificate.SharedKeys.v07548, maskMove45)]⟩,
     ⟨(blockIndex 48), (blockIndex 103), mark48, mark103, template110, [
       (EN.Certificate.SharedKeys.v07554, maskMove42)]⟩,
     ⟨(blockIndex 48), (blockIndex 104), mark48, mark104, template111, [
       (EN.Certificate.SharedKeys.v07887, maskMove46)]⟩,
     ⟨(blockIndex 48), (blockIndex 105), mark48, mark105, template111, [
       (EN.Certificate.SharedKeys.v07983, maskMove46)]⟩,
     ⟨(blockIndex 48), (blockIndex 106), mark48, mark106, template111, [
       (EN.Certificate.SharedKeys.v07925, maskMove46)]⟩,
     ⟨(blockIndex 48), (blockIndex 107), mark48, mark107, template111, [
       (EN.Certificate.SharedKeys.v07989, maskMove47)]⟩,
     ⟨(blockIndex 48), (blockIndex 108), mark48, mark108, template111, [
       (EN.Certificate.SharedKeys.v07957, maskMove46)]⟩,
     ⟨(blockIndex 48), (blockIndex 109), mark48, mark109, template111, [
       (EN.Certificate.SharedKeys.v08003, maskMove46)]⟩,
     ⟨(blockIndex 48), (blockIndex 110), mark48, mark110, template111, [
       (EN.Certificate.SharedKeys.v07996, maskMove46)]⟩,
     ⟨(blockIndex 48), (blockIndex 111), mark48, mark111, template111, [
       (EN.Certificate.SharedKeys.v08010, maskMove46)]⟩,
     ⟨(blockIndex 48), (blockIndex 112), mark48, mark112, template111, [
       (EN.Certificate.SharedKeys.v08017, maskMove46)]⟩,
     ⟨(blockIndex 48), (blockIndex 113), mark48, mark113, template140, [
       (EN.Certificate.SharedKeys.v07900, maskMove48)]⟩,
     ⟨(blockIndex 48), (blockIndex 114), mark48, mark114, template140, [
       (EN.Certificate.SharedKeys.v08043, maskMove48)]⟩,
     ⟨(blockIndex 48), (blockIndex 115), mark48, mark115, template140, [
       (EN.Certificate.SharedKeys.v08030, maskMove48)]⟩,
     ⟨(blockIndex 48), (blockIndex 116), mark48, mark116, template140, [
       (EN.Certificate.SharedKeys.v08049, maskMove49)]⟩,
     ⟨(blockIndex 48), (blockIndex 117), mark48, mark117, template140, [
       (EN.Certificate.SharedKeys.v08003, maskMove48)]⟩,
     ⟨(blockIndex 48), (blockIndex 118), mark48, mark118, template140, [
       (EN.Certificate.SharedKeys.v07938, maskMove48)]⟩,
     ⟨(blockIndex 48), (blockIndex 119), mark48, mark119, template140, [
       (EN.Certificate.SharedKeys.v08009, maskMove49)]⟩,
     ⟨(blockIndex 48), (blockIndex 120), mark48, mark120, template140, [
       (EN.Certificate.SharedKeys.v07970, maskMove48)]⟩,
     ⟨(blockIndex 48), (blockIndex 121), mark48, mark121, template140, [
       (EN.Certificate.SharedKeys.v08056, maskMove48)]⟩,
     ⟨(blockIndex 48), (blockIndex 122), mark48, mark122, template112, [
       (EN.Certificate.SharedKeys.v08149, maskMove50)]⟩,
     ⟨(blockIndex 48), (blockIndex 123), mark48, mark123, template112, [
       (EN.Certificate.SharedKeys.v08199, maskMove50)]⟩,
     ⟨(blockIndex 48), (blockIndex 124), mark48, mark124, template112, [
       (EN.Certificate.SharedKeys.v08170, maskMove50)]⟩,
     ⟨(blockIndex 48), (blockIndex 125), mark48, mark125, template112, [
       (EN.Certificate.SharedKeys.v08204, maskMove52)]⟩,
     ⟨(blockIndex 48), (blockIndex 126), mark48, mark126, template112, [
       (EN.Certificate.SharedKeys.v08170, maskMove51)]⟩,
     ⟨(blockIndex 48), (blockIndex 127), mark48, mark127, template112, [
       (EN.Certificate.SharedKeys.v08210, maskMove50)]⟩,
     ⟨(blockIndex 48), (blockIndex 128), mark48, mark128, template112, [
       (EN.Certificate.SharedKeys.v08186, maskMove54)]⟩,
     ⟨(blockIndex 48), (blockIndex 129), mark48, mark129, template112, [
       (EN.Certificate.SharedKeys.v08214, maskMove56)]⟩,
     ⟨(blockIndex 48), (blockIndex 130), mark48, mark130, template112, [
       (EN.Certificate.SharedKeys.v08186, maskMove55)]⟩] (by checked_rfl)

end Representatives1888

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1920


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 131), mark48, mark131, template112, [
      (EN.Certificate.SharedKeys.v08219, maskMove50)]⟩,
     ⟨(blockIndex 48), (blockIndex 132), mark48, mark132, template113, [
       (EN.Certificate.SharedKeys.v10979, maskMove57)]⟩,
     ⟨(blockIndex 48), (blockIndex 133), mark48, mark133, template113, [
       (EN.Certificate.SharedKeys.v10998, maskMove57)]⟩,
     ⟨(blockIndex 48), (blockIndex 134), mark48, mark134, template113, [
       (EN.Certificate.SharedKeys.v11004, maskMove58)]⟩,
     ⟨(blockIndex 48), (blockIndex 135), mark48, mark135, template113, [
       (EN.Certificate.SharedKeys.v11011, maskMove57)]⟩,
     ⟨(blockIndex 48), (blockIndex 136), mark48, mark136, template113, [
       (EN.Certificate.SharedKeys.v11018, maskMove57)]⟩,
     ⟨(blockIndex 48), (blockIndex 137), mark48, mark137, template113, [
       (EN.Certificate.SharedKeys.v11023, maskMove60)]⟩,
     ⟨(blockIndex 48), (blockIndex 138), mark48, mark138, template113, [
       (EN.Certificate.SharedKeys.v11029, maskMove57)]⟩,
     ⟨(blockIndex 48), (blockIndex 139), mark48, mark139, template113, [
       (EN.Certificate.SharedKeys.v11036, maskMove57)]⟩,
     ⟨(blockIndex 48), (blockIndex 140), mark48, mark140, template113, [
       (EN.Certificate.SharedKeys.v11043, maskMove57)]⟩,
     ⟨(blockIndex 48), (blockIndex 141), mark48, mark141, template114, [
       (EN.Certificate.SharedKeys.v11271, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 142), mark48, mark142, template114, [
       (EN.Certificate.SharedKeys.v11343, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 143), mark48, mark143, template114, [
       (EN.Certificate.SharedKeys.v11349, maskMove62)]⟩,
     ⟨(blockIndex 48), (blockIndex 144), mark48, mark144, template114, [
       (EN.Certificate.SharedKeys.v11356, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 145), mark48, mark145, template114, [
       (EN.Certificate.SharedKeys.v11310, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 146), mark48, mark146, template114, [
       (EN.Certificate.SharedKeys.v11363, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 147), mark48, mark147, template114, [
       (EN.Certificate.SharedKeys.v11370, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 148), mark48, mark148, template114, [
       (EN.Certificate.SharedKeys.v11377, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 149), mark48, mark149, template114, [
       (EN.Certificate.SharedKeys.v11384, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 150), mark48, mark150, template114, [
       (EN.Certificate.SharedKeys.v11391, maskMove61)]⟩,
     ⟨(blockIndex 48), (blockIndex 151), mark48, mark151, template141, [
       (EN.Certificate.SharedKeys.v11284, maskMove63)]⟩,
     ⟨(blockIndex 48), (blockIndex 152), mark48, mark152, template141, [
       (EN.Certificate.SharedKeys.v11424, maskMove63)]⟩,
     ⟨(blockIndex 48), (blockIndex 153), mark48, mark153, template141, [
       (EN.Certificate.SharedKeys.v11430, maskMove64)]⟩,
     ⟨(blockIndex 48), (blockIndex 154), mark48, mark154, template141, [
       (EN.Certificate.SharedKeys.v11437, maskMove63)]⟩,
     ⟨(blockIndex 48), (blockIndex 155), mark48, mark155, template141, [
       (EN.Certificate.SharedKeys.v11363, maskMove63)]⟩,
     ⟨(blockIndex 48), (blockIndex 156), mark48, mark156, template141, [
       (EN.Certificate.SharedKeys.v11369, maskMove64)]⟩,
     ⟨(blockIndex 48), (blockIndex 157), mark48, mark157, template141, [
       (EN.Certificate.SharedKeys.v11404, maskMove63)]⟩,
     ⟨(blockIndex 48), (blockIndex 158), mark48, mark158, template141, [
       (EN.Certificate.SharedKeys.v11323, maskMove63)]⟩,
     ⟨(blockIndex 48), (blockIndex 159), mark48, mark159, template141, [
       (EN.Certificate.SharedKeys.v11444, maskMove63)]⟩,
     ⟨(blockIndex 48), (blockIndex 160), mark48, mark160, template141, [
       (EN.Certificate.SharedKeys.v11451, maskMove63)]⟩,
     ⟨(blockIndex 48), (blockIndex 161), mark48, mark161, template115, [
       (EN.Certificate.SharedKeys.v11620, maskMove65)]⟩,
     ⟨(blockIndex 48), (blockIndex 162), mark48, mark162, template115, [
       (EN.Certificate.SharedKeys.v11683, maskMove65)]⟩] (by checked_rfl)

end Representatives1920

namespace Representatives1952


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 163), mark48, mark163, template115, [
      (EN.Certificate.SharedKeys.v11689, maskMove66)]⟩,
     ⟨(blockIndex 48), (blockIndex 164), mark48, mark164, template115, [
       (EN.Certificate.SharedKeys.v11696, maskMove65)]⟩,
     ⟨(blockIndex 48), (blockIndex 165), mark48, mark165, template115, [
       (EN.Certificate.SharedKeys.v11645, maskMove65)]⟩,
     ⟨(blockIndex 48), (blockIndex 166), mark48, mark166, template115, [
       (EN.Certificate.SharedKeys.v11703, maskMove65)]⟩,
     ⟨(blockIndex 48), (blockIndex 167), mark48, mark167, template115, [
       (EN.Certificate.SharedKeys.v11708, maskMove68)]⟩,
     ⟨(blockIndex 48), (blockIndex 168), mark48, mark168, template115, [
       (EN.Certificate.SharedKeys.v11714, maskMove65)]⟩,
     ⟨(blockIndex 48), (blockIndex 169), mark48, mark169, template115, [
       (EN.Certificate.SharedKeys.v11663, maskMove67)]⟩,
     ⟨(blockIndex 48), (blockIndex 170), mark48, mark170, template115, [
       (EN.Certificate.SharedKeys.v11721, maskMove65)]⟩,
     ⟨(blockIndex 48), (blockIndex 171), mark48, mark171, template115, [
       (EN.Certificate.SharedKeys.v11728, maskMove65)]⟩,
     ⟨(blockIndex 48), (blockIndex 255), mark48, mark255, template116, [
       (EN.Certificate.SharedKeys.v10984, maskMove89)]⟩,
     ⟨(blockIndex 48), (blockIndex 256), mark48, mark256, template116, [
       (EN.Certificate.SharedKeys.v11048, maskMove89)]⟩,
     ⟨(blockIndex 48), (blockIndex 257), mark48, mark257, template116, [
       (EN.Certificate.SharedKeys.v11009, maskMove89)]⟩,
     ⟨(blockIndex 48), (blockIndex 259), mark48, mark259, template116, [
       (EN.Certificate.SharedKeys.v11054, maskMove89)]⟩,
     ⟨(blockIndex 48), (blockIndex 260), mark48, mark260, template116, [
       (EN.Certificate.SharedKeys.v11027, maskMove90)]⟩,
     ⟨(blockIndex 48), (blockIndex 262), mark48, mark262, template116, [
       (EN.Certificate.SharedKeys.v11059, maskMove89)]⟩,
     ⟨(blockIndex 48), (blockIndex 264), mark48, mark264, template117, [
       (EN.Certificate.SharedKeys.v11276, maskMove91)]⟩,
     ⟨(blockIndex 48), (blockIndex 265), mark48, mark265, template117, [
       (EN.Certificate.SharedKeys.v11396, maskMove91)]⟩,
     ⟨(blockIndex 48), (blockIndex 266), mark48, mark266, template117, [
       (EN.Certificate.SharedKeys.v11354, maskMove91)]⟩,
     ⟨(blockIndex 48), (blockIndex 268), mark48, mark268, template117, [
       (EN.Certificate.SharedKeys.v11315, maskMove91)]⟩,
     ⟨(blockIndex 48), (blockIndex 269), mark48, mark269, template117, [
       (EN.Certificate.SharedKeys.v11409, maskMove91)]⟩,
     ⟨(blockIndex 48), (blockIndex 270), mark48, mark270, template117, [
       (EN.Certificate.SharedKeys.v11402, maskMove91)]⟩,
     ⟨(blockIndex 48), (blockIndex 272), mark48, mark272, template117, [
       (EN.Certificate.SharedKeys.v11415, maskMove91)]⟩,
     ⟨(blockIndex 48), (blockIndex 274), mark48, mark274, template142, [
       (EN.Certificate.SharedKeys.v11289, maskMove92)]⟩,
     ⟨(blockIndex 48), (blockIndex 275), mark48, mark275, template142, [
       (EN.Certificate.SharedKeys.v11456, maskMove92)]⟩,
     ⟨(blockIndex 48), (blockIndex 276), mark48, mark276, template142, [
       (EN.Certificate.SharedKeys.v11435, maskMove92)]⟩,
     ⟨(blockIndex 48), (blockIndex 278), mark48, mark278, template142, [
       (EN.Certificate.SharedKeys.v11409, maskMove92)]⟩,
     ⟨(blockIndex 48), (blockIndex 279), mark48, mark279, template142, [
       (EN.Certificate.SharedKeys.v11375, maskMove92)]⟩,
     ⟨(blockIndex 48), (blockIndex 281), mark48, mark281, template142, [
       (EN.Certificate.SharedKeys.v11328, maskMove92)]⟩,
     ⟨(blockIndex 48), (blockIndex 282), mark48, mark282, template142, [
       (EN.Certificate.SharedKeys.v11462, maskMove92)]⟩,
     ⟨(blockIndex 48), (blockIndex 284), mark48, mark284, template118, [
       (EN.Certificate.SharedKeys.v11625, maskMove94)]⟩,
     ⟨(blockIndex 48), (blockIndex 285), mark48, mark285, template118, [
       (EN.Certificate.SharedKeys.v11733, maskMove94)]⟩,
     ⟨(blockIndex 48), (blockIndex 286), mark48, mark286, template118, [
       (EN.Certificate.SharedKeys.v11694, maskMove94)]⟩] (by checked_rfl)

end Representatives1952

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives1984


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 288), mark48, mark288, template118, [
      (EN.Certificate.SharedKeys.v11650, maskMove94)]⟩,
     ⟨(blockIndex 48), (blockIndex 289), mark48, mark289, template118, [
       (EN.Certificate.SharedKeys.v11739, maskMove94)]⟩,
     ⟨(blockIndex 48), (blockIndex 290), mark48, mark290, template118, [
       (EN.Certificate.SharedKeys.v11712, maskMove95)]⟩,
     ⟨(blockIndex 48), (blockIndex 292), mark48, mark292, template118, [
       (EN.Certificate.SharedKeys.v11668, maskMove95)]⟩,
     ⟨(blockIndex 48), (blockIndex 293), mark48, mark293, template118, [
       (EN.Certificate.SharedKeys.v11744, maskMove94)]⟩,
     ⟨(blockIndex 48), (blockIndex 295), mark48, mark295, template119, [
       (EN.Certificate.SharedKeys.v11778, maskMove96)]⟩,
     ⟨(blockIndex 48), (blockIndex 296), mark48, mark296, template119, [
       (EN.Certificate.SharedKeys.v11789, maskMove96)]⟩,
     ⟨(blockIndex 48), (blockIndex 297), mark48, mark297, template119, [
       (EN.Certificate.SharedKeys.v11795, maskMove97)]⟩,
     ⟨(blockIndex 48), (blockIndex 299), mark48, mark299, template119, [
       (EN.Certificate.SharedKeys.v11801, maskMove96)]⟩,
     ⟨(blockIndex 48), (blockIndex 300), mark48, mark300, template119, [
       (EN.Certificate.SharedKeys.v11806, maskMove101)]⟩,
     ⟨(blockIndex 48), (blockIndex 302), mark48, mark302, template119, [
       (EN.Certificate.SharedKeys.v11811, maskMove96)]⟩,
     ⟨(blockIndex 48), (blockIndex 303), mark48, mark303, template119, [
       (EN.Certificate.SharedKeys.v11818, maskMove96)]⟩,
     ⟨(blockIndex 48), (blockIndex 305), mark48, mark305, template120, [
       (EN.Certificate.SharedKeys.v11843, maskMove102)]⟩,
     ⟨(blockIndex 48), (blockIndex 306), mark48, mark306, template120, [
       (EN.Certificate.SharedKeys.v11861, maskMove102)]⟩,
     ⟨(blockIndex 48), (blockIndex 307), mark48, mark307, template120, [
       (EN.Certificate.SharedKeys.v11866, maskMove103)]⟩,
     ⟨(blockIndex 48), (blockIndex 309), mark48, mark309, template120, [
       (EN.Certificate.SharedKeys.v11843, maskMove106)]⟩,
     ⟨(blockIndex 48), (blockIndex 310), mark48, mark310, template120, [
       (EN.Certificate.SharedKeys.v11871, maskMove102)]⟩,
     ⟨(blockIndex 48), (blockIndex 311), mark48, mark311, template120, [
       (EN.Certificate.SharedKeys.v11878, maskMove102)]⟩,
     ⟨(blockIndex 48), (blockIndex 313), mark48, mark313, template120, [
       (EN.Certificate.SharedKeys.v11871, maskMove106)]⟩,
     ⟨(blockIndex 48), (blockIndex 314), mark48, mark314, template120, [
       (EN.Certificate.SharedKeys.v11878, maskMove106)]⟩,
     ⟨(blockIndex 48), (blockIndex 316), mark48, mark316, template143, [
       (EN.Certificate.SharedKeys.v11849, maskMove109)]⟩,
     ⟨(blockIndex 48), (blockIndex 317), mark48, mark317, template143, [
       (EN.Certificate.SharedKeys.v11884, maskMove109)]⟩,
     ⟨(blockIndex 48), (blockIndex 318), mark48, mark318, template143, [
       (EN.Certificate.SharedKeys.v11890, maskMove110)]⟩,
     ⟨(blockIndex 48), (blockIndex 320), mark48, mark320, template143, [
       (EN.Certificate.SharedKeys.v11871, maskMove109)]⟩,
     ⟨(blockIndex 48), (blockIndex 321), mark48, mark321, template143, [
       (EN.Certificate.SharedKeys.v11877, maskMove110)]⟩,
     ⟨(blockIndex 48), (blockIndex 323), mark48, mark323, template143, [
       (EN.Certificate.SharedKeys.v11855, maskMove113)]⟩,
     ⟨(blockIndex 48), (blockIndex 324), mark48, mark324, template143, [
       (EN.Certificate.SharedKeys.v11896, maskMove109)]⟩,
     ⟨(blockIndex 48), (blockIndex 325), mark48, mark325, template143, [
       (EN.Certificate.SharedKeys.v11901, maskMove114)]⟩,
     ⟨(blockIndex 48), (blockIndex 327), mark48, mark327, template121, [
       (EN.Certificate.SharedKeys.v11914, maskMove116)]⟩,
     ⟨(blockIndex 48), (blockIndex 328), mark48, mark328, template121, [
       (EN.Certificate.SharedKeys.v11925, maskMove116)]⟩,
     ⟨(blockIndex 48), (blockIndex 329), mark48, mark329, template121, [
       (EN.Certificate.SharedKeys.v11930, maskMove117)]⟩,
     ⟨(blockIndex 48), (blockIndex 331), mark48, mark331, template121, [
       (EN.Certificate.SharedKeys.v11914, maskMove120)]⟩] (by checked_rfl)

end Representatives1984

namespace Representatives2016


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 48), (blockIndex 332), mark48, mark332, template121, [
      (EN.Certificate.SharedKeys.v11935, maskMove116)]⟩,
     ⟨(blockIndex 48), (blockIndex 333), mark48, mark333, template121, [
       (EN.Certificate.SharedKeys.v11940, maskMove124)]⟩,
     ⟨(blockIndex 48), (blockIndex 335), mark48, mark335, template121, [
       (EN.Certificate.SharedKeys.v11920, maskMove128)]⟩,
     ⟨(blockIndex 48), (blockIndex 336), mark48, mark336, template121, [
       (EN.Certificate.SharedKeys.v11935, maskMove120)]⟩,
     ⟨(blockIndex 48), (blockIndex 337), mark48, mark337, template121, [
       (EN.Certificate.SharedKeys.v11940, maskMove126)]⟩,
     ⟨(blockIndex 49), (blockIndex 49), mark49, mark49, template122, [
       (EN.Certificate.SharedKeys.v17751, maskMove167), (EN.Certificate.SharedKeys.v23632,
       maskMove533)]⟩,
     ⟨(blockIndex 49), (blockIndex 50), mark49, mark50, template123, [
       (EN.Certificate.SharedKeys.v07507, maskMove32)]⟩,
     ⟨(blockIndex 49), (blockIndex 51), mark49, mark51, template122, [
       (EN.Certificate.SharedKeys.v17755, maskMove167), (EN.Certificate.SharedKeys.v23633,
       maskMove533)]⟩,
     ⟨(blockIndex 49), (blockIndex 55), mark49, mark55, template122, [
       (EN.Certificate.SharedKeys.v17752, maskMove167), (EN.Certificate.SharedKeys.v23634,
       maskMove533)]⟩,
     ⟨(blockIndex 49), (blockIndex 56), mark49, mark56, template123, [
       (EN.Certificate.SharedKeys.v07519, maskMove32)]⟩,
     ⟨(blockIndex 49), (blockIndex 57), mark49, mark57, template122, [
       (EN.Certificate.SharedKeys.v17756, maskMove167), (EN.Certificate.SharedKeys.v23635,
       maskMove533)]⟩,
     ⟨(blockIndex 49), (blockIndex 60), mark49, mark60, template122, [
       (EN.Certificate.SharedKeys.v17753, maskMove168), (EN.Certificate.SharedKeys.v23636,
       maskMove534)]⟩,
     ⟨(blockIndex 49), (blockIndex 61), mark49, mark61, template124, [
       (EN.Certificate.SharedKeys.v19470, maskMove169), (EN.Certificate.SharedKeys.v23729,
       maskMove535)]⟩,
     ⟨(blockIndex 49), (blockIndex 62), mark49, mark62, template124, [
       (EN.Certificate.SharedKeys.v19466, maskMove169), (EN.Certificate.SharedKeys.v23737,
       maskMove535)]⟩,
     ⟨(blockIndex 49), (blockIndex 63), mark49, mark63, template124, [
       (EN.Certificate.SharedKeys.v19471, maskMove169), (EN.Certificate.SharedKeys.v23739,
       maskMove535)]⟩,
     ⟨(blockIndex 49), (blockIndex 65), mark49, mark65, template124, [
       (EN.Certificate.SharedKeys.v19472, maskMove169), (EN.Certificate.SharedKeys.v23738,
       maskMove535)]⟩,
     ⟨(blockIndex 49), (blockIndex 66), mark49, mark66, template124, [
       (EN.Certificate.SharedKeys.v19467, maskMove169), (EN.Certificate.SharedKeys.v23740,
       maskMove535)]⟩,
     ⟨(blockIndex 49), (blockIndex 67), mark49, mark67, template124, [
       (EN.Certificate.SharedKeys.v19473, maskMove169), (EN.Certificate.SharedKeys.v23741,
       maskMove535)]⟩,
     ⟨(blockIndex 49), (blockIndex 69), mark49, mark69, template124, [
       (EN.Certificate.SharedKeys.v19468, maskMove169), (EN.Certificate.SharedKeys.v23742,
       maskMove535)]⟩,
     ⟨(blockIndex 49), (blockIndex 70), mark49, mark70, template144, [
       (EN.Certificate.SharedKeys.v19477, maskMove175), (EN.Certificate.SharedKeys.v23732,
       maskMove538)]⟩,
     ⟨(blockIndex 49), (blockIndex 71), mark49, mark71, template144, [
       (EN.Certificate.SharedKeys.v19474, maskMove175), (EN.Certificate.SharedKeys.v23760,
       maskMove538)]⟩,
     ⟨(blockIndex 49), (blockIndex 72), mark49, mark72, template144, [
       (EN.Certificate.SharedKeys.v19480, maskMove175), (EN.Certificate.SharedKeys.v23761,
       maskMove538)]⟩,
     ⟨(blockIndex 49), (blockIndex 74), mark49, mark74, template144, [
       (EN.Certificate.SharedKeys.v19467, maskMove175), (EN.Certificate.SharedKeys.v23740,
       maskMove538)]⟩,
     ⟨(blockIndex 49), (blockIndex 75), mark49, mark75, template144, [
       (EN.Certificate.SharedKeys.v19478, maskMove175), (EN.Certificate.SharedKeys.v23754,
       maskMove538)]⟩,
     ⟨(blockIndex 49), (blockIndex 77), mark49, mark77, template144, [
       (EN.Certificate.SharedKeys.v19479, maskMove175), (EN.Certificate.SharedKeys.v23747,
       maskMove538)]⟩,
     ⟨(blockIndex 49), (blockIndex 78), mark49, mark78, template144, [
       (EN.Certificate.SharedKeys.v19475, maskMove175), (EN.Certificate.SharedKeys.v23762,
       maskMove538)]⟩,
     ⟨(blockIndex 49), (blockIndex 79), mark49, mark79, template125, [
       (EN.Certificate.SharedKeys.v20386, maskMove180), (EN.Certificate.SharedKeys.v23933,
       maskMove543)]⟩,
     ⟨(blockIndex 49), (blockIndex 80), mark49, mark80, template125, [
       (EN.Certificate.SharedKeys.v20391, maskMove180), (EN.Certificate.SharedKeys.v23937,
       maskMove543)]⟩,
     ⟨(blockIndex 49), (blockIndex 81), mark49, mark81, template125, [
       (EN.Certificate.SharedKeys.v20393, maskMove180), (EN.Certificate.SharedKeys.v23939,
       maskMove543)]⟩,
     ⟨(blockIndex 49), (blockIndex 83), mark49, mark83, template125, [
       (EN.Certificate.SharedKeys.v20392, maskMove180), (EN.Certificate.SharedKeys.v23938,
       maskMove543)]⟩,
     ⟨(blockIndex 49), (blockIndex 84), mark49, mark84, template125, [
       (EN.Certificate.SharedKeys.v20394, maskMove180), (EN.Certificate.SharedKeys.v23940,
       maskMove543)]⟩,
     ⟨(blockIndex 49), (blockIndex 85), mark49, mark85, template125, [
       (EN.Certificate.SharedKeys.v20396, maskMove180), (EN.Certificate.SharedKeys.v23942,
       maskMove543)]⟩] (by checked_rfl)

end Representatives2016

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2048


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 87), mark49, mark87, template125, [
      (EN.Certificate.SharedKeys.v20395, maskMove180), (EN.Certificate.SharedKeys.v23941,
      maskMove543)]⟩,
     ⟨(blockIndex 49), (blockIndex 88), mark49, mark88, template125, [
       (EN.Certificate.SharedKeys.v20397, maskMove180), (EN.Certificate.SharedKeys.v23943,
       maskMove543)]⟩,
     ⟨(blockIndex 49), (blockIndex 91), mark49, mark91, template127, [
       (EN.Certificate.SharedKeys.v07498, maskMove33)]⟩,
     ⟨(blockIndex 49), (blockIndex 92), mark49, mark92, template126, [
       (EN.Certificate.SharedKeys.v22483, maskMove205), (EN.Certificate.SharedKeys.v29682,
       maskMove572)]⟩,
     ⟨(blockIndex 49), (blockIndex 94), mark49, mark94, template126, [
       (EN.Certificate.SharedKeys.v22486, maskMove205), (EN.Certificate.SharedKeys.v29683,
       maskMove573)]⟩,
     ⟨(blockIndex 49), (blockIndex 95), mark49, mark95, template127, [
       (EN.Certificate.SharedKeys.v07504, maskMove33)]⟩,
     ⟨(blockIndex 49), (blockIndex 96), mark49, mark96, template126, [
       (EN.Certificate.SharedKeys.v22490, maskMove205), (EN.Certificate.SharedKeys.v29684,
       maskMove572)]⟩,
     ⟨(blockIndex 49), (blockIndex 97), mark49, mark97, template127, [
       (EN.Certificate.SharedKeys.v07511, maskMove33)]⟩,
     ⟨(blockIndex 49), (blockIndex 98), mark49, mark98, template126, [
       (EN.Certificate.SharedKeys.v22484, maskMove205), (EN.Certificate.SharedKeys.v29685,
       maskMove572)]⟩,
     ⟨(blockIndex 49), (blockIndex 100), mark49, mark100, template126, [
       (EN.Certificate.SharedKeys.v22487, maskMove205), (EN.Certificate.SharedKeys.v29686,
       maskMove572)]⟩,
     ⟨(blockIndex 49), (blockIndex 101), mark49, mark101, template127, [
       (EN.Certificate.SharedKeys.v07516, maskMove33)]⟩,
     ⟨(blockIndex 49), (blockIndex 102), mark49, mark102, template126, [
       (EN.Certificate.SharedKeys.v22491, maskMove205), (EN.Certificate.SharedKeys.v29687,
       maskMove572)]⟩,
     ⟨(blockIndex 49), (blockIndex 103), mark49, mark103, template126, [
       (EN.Certificate.SharedKeys.v22488, maskMove205), (EN.Certificate.SharedKeys.v29689,
       maskMove572)]⟩,
     ⟨(blockIndex 49), (blockIndex 104), mark49, mark104, template128, [
       (EN.Certificate.SharedKeys.v24802, maskMove208), (EN.Certificate.SharedKeys.v29756,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 105), mark49, mark105, template128, [
       (EN.Certificate.SharedKeys.v24811, maskMove208), (EN.Certificate.SharedKeys.v29775,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 106), mark49, mark106, template128, [
       (EN.Certificate.SharedKeys.v24812, maskMove208), (EN.Certificate.SharedKeys.v29776,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 107), mark49, mark107, template128, [
       (EN.Certificate.SharedKeys.v24814, maskMove208), (EN.Certificate.SharedKeys.v29777,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 108), mark49, mark108, template128, [
       (EN.Certificate.SharedKeys.v24813, maskMove208), (EN.Certificate.SharedKeys.v29766,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 109), mark49, mark109, template128, [
       (EN.Certificate.SharedKeys.v24815, maskMove208), (EN.Certificate.SharedKeys.v29778,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 110), mark49, mark110, template128, [
       (EN.Certificate.SharedKeys.v24816, maskMove208), (EN.Certificate.SharedKeys.v29779,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 111), mark49, mark111, template128, [
       (EN.Certificate.SharedKeys.v24817, maskMove208), (EN.Certificate.SharedKeys.v29780,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 112), mark49, mark112, template128, [
       (EN.Certificate.SharedKeys.v24819, maskMove208), (EN.Certificate.SharedKeys.v29782,
       maskMove574)]⟩,
     ⟨(blockIndex 49), (blockIndex 113), mark49, mark113, template145, [
       (EN.Certificate.SharedKeys.v24806, maskMove211), (EN.Certificate.SharedKeys.v29759,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 114), mark49, mark114, template145, [
       (EN.Certificate.SharedKeys.v24841, maskMove211), (EN.Certificate.SharedKeys.v29799,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 115), mark49, mark115, template145, [
       (EN.Certificate.SharedKeys.v24842, maskMove211), (EN.Certificate.SharedKeys.v29800,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 116), mark49, mark116, template145, [
       (EN.Certificate.SharedKeys.v24843, maskMove211), (EN.Certificate.SharedKeys.v29801,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 117), mark49, mark117, template145, [
       (EN.Certificate.SharedKeys.v24815, maskMove211), (EN.Certificate.SharedKeys.v29778,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 118), mark49, mark118, template145, [
       (EN.Certificate.SharedKeys.v24823, maskMove211), (EN.Certificate.SharedKeys.v29786,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 119), mark49, mark119, template145, [
       (EN.Certificate.SharedKeys.v24836, maskMove211), (EN.Certificate.SharedKeys.v29793,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 120), mark49, mark120, template145, [
       (EN.Certificate.SharedKeys.v24830, maskMove211), (EN.Certificate.SharedKeys.v29769,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 121), mark49, mark121, template145, [
       (EN.Certificate.SharedKeys.v24845, maskMove211), (EN.Certificate.SharedKeys.v29803,
       maskMove577)]⟩,
     ⟨(blockIndex 49), (blockIndex 122), mark49, mark122, template129, [
       (EN.Certificate.SharedKeys.v25334, maskMove214), (EN.Certificate.SharedKeys.v29944,
       maskMove580)]⟩] (by checked_rfl)

end Representatives2048

namespace Representatives2080


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 123), mark49, mark123, template129, [
      (EN.Certificate.SharedKeys.v25339, maskMove214), (EN.Certificate.SharedKeys.v29961,
      maskMove580)]⟩,
     ⟨(blockIndex 49), (blockIndex 124), mark49, mark124, template129, [
       (EN.Certificate.SharedKeys.v25340, maskMove214), (EN.Certificate.SharedKeys.v29962,
       maskMove580)]⟩,
     ⟨(blockIndex 49), (blockIndex 125), mark49, mark125, template129, [
       (EN.Certificate.SharedKeys.v25341, maskMove214), (EN.Certificate.SharedKeys.v29963,
       maskMove580)]⟩,
     ⟨(blockIndex 49), (blockIndex 126), mark49, mark126, template129, [
       (EN.Certificate.SharedKeys.v25340, maskMove215), (EN.Certificate.SharedKeys.v29951,
       maskMove580)]⟩,
     ⟨(blockIndex 49), (blockIndex 127), mark49, mark127, template129, [
       (EN.Certificate.SharedKeys.v25342, maskMove214), (EN.Certificate.SharedKeys.v29964,
       maskMove580)]⟩,
     ⟨(blockIndex 49), (blockIndex 128), mark49, mark128, template129, [
       (EN.Certificate.SharedKeys.v25343, maskMove214), (EN.Certificate.SharedKeys.v29965,
       maskMove580)]⟩,
     ⟨(blockIndex 49), (blockIndex 129), mark49, mark129, template129, [
       (EN.Certificate.SharedKeys.v25344, maskMove214), (EN.Certificate.SharedKeys.v29966,
       maskMove580)]⟩,
     ⟨(blockIndex 49), (blockIndex 130), mark49, mark130, template129, [
       (EN.Certificate.SharedKeys.v25343, maskMove215), (EN.Certificate.SharedKeys.v29955,
       maskMove581)]⟩,
     ⟨(blockIndex 49), (blockIndex 131), mark49, mark131, template129, [
       (EN.Certificate.SharedKeys.v25346, maskMove214), (EN.Certificate.SharedKeys.v29968,
       maskMove580)]⟩,
     ⟨(blockIndex 49), (blockIndex 132), mark49, mark132, template130, [
       (EN.Certificate.SharedKeys.v22816, maskMove245), (EN.Certificate.SharedKeys.v33120,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 133), mark49, mark133, template130, [
       (EN.Certificate.SharedKeys.v22809, maskMove245), (EN.Certificate.SharedKeys.v33127,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 134), mark49, mark134, template130, [
       (EN.Certificate.SharedKeys.v22813, maskMove245), (EN.Certificate.SharedKeys.v33128,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 135), mark49, mark135, template130, [
       (EN.Certificate.SharedKeys.v22817, maskMove245), (EN.Certificate.SharedKeys.v33129,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 136), mark49, mark136, template130, [
       (EN.Certificate.SharedKeys.v22810, maskMove245), (EN.Certificate.SharedKeys.v33130,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 137), mark49, mark137, template130, [
       (EN.Certificate.SharedKeys.v22814, maskMove245), (EN.Certificate.SharedKeys.v33131,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 138), mark49, mark138, template130, [
       (EN.Certificate.SharedKeys.v22818, maskMove245), (EN.Certificate.SharedKeys.v33132,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 139), mark49, mark139, template130, [
       (EN.Certificate.SharedKeys.v22811, maskMove245), (EN.Certificate.SharedKeys.v33133,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 140), mark49, mark140, template130, [
       (EN.Certificate.SharedKeys.v22815, maskMove245), (EN.Certificate.SharedKeys.v33135,
       maskMove611)]⟩,
     ⟨(blockIndex 49), (blockIndex 141), mark49, mark141, template131, [
       (EN.Certificate.SharedKeys.v26656, maskMove248), (EN.Certificate.SharedKeys.v33229,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 142), mark49, mark142, template131, [
       (EN.Certificate.SharedKeys.v26652, maskMove248), (EN.Certificate.SharedKeys.v33250,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 143), mark49, mark143, template131, [
       (EN.Certificate.SharedKeys.v26657, maskMove248), (EN.Certificate.SharedKeys.v33251,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 144), mark49, mark144, template131, [
       (EN.Certificate.SharedKeys.v26659, maskMove248), (EN.Certificate.SharedKeys.v33252,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 145), mark49, mark145, template131, [
       (EN.Certificate.SharedKeys.v26658, maskMove248), (EN.Certificate.SharedKeys.v33240,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 146), mark49, mark146, template131, [
       (EN.Certificate.SharedKeys.v26653, maskMove248), (EN.Certificate.SharedKeys.v33253,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 147), mark49, mark147, template131, [
       (EN.Certificate.SharedKeys.v26660, maskMove248), (EN.Certificate.SharedKeys.v33254,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 148), mark49, mark148, template131, [
       (EN.Certificate.SharedKeys.v26661, maskMove248), (EN.Certificate.SharedKeys.v33255,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 149), mark49, mark149, template131, [
       (EN.Certificate.SharedKeys.v26654, maskMove248), (EN.Certificate.SharedKeys.v33256,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 150), mark49, mark150, template131, [
       (EN.Certificate.SharedKeys.v26662, maskMove248), (EN.Certificate.SharedKeys.v33258,
       maskMove614)]⟩,
     ⟨(blockIndex 49), (blockIndex 151), mark49, mark151, template146, [
       (EN.Certificate.SharedKeys.v26666, maskMove254), (EN.Certificate.SharedKeys.v33232,
       maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 152), mark49, mark152, template146, [
       (EN.Certificate.SharedKeys.v26663, maskMove254), (EN.Certificate.SharedKeys.v33277,
       maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 153), mark49, mark153, template146, [
       (EN.Certificate.SharedKeys.v26670, maskMove254), (EN.Certificate.SharedKeys.v33278,
       maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 154), mark49, mark154, template146, [
       (EN.Certificate.SharedKeys.v26671, maskMove254), (EN.Certificate.SharedKeys.v33279,
       maskMove621)]⟩] (by checked_rfl)

end Representatives2080

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2112


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 155), mark49, mark155, template146, [
      (EN.Certificate.SharedKeys.v26653, maskMove254), (EN.Certificate.SharedKeys.v33253,
      maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 156), mark49, mark156, template146, [
       (EN.Certificate.SharedKeys.v26667, maskMove254), (EN.Certificate.SharedKeys.v33262,
       maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 157), mark49, mark157, template146, [
       (EN.Certificate.SharedKeys.v26669, maskMove254), (EN.Certificate.SharedKeys.v33270,
       maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 158), mark49, mark158, template146, [
       (EN.Certificate.SharedKeys.v26668, maskMove254), (EN.Certificate.SharedKeys.v33243,
       maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 159), mark49, mark159, template146, [
       (EN.Certificate.SharedKeys.v26664, maskMove254), (EN.Certificate.SharedKeys.v33280,
       maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 160), mark49, mark160, template146, [
       (EN.Certificate.SharedKeys.v26672, maskMove254), (EN.Certificate.SharedKeys.v33282,
       maskMove621)]⟩,
     ⟨(blockIndex 49), (blockIndex 161), mark49, mark161, template132, [
       (EN.Certificate.SharedKeys.v28958, maskMove256), (EN.Certificate.SharedKeys.v33879,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 162), mark49, mark162, template132, [
       (EN.Certificate.SharedKeys.v28965, maskMove256), (EN.Certificate.SharedKeys.v33898,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 163), mark49, mark163, template132, [
       (EN.Certificate.SharedKeys.v28967, maskMove256), (EN.Certificate.SharedKeys.v33899,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 164), mark49, mark164, template132, [
       (EN.Certificate.SharedKeys.v28968, maskMove256), (EN.Certificate.SharedKeys.v33900,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 165), mark49, mark165, template132, [
       (EN.Certificate.SharedKeys.v28966, maskMove256), (EN.Certificate.SharedKeys.v33887,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 166), mark49, mark166, template132, [
       (EN.Certificate.SharedKeys.v28969, maskMove256), (EN.Certificate.SharedKeys.v33901,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 167), mark49, mark167, template132, [
       (EN.Certificate.SharedKeys.v28971, maskMove256), (EN.Certificate.SharedKeys.v33902,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 168), mark49, mark168, template132, [
       (EN.Certificate.SharedKeys.v28972, maskMove256), (EN.Certificate.SharedKeys.v33903,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 169), mark49, mark169, template132, [
       (EN.Certificate.SharedKeys.v28970, maskMove256), (EN.Certificate.SharedKeys.v33891,
       maskMove624)]⟩,
     ⟨(blockIndex 49), (blockIndex 170), mark49, mark170, template132, [
       (EN.Certificate.SharedKeys.v28973, maskMove256), (EN.Certificate.SharedKeys.v33904,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 171), mark49, mark171, template132, [
       (EN.Certificate.SharedKeys.v28975, maskMove256), (EN.Certificate.SharedKeys.v33906,
       maskMove623)]⟩,
     ⟨(blockIndex 49), (blockIndex 255), mark49, mark255, template133, [
       (EN.Certificate.SharedKeys.v30308, maskMove348), (EN.Certificate.SharedKeys.v35895,
       maskMove707)]⟩,
     ⟨(blockIndex 49), (blockIndex 256), mark49, mark256, template133, [
       (EN.Certificate.SharedKeys.v30302, maskMove348), (EN.Certificate.SharedKeys.v35898,
       maskMove707)]⟩,
     ⟨(blockIndex 49), (blockIndex 257), mark49, mark257, template133, [
       (EN.Certificate.SharedKeys.v30305, maskMove348), (EN.Certificate.SharedKeys.v35899,
       maskMove707)]⟩,
     ⟨(blockIndex 49), (blockIndex 259), mark49, mark259, template133, [
       (EN.Certificate.SharedKeys.v30303, maskMove348), (EN.Certificate.SharedKeys.v35900,
       maskMove707)]⟩,
     ⟨(blockIndex 49), (blockIndex 260), mark49, mark260, template133, [
       (EN.Certificate.SharedKeys.v30306, maskMove348), (EN.Certificate.SharedKeys.v35901,
       maskMove707)]⟩,
     ⟨(blockIndex 49), (blockIndex 262), mark49, mark262, template133, [
       (EN.Certificate.SharedKeys.v30307, maskMove348), (EN.Certificate.SharedKeys.v35890,
       maskMove707)]⟩,
     ⟨(blockIndex 49), (blockIndex 264), mark49, mark264, template134, [
       (EN.Certificate.SharedKeys.v34865, maskMove352), (EN.Certificate.SharedKeys.v35937,
       maskMove712)]⟩,
     ⟨(blockIndex 49), (blockIndex 265), mark49, mark265, template134, [
       (EN.Certificate.SharedKeys.v34878, maskMove352), (EN.Certificate.SharedKeys.v35942,
       maskMove712)]⟩,
     ⟨(blockIndex 49), (blockIndex 266), mark49, mark266, template134, [
       (EN.Certificate.SharedKeys.v34879, maskMove352), (EN.Certificate.SharedKeys.v35943,
       maskMove712)]⟩,
     ⟨(blockIndex 49), (blockIndex 268), mark49, mark268, template134, [
       (EN.Certificate.SharedKeys.v34872, maskMove352), (EN.Certificate.SharedKeys.v35913,
       maskMove712)]⟩,
     ⟨(blockIndex 49), (blockIndex 269), mark49, mark269, template134, [
       (EN.Certificate.SharedKeys.v34880, maskMove352), (EN.Certificate.SharedKeys.v35944,
       maskMove712)]⟩,
     ⟨(blockIndex 49), (blockIndex 270), mark49, mark270, template134, [
       (EN.Certificate.SharedKeys.v34881, maskMove352), (EN.Certificate.SharedKeys.v35945,
       maskMove712)]⟩,
     ⟨(blockIndex 49), (blockIndex 272), mark49, mark272, template134, [
       (EN.Certificate.SharedKeys.v34882, maskMove352), (EN.Certificate.SharedKeys.v35929,
       maskMove712)]⟩,
     ⟨(blockIndex 49), (blockIndex 274), mark49, mark274, template147, [
       (EN.Certificate.SharedKeys.v34867, maskMove360), (EN.Certificate.SharedKeys.v35939,
       maskMove720)]⟩,
     ⟨(blockIndex 49), (blockIndex 275), mark49, mark275, template147, [
       (EN.Certificate.SharedKeys.v34892, maskMove360), (EN.Certificate.SharedKeys.v35953,
       maskMove720)]⟩] (by checked_rfl)

end Representatives2112

namespace Representatives2144


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 276), mark49, mark276, template147, [
      (EN.Certificate.SharedKeys.v34893, maskMove360), (EN.Certificate.SharedKeys.v35954,
      maskMove720)]⟩,
     ⟨(blockIndex 49), (blockIndex 278), mark49, mark278, template147, [
       (EN.Certificate.SharedKeys.v34880, maskMove360), (EN.Certificate.SharedKeys.v35944,
       maskMove720)]⟩,
     ⟨(blockIndex 49), (blockIndex 279), mark49, mark279, template147, [
       (EN.Certificate.SharedKeys.v34886, maskMove360), (EN.Certificate.SharedKeys.v35949,
       maskMove720)]⟩,
     ⟨(blockIndex 49), (blockIndex 281), mark49, mark281, template147, [
       (EN.Certificate.SharedKeys.v34874, maskMove360), (EN.Certificate.SharedKeys.v35915,
       maskMove720)]⟩,
     ⟨(blockIndex 49), (blockIndex 282), mark49, mark282, template147, [
       (EN.Certificate.SharedKeys.v34894, maskMove360), (EN.Certificate.SharedKeys.v35932,
       maskMove720)]⟩,
     ⟨(blockIndex 49), (blockIndex 284), mark49, mark284, template135, [
       (EN.Certificate.SharedKeys.v35165, maskMove364), (EN.Certificate.SharedKeys.v35984,
       maskMove724)]⟩,
     ⟨(blockIndex 49), (blockIndex 285), mark49, mark285, template135, [
       (EN.Certificate.SharedKeys.v35177, maskMove364), (EN.Certificate.SharedKeys.v35987,
       maskMove724)]⟩,
     ⟨(blockIndex 49), (blockIndex 286), mark49, mark286, template135, [
       (EN.Certificate.SharedKeys.v35178, maskMove364), (EN.Certificate.SharedKeys.v35988,
       maskMove724)]⟩,
     ⟨(blockIndex 49), (blockIndex 288), mark49, mark288, template135, [
       (EN.Certificate.SharedKeys.v35170, maskMove364), (EN.Certificate.SharedKeys.v35965,
       maskMove724)]⟩,
     ⟨(blockIndex 49), (blockIndex 289), mark49, mark289, template135, [
       (EN.Certificate.SharedKeys.v35179, maskMove364), (EN.Certificate.SharedKeys.v35989,
       maskMove724)]⟩,
     ⟨(blockIndex 49), (blockIndex 290), mark49, mark290, template135, [
       (EN.Certificate.SharedKeys.v35180, maskMove364), (EN.Certificate.SharedKeys.v35990,
       maskMove724)]⟩,
     ⟨(blockIndex 49), (blockIndex 292), mark49, mark292, template135, [
       (EN.Certificate.SharedKeys.v35173, maskMove365), (EN.Certificate.SharedKeys.v35967,
       maskMove726)]⟩,
     ⟨(blockIndex 49), (blockIndex 293), mark49, mark293, template135, [
       (EN.Certificate.SharedKeys.v35181, maskMove364), (EN.Certificate.SharedKeys.v35979,
       maskMove724)]⟩,
     ⟨(blockIndex 49), (blockIndex 295), mark49, mark295, template136, [
       (EN.Certificate.SharedKeys.v30638, maskMove392), (EN.Certificate.SharedKeys.v36019,
       maskMove767)]⟩,
     ⟨(blockIndex 49), (blockIndex 296), mark49, mark296, template136, [
       (EN.Certificate.SharedKeys.v30631, maskMove392), (EN.Certificate.SharedKeys.v36022,
       maskMove767)]⟩,
     ⟨(blockIndex 49), (blockIndex 297), mark49, mark297, template136, [
       (EN.Certificate.SharedKeys.v30635, maskMove392), (EN.Certificate.SharedKeys.v36023,
       maskMove767)]⟩,
     ⟨(blockIndex 49), (blockIndex 299), mark49, mark299, template136, [
       (EN.Certificate.SharedKeys.v30632, maskMove392), (EN.Certificate.SharedKeys.v36024,
       maskMove767)]⟩,
     ⟨(blockIndex 49), (blockIndex 300), mark49, mark300, template136, [
       (EN.Certificate.SharedKeys.v30636, maskMove392), (EN.Certificate.SharedKeys.v36025,
       maskMove767)]⟩,
     ⟨(blockIndex 49), (blockIndex 302), mark49, mark302, template136, [
       (EN.Certificate.SharedKeys.v30633, maskMove392), (EN.Certificate.SharedKeys.v36002,
       maskMove767)]⟩,
     ⟨(blockIndex 49), (blockIndex 303), mark49, mark303, template136, [
       (EN.Certificate.SharedKeys.v30637, maskMove392), (EN.Certificate.SharedKeys.v36014,
       maskMove767)]⟩,
     ⟨(blockIndex 49), (blockIndex 305), mark49, mark305, template137, [
       (EN.Certificate.SharedKeys.v35642, maskMove396), (EN.Certificate.SharedKeys.v36071,
       maskMove772)]⟩,
     ⟨(blockIndex 49), (blockIndex 306), mark49, mark306, template137, [
       (EN.Certificate.SharedKeys.v35649, maskMove396), (EN.Certificate.SharedKeys.v36076,
       maskMove772)]⟩,
     ⟨(blockIndex 49), (blockIndex 307), mark49, mark307, template137, [
       (EN.Certificate.SharedKeys.v35650, maskMove396), (EN.Certificate.SharedKeys.v36077,
       maskMove772)]⟩,
     ⟨(blockIndex 49), (blockIndex 309), mark49, mark309, template137, [
       (EN.Certificate.SharedKeys.v35642, maskMove397), (EN.Certificate.SharedKeys.v36038,
       maskMove772)]⟩,
     ⟨(blockIndex 49), (blockIndex 310), mark49, mark310, template137, [
       (EN.Certificate.SharedKeys.v35651, maskMove396), (EN.Certificate.SharedKeys.v36078,
       maskMove772)]⟩,
     ⟨(blockIndex 49), (blockIndex 311), mark49, mark311, template137, [
       (EN.Certificate.SharedKeys.v35652, maskMove396), (EN.Certificate.SharedKeys.v36079,
       maskMove772)]⟩,
     ⟨(blockIndex 49), (blockIndex 313), mark49, mark313, template137, [
       (EN.Certificate.SharedKeys.v35651, maskMove397), (EN.Certificate.SharedKeys.v36047,
       maskMove772)]⟩,
     ⟨(blockIndex 49), (blockIndex 314), mark49, mark314, template137, [
       (EN.Certificate.SharedKeys.v35652, maskMove397), (EN.Certificate.SharedKeys.v36063,
       maskMove772)]⟩,
     ⟨(blockIndex 49), (blockIndex 316), mark49, mark316, template148, [
       (EN.Certificate.SharedKeys.v35644, maskMove404), (EN.Certificate.SharedKeys.v36073,
       maskMove783)]⟩,
     ⟨(blockIndex 49), (blockIndex 317), mark49, mark317, template148, [
       (EN.Certificate.SharedKeys.v35660, maskMove404), (EN.Certificate.SharedKeys.v36087,
       maskMove783)]⟩,
     ⟨(blockIndex 49), (blockIndex 318), mark49, mark318, template148, [
       (EN.Certificate.SharedKeys.v35661, maskMove404), (EN.Certificate.SharedKeys.v36088,
       maskMove783)]⟩,
     ⟨(blockIndex 49), (blockIndex 320), mark49, mark320, template148, [
       (EN.Certificate.SharedKeys.v35651, maskMove404), (EN.Certificate.SharedKeys.v36078,
       maskMove783)]⟩] (by checked_rfl)

end Representatives2144

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2176


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 49), (blockIndex 321), mark49, mark321, template148, [
      (EN.Certificate.SharedKeys.v35656, maskMove404), (EN.Certificate.SharedKeys.v36083,
      maskMove783)]⟩,
     ⟨(blockIndex 49), (blockIndex 323), mark49, mark323, template148, [
       (EN.Certificate.SharedKeys.v35646, maskMove406), (EN.Certificate.SharedKeys.v36040,
       maskMove783)]⟩,
     ⟨(blockIndex 49), (blockIndex 324), mark49, mark324, template148, [
       (EN.Certificate.SharedKeys.v35662, maskMove404), (EN.Certificate.SharedKeys.v36049,
       maskMove783)]⟩,
     ⟨(blockIndex 49), (blockIndex 325), mark49, mark325, template148, [
       (EN.Certificate.SharedKeys.v35663, maskMove404), (EN.Certificate.SharedKeys.v36066,
       maskMove783)]⟩,
     ⟨(blockIndex 49), (blockIndex 327), mark49, mark327, template138, [
       (EN.Certificate.SharedKeys.v35865, maskMove409), (EN.Certificate.SharedKeys.v36126,
       maskMove789)]⟩,
     ⟨(blockIndex 49), (blockIndex 328), mark49, mark328, template138, [
       (EN.Certificate.SharedKeys.v35870, maskMove409), (EN.Certificate.SharedKeys.v36129,
       maskMove789)]⟩,
     ⟨(blockIndex 49), (blockIndex 329), mark49, mark329, template138, [
       (EN.Certificate.SharedKeys.v35871, maskMove409), (EN.Certificate.SharedKeys.v36130,
       maskMove789)]⟩,
     ⟨(blockIndex 49), (blockIndex 331), mark49, mark331, template138, [
       (EN.Certificate.SharedKeys.v35865, maskMove410), (EN.Certificate.SharedKeys.v36100,
       maskMove789)]⟩,
     ⟨(blockIndex 49), (blockIndex 332), mark49, mark332, template138, [
       (EN.Certificate.SharedKeys.v35872, maskMove409), (EN.Certificate.SharedKeys.v36131,
       maskMove789)]⟩,
     ⟨(blockIndex 49), (blockIndex 333), mark49, mark333, template138, [
       (EN.Certificate.SharedKeys.v35873, maskMove409), (EN.Certificate.SharedKeys.v36132,
       maskMove789)]⟩,
     ⟨(blockIndex 49), (blockIndex 335), mark49, mark335, template138, [
       (EN.Certificate.SharedKeys.v35867, maskMove413), (EN.Certificate.SharedKeys.v36102,
       maskMove791)]⟩,
     ⟨(blockIndex 49), (blockIndex 336), mark49, mark336, template138, [
       (EN.Certificate.SharedKeys.v35872, maskMove410), (EN.Certificate.SharedKeys.v36109,
       maskMove789)]⟩,
     ⟨(blockIndex 49), (blockIndex 337), mark49, mark337, template138, [
       (EN.Certificate.SharedKeys.v35873, maskMove410), (EN.Certificate.SharedKeys.v36121,
       maskMove789)]⟩,
     ⟨(blockIndex 50), (blockIndex 50), mark50, mark50, template105, [
       (EN.Certificate.SharedKeys.v01777, maskMove4)]⟩,
     ⟨(blockIndex 50), (blockIndex 51), mark50, mark51, template106, [
       (EN.Certificate.SharedKeys.v07532, maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 52), mark50, mark52, template105, [
       (EN.Certificate.SharedKeys.v01793, maskMove5)]⟩,
     ⟨(blockIndex 50), (blockIndex 53), mark50, mark53, template106, [
       (EN.Certificate.SharedKeys.v07538, maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 56), mark50, mark56, template105, [
       (EN.Certificate.SharedKeys.v01809, maskMove4)]⟩,
     ⟨(blockIndex 50), (blockIndex 57), mark50, mark57, template106, [
       (EN.Certificate.SharedKeys.v07545, maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 58), mark50, mark58, template105, [
       (EN.Certificate.SharedKeys.v01821, maskMove4)]⟩,
     ⟨(blockIndex 50), (blockIndex 59), mark50, mark59, template106, [
       (EN.Certificate.SharedKeys.v07550, maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 60), mark50, mark60, template106, [
       (EN.Certificate.SharedKeys.v07556, maskMove32)]⟩,
     ⟨(blockIndex 50), (blockIndex 61), mark50, mark61, template107, [
       (EN.Certificate.SharedKeys.v07889, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 62), mark50, mark62, template107, [
       (EN.Certificate.SharedKeys.v07927, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 63), mark50, mark63, template107, [
       (EN.Certificate.SharedKeys.v07985, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 64), mark50, mark64, template107, [
       (EN.Certificate.SharedKeys.v07991, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 65), mark50, mark65, template107, [
       (EN.Certificate.SharedKeys.v07959, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 66), mark50, mark66, template107, [
       (EN.Certificate.SharedKeys.v07998, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 67), mark50, mark67, template107, [
       (EN.Certificate.SharedKeys.v08005, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 68), mark50, mark68, template107, [
       (EN.Certificate.SharedKeys.v08012, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 69), mark50, mark69, template107, [
       (EN.Certificate.SharedKeys.v08019, maskMove35)]⟩,
     ⟨(blockIndex 50), (blockIndex 70), mark50, mark70, template139, [
       (EN.Certificate.SharedKeys.v07902, maskMove36)]⟩] (by checked_rfl)

end Representatives2176

namespace Representatives2208


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 71), mark50, mark71, template139, [
      (EN.Certificate.SharedKeys.v08032, maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 72), mark50, mark72, template139, [
       (EN.Certificate.SharedKeys.v08045, maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 73), mark50, mark73, template139, [
       (EN.Certificate.SharedKeys.v08051, maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 74), mark50, mark74, template139, [
       (EN.Certificate.SharedKeys.v07940, maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 75), mark50, mark75, template139, [
       (EN.Certificate.SharedKeys.v08005, maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 76), mark50, mark76, template139, [
       (EN.Certificate.SharedKeys.v08012, maskMove37)]⟩,
     ⟨(blockIndex 50), (blockIndex 77), mark50, mark77, template139, [
       (EN.Certificate.SharedKeys.v07972, maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 78), mark50, mark78, template139, [
       (EN.Certificate.SharedKeys.v08058, maskMove36)]⟩,
     ⟨(blockIndex 50), (blockIndex 79), mark50, mark79, template108, [
       (EN.Certificate.SharedKeys.v08150, maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 80), mark50, mark80, template108, [
       (EN.Certificate.SharedKeys.v08172, maskMove38)]⟩,
     ⟨(blockIndex 50), (blockIndex 81), mark50, mark81, template108, [
       (EN.Certificate.SharedKeys.v08200, maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 82), mark50, mark82, template108, [
       (EN.Certificate.SharedKeys.v08205, maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 83), mark50, mark83, template108, [
       (EN.Certificate.SharedKeys.v08171, maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 84), mark50, mark84, template108, [
       (EN.Certificate.SharedKeys.v08188, maskMove40)]⟩,
     ⟨(blockIndex 50), (blockIndex 85), mark50, mark85, template108, [
       (EN.Certificate.SharedKeys.v08211, maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 86), mark50, mark86, template108, [
       (EN.Certificate.SharedKeys.v08215, maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 87), mark50, mark87, template108, [
       (EN.Certificate.SharedKeys.v08187, maskMove41)]⟩,
     ⟨(blockIndex 50), (blockIndex 88), mark50, mark88, template108, [
       (EN.Certificate.SharedKeys.v08220, maskMove39)]⟩,
     ⟨(blockIndex 50), (blockIndex 91), mark50, mark91, template109, [
       (EN.Certificate.SharedKeys.v01797, maskMove0)]⟩,
     ⟨(blockIndex 50), (blockIndex 92), mark50, mark92, template110, [
       (EN.Certificate.SharedKeys.v07505, maskMove42)]⟩,
     ⟨(blockIndex 50), (blockIndex 95), mark50, mark95, template109, [
       (EN.Certificate.SharedKeys.v01795, maskMove5)]⟩,
     ⟨(blockIndex 50), (blockIndex 96), mark50, mark96, template110, [
       (EN.Certificate.SharedKeys.v07504, maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 97), mark50, mark97, template109, [
       (EN.Certificate.SharedKeys.v01825, maskMove2)]⟩,
     ⟨(blockIndex 50), (blockIndex 98), mark50, mark98, template110, [
       (EN.Certificate.SharedKeys.v07517, maskMove42)]⟩,
     ⟨(blockIndex 50), (blockIndex 101), mark50, mark101, template109, [
       (EN.Certificate.SharedKeys.v01823, maskMove11)]⟩,
     ⟨(blockIndex 50), (blockIndex 102), mark50, mark102, template110, [
       (EN.Certificate.SharedKeys.v07516, maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 103), mark50, mark103, template110, [
       (EN.Certificate.SharedKeys.v07523, maskMove43)]⟩,
     ⟨(blockIndex 50), (blockIndex 104), mark50, mark104, template111, [
       (EN.Certificate.SharedKeys.v07874, maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 105), mark50, mark105, template111, [
       (EN.Certificate.SharedKeys.v07925, maskMove46)]⟩,
     ⟨(blockIndex 50), (blockIndex 106), mark50, mark106, template111, [
       (EN.Certificate.SharedKeys.v07912, maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 107), mark50, mark107, template111, [
       (EN.Certificate.SharedKeys.v07924, maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 108), mark50, mark108, template111, [
       (EN.Certificate.SharedKeys.v07918, maskMove47)]⟩] (by checked_rfl)

end Representatives2208

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2240


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 109), mark50, mark109, template111, [
      (EN.Certificate.SharedKeys.v07938, maskMove46)]⟩,
     ⟨(blockIndex 50), (blockIndex 110), mark50, mark110, template111, [
       (EN.Certificate.SharedKeys.v07931, maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 111), mark50, mark111, template111, [
       (EN.Certificate.SharedKeys.v07937, maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 112), mark50, mark112, template111, [
       (EN.Certificate.SharedKeys.v07944, maskMove47)]⟩,
     ⟨(blockIndex 50), (blockIndex 113), mark50, mark113, template140, [
       (EN.Certificate.SharedKeys.v07893, maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 114), mark50, mark114, template140, [
       (EN.Certificate.SharedKeys.v08030, maskMove48)]⟩,
     ⟨(blockIndex 50), (blockIndex 115), mark50, mark115, template140, [
       (EN.Certificate.SharedKeys.v08023, maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 116), mark50, mark116, template140, [
       (EN.Certificate.SharedKeys.v08029, maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 117), mark50, mark117, template140, [
       (EN.Certificate.SharedKeys.v07996, maskMove48)]⟩,
     ⟨(blockIndex 50), (blockIndex 118), mark50, mark118, template140, [
       (EN.Certificate.SharedKeys.v07931, maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 119), mark50, mark119, template140, [
       (EN.Certificate.SharedKeys.v07995, maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 120), mark50, mark120, template140, [
       (EN.Certificate.SharedKeys.v07963, maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 121), mark50, mark121, template140, [
       (EN.Certificate.SharedKeys.v08036, maskMove49)]⟩,
     ⟨(blockIndex 50), (blockIndex 122), mark50, mark122, template112, [
       (EN.Certificate.SharedKeys.v08142, maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 123), mark50, mark123, template112, [
       (EN.Certificate.SharedKeys.v08170, maskMove50)]⟩,
     ⟨(blockIndex 50), (blockIndex 124), mark50, mark124, template112, [
       (EN.Certificate.SharedKeys.v08158, maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 125), mark50, mark125, template112, [
       (EN.Certificate.SharedKeys.v08169, maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 126), mark50, mark126, template112, [
       (EN.Certificate.SharedKeys.v08164, maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 127), mark50, mark127, template112, [
       (EN.Certificate.SharedKeys.v08186, maskMove50)]⟩,
     ⟨(blockIndex 50), (blockIndex 128), mark50, mark128, template112, [
       (EN.Certificate.SharedKeys.v08176, maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 129), mark50, mark129, template112, [
       (EN.Certificate.SharedKeys.v08185, maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 130), mark50, mark130, template112, [
       (EN.Certificate.SharedKeys.v08181, maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 131), mark50, mark131, template112, [
       (EN.Certificate.SharedKeys.v08192, maskMove52)]⟩,
     ⟨(blockIndex 50), (blockIndex 132), mark50, mark132, template113, [
       (EN.Certificate.SharedKeys.v10978, maskMove58)]⟩,
     ⟨(blockIndex 50), (blockIndex 133), mark50, mark133, template113, [
       (EN.Certificate.SharedKeys.v11004, maskMove58)]⟩,
     ⟨(blockIndex 50), (blockIndex 134), mark50, mark134, template113, [
       (EN.Certificate.SharedKeys.v10997, maskMove58)]⟩,
     ⟨(blockIndex 50), (blockIndex 135), mark50, mark135, template113, [
       (EN.Certificate.SharedKeys.v11010, maskMove58)]⟩,
     ⟨(blockIndex 50), (blockIndex 136), mark50, mark136, template113, [
       (EN.Certificate.SharedKeys.v11023, maskMove58)]⟩,
     ⟨(blockIndex 50), (blockIndex 137), mark50, mark137, template113, [
       (EN.Certificate.SharedKeys.v11017, maskMove58)]⟩,
     ⟨(blockIndex 50), (blockIndex 138), mark50, mark138, template113, [
       (EN.Certificate.SharedKeys.v11028, maskMove58)]⟩,
     ⟨(blockIndex 50), (blockIndex 139), mark50, mark139, template113, [
       (EN.Certificate.SharedKeys.v11042, maskMove58)]⟩,
     ⟨(blockIndex 50), (blockIndex 140), mark50, mark140, template113, [
       (EN.Certificate.SharedKeys.v11035, maskMove58)]⟩] (by checked_rfl)

end Representatives2240

namespace Representatives2272


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 141), mark50, mark141, template114, [
      (EN.Certificate.SharedKeys.v11270, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 142), mark50, mark142, template114, [
       (EN.Certificate.SharedKeys.v11349, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 143), mark50, mark143, template114, [
       (EN.Certificate.SharedKeys.v11342, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 144), mark50, mark144, template114, [
       (EN.Certificate.SharedKeys.v11355, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 145), mark50, mark145, template114, [
       (EN.Certificate.SharedKeys.v11309, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 146), mark50, mark146, template114, [
       (EN.Certificate.SharedKeys.v11369, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 147), mark50, mark147, template114, [
       (EN.Certificate.SharedKeys.v11362, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 148), mark50, mark148, template114, [
       (EN.Certificate.SharedKeys.v11376, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 149), mark50, mark149, template114, [
       (EN.Certificate.SharedKeys.v11390, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 150), mark50, mark150, template114, [
       (EN.Certificate.SharedKeys.v11383, maskMove62)]⟩,
     ⟨(blockIndex 50), (blockIndex 151), mark50, mark151, template141, [
       (EN.Certificate.SharedKeys.v11283, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 152), mark50, mark152, template141, [
       (EN.Certificate.SharedKeys.v11430, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 153), mark50, mark153, template141, [
       (EN.Certificate.SharedKeys.v11423, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 154), mark50, mark154, template141, [
       (EN.Certificate.SharedKeys.v11436, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 155), mark50, mark155, template141, [
       (EN.Certificate.SharedKeys.v11370, maskMove63)]⟩,
     ⟨(blockIndex 50), (blockIndex 156), mark50, mark156, template141, [
       (EN.Certificate.SharedKeys.v11362, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 157), mark50, mark157, template141, [
       (EN.Certificate.SharedKeys.v11403, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 158), mark50, mark158, template141, [
       (EN.Certificate.SharedKeys.v11322, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 159), mark50, mark159, template141, [
       (EN.Certificate.SharedKeys.v11450, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 160), mark50, mark160, template141, [
       (EN.Certificate.SharedKeys.v11443, maskMove64)]⟩,
     ⟨(blockIndex 50), (blockIndex 161), mark50, mark161, template115, [
       (EN.Certificate.SharedKeys.v11619, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 162), mark50, mark162, template115, [
       (EN.Certificate.SharedKeys.v11689, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 163), mark50, mark163, template115, [
       (EN.Certificate.SharedKeys.v11682, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 164), mark50, mark164, template115, [
       (EN.Certificate.SharedKeys.v11695, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 165), mark50, mark165, template115, [
       (EN.Certificate.SharedKeys.v11644, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 166), mark50, mark166, template115, [
       (EN.Certificate.SharedKeys.v11708, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 167), mark50, mark167, template115, [
       (EN.Certificate.SharedKeys.v11702, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 168), mark50, mark168, template115, [
       (EN.Certificate.SharedKeys.v11713, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 169), mark50, mark169, template115, [
       (EN.Certificate.SharedKeys.v11662, maskMove68)]⟩,
     ⟨(blockIndex 50), (blockIndex 170), mark50, mark170, template115, [
       (EN.Certificate.SharedKeys.v11727, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 171), mark50, mark171, template115, [
       (EN.Certificate.SharedKeys.v11720, maskMove66)]⟩,
     ⟨(blockIndex 50), (blockIndex 175), mark50, mark175, template149, [
       (EN.Certificate.SharedKeys.v07536, maskMove69)]⟩] (by checked_rfl)

end Representatives2272

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2304


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 176), mark50, mark176, template150, [
      (EN.Certificate.SharedKeys.v01778, maskMove2)]⟩,
     ⟨(blockIndex 50), (blockIndex 177), mark50, mark177, template149, [
       (EN.Certificate.SharedKeys.v07529, maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 181), mark50, mark181, template149, [
       (EN.Certificate.SharedKeys.v07548, maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 182), mark50, mark182, template150, [
       (EN.Certificate.SharedKeys.v01810, maskMove2)]⟩,
     ⟨(blockIndex 50), (blockIndex 183), mark50, mark183, template149, [
       (EN.Certificate.SharedKeys.v07542, maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 186), mark50, mark186, template149, [
       (EN.Certificate.SharedKeys.v07553, maskMove69)]⟩,
     ⟨(blockIndex 50), (blockIndex 187), mark50, mark187, template151, [
       (EN.Certificate.SharedKeys.v07886, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 188), mark50, mark188, template151, [
       (EN.Certificate.SharedKeys.v07989, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 189), mark50, mark189, template151, [
       (EN.Certificate.SharedKeys.v07982, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 190), mark50, mark190, template151, [
       (EN.Certificate.SharedKeys.v07924, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 191), mark50, mark191, template151, [
       (EN.Certificate.SharedKeys.v07956, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 192), mark50, mark192, template151, [
       (EN.Certificate.SharedKeys.v08009, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 193), mark50, mark193, template151, [
       (EN.Certificate.SharedKeys.v08002, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 194), mark50, mark194, template151, [
       (EN.Certificate.SharedKeys.v07995, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 195), mark50, mark195, template151, [
       (EN.Certificate.SharedKeys.v08016, maskMove70)]⟩,
     ⟨(blockIndex 50), (blockIndex 196), mark50, mark196, template152, [
       (EN.Certificate.SharedKeys.v07899, maskMove72)]⟩,
     ⟨(blockIndex 50), (blockIndex 197), mark50, mark197, template152, [
       (EN.Certificate.SharedKeys.v08049, maskMove72)]⟩,
     ⟨(blockIndex 50), (blockIndex 198), mark50, mark198, template152, [
       (EN.Certificate.SharedKeys.v08042, maskMove72)]⟩,
     ⟨(blockIndex 50), (blockIndex 199), mark50, mark199, template152, [
       (EN.Certificate.SharedKeys.v08029, maskMove72)]⟩,
     ⟨(blockIndex 50), (blockIndex 200), mark50, mark200, template152, [
       (EN.Certificate.SharedKeys.v08010, maskMove71)]⟩,
     ⟨(blockIndex 50), (blockIndex 201), mark50, mark201, template152, [
       (EN.Certificate.SharedKeys.v08002, maskMove72)]⟩,
     ⟨(blockIndex 50), (blockIndex 202), mark50, mark202, template152, [
       (EN.Certificate.SharedKeys.v07937, maskMove72)]⟩,
     ⟨(blockIndex 50), (blockIndex 203), mark50, mark203, template152, [
       (EN.Certificate.SharedKeys.v07969, maskMove72)]⟩,
     ⟨(blockIndex 50), (blockIndex 204), mark50, mark204, template152, [
       (EN.Certificate.SharedKeys.v08055, maskMove72)]⟩,
     ⟨(blockIndex 50), (blockIndex 205), mark50, mark205, template153, [
       (EN.Certificate.SharedKeys.v08148, maskMove73)]⟩,
     ⟨(blockIndex 50), (blockIndex 206), mark50, mark206, template153, [
       (EN.Certificate.SharedKeys.v08204, maskMove73)]⟩,
     ⟨(blockIndex 50), (blockIndex 207), mark50, mark207, template153, [
       (EN.Certificate.SharedKeys.v08198, maskMove73)]⟩,
     ⟨(blockIndex 50), (blockIndex 208), mark50, mark208, template153, [
       (EN.Certificate.SharedKeys.v08169, maskMove73)]⟩,
     ⟨(blockIndex 50), (blockIndex 209), mark50, mark209, template153, [
       (EN.Certificate.SharedKeys.v08169, maskMove74)]⟩,
     ⟨(blockIndex 50), (blockIndex 210), mark50, mark210, template153, [
       (EN.Certificate.SharedKeys.v08214, maskMove73)]⟩,
     ⟨(blockIndex 50), (blockIndex 211), mark50, mark211, template153, [
       (EN.Certificate.SharedKeys.v08209, maskMove73)]⟩,
     ⟨(blockIndex 50), (blockIndex 212), mark50, mark212, template153, [
       (EN.Certificate.SharedKeys.v08185, maskMove75)]⟩] (by checked_rfl)

end Representatives2304

namespace Representatives2336


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 213), mark50, mark213, template153, [
      (EN.Certificate.SharedKeys.v08185, maskMove76)]⟩,
     ⟨(blockIndex 50), (blockIndex 214), mark50, mark214, template153, [
       (EN.Certificate.SharedKeys.v08218, maskMove73)]⟩,
     ⟨(blockIndex 50), (blockIndex 215), mark50, mark215, template154, [
       (EN.Certificate.SharedKeys.v10985, maskMove78)]⟩,
     ⟨(blockIndex 50), (blockIndex 216), mark50, mark216, template154, [
       (EN.Certificate.SharedKeys.v11011, maskMove77)]⟩,
     ⟨(blockIndex 50), (blockIndex 217), mark50, mark217, template154, [
       (EN.Certificate.SharedKeys.v11049, maskMove78)]⟩,
     ⟨(blockIndex 50), (blockIndex 218), mark50, mark218, template154, [
       (EN.Certificate.SharedKeys.v11010, maskMove78)]⟩,
     ⟨(blockIndex 50), (blockIndex 219), mark50, mark219, template154, [
       (EN.Certificate.SharedKeys.v11029, maskMove79)]⟩,
     ⟨(blockIndex 50), (blockIndex 220), mark50, mark220, template154, [
       (EN.Certificate.SharedKeys.v11055, maskMove78)]⟩,
     ⟨(blockIndex 50), (blockIndex 221), mark50, mark221, template154, [
       (EN.Certificate.SharedKeys.v11028, maskMove80)]⟩,
     ⟨(blockIndex 50), (blockIndex 222), mark50, mark222, template154, [
       (EN.Certificate.SharedKeys.v11061, maskMove77)]⟩,
     ⟨(blockIndex 50), (blockIndex 223), mark50, mark223, template154, [
       (EN.Certificate.SharedKeys.v11060, maskMove78)]⟩,
     ⟨(blockIndex 50), (blockIndex 224), mark50, mark224, template155, [
       (EN.Certificate.SharedKeys.v11277, maskMove82)]⟩,
     ⟨(blockIndex 50), (blockIndex 225), mark50, mark225, template155, [
       (EN.Certificate.SharedKeys.v11356, maskMove81)]⟩,
     ⟨(blockIndex 50), (blockIndex 226), mark50, mark226, template155, [
       (EN.Certificate.SharedKeys.v11397, maskMove82)]⟩,
     ⟨(blockIndex 50), (blockIndex 227), mark50, mark227, template155, [
       (EN.Certificate.SharedKeys.v11355, maskMove82)]⟩,
     ⟨(blockIndex 50), (blockIndex 228), mark50, mark228, template155, [
       (EN.Certificate.SharedKeys.v11316, maskMove82)]⟩,
     ⟨(blockIndex 50), (blockIndex 229), mark50, mark229, template155, [
       (EN.Certificate.SharedKeys.v11404, maskMove81)]⟩,
     ⟨(blockIndex 50), (blockIndex 230), mark50, mark230, template155, [
       (EN.Certificate.SharedKeys.v11410, maskMove82)]⟩,
     ⟨(blockIndex 50), (blockIndex 231), mark50, mark231, template155, [
       (EN.Certificate.SharedKeys.v11403, maskMove82)]⟩,
     ⟨(blockIndex 50), (blockIndex 232), mark50, mark232, template155, [
       (EN.Certificate.SharedKeys.v11417, maskMove81)]⟩,
     ⟨(blockIndex 50), (blockIndex 233), mark50, mark233, template155, [
       (EN.Certificate.SharedKeys.v11416, maskMove82)]⟩,
     ⟨(blockIndex 50), (blockIndex 234), mark50, mark234, template156, [
       (EN.Certificate.SharedKeys.v11290, maskMove84)]⟩,
     ⟨(blockIndex 50), (blockIndex 235), mark50, mark235, template156, [
       (EN.Certificate.SharedKeys.v11437, maskMove83)]⟩,
     ⟨(blockIndex 50), (blockIndex 236), mark50, mark236, template156, [
       (EN.Certificate.SharedKeys.v11457, maskMove84)]⟩,
     ⟨(blockIndex 50), (blockIndex 237), mark50, mark237, template156, [
       (EN.Certificate.SharedKeys.v11436, maskMove84)]⟩,
     ⟨(blockIndex 50), (blockIndex 238), mark50, mark238, template156, [
       (EN.Certificate.SharedKeys.v11377, maskMove83)]⟩,
     ⟨(blockIndex 50), (blockIndex 239), mark50, mark239, template156, [
       (EN.Certificate.SharedKeys.v11410, maskMove84)]⟩,
     ⟨(blockIndex 50), (blockIndex 240), mark50, mark240, template156, [
       (EN.Certificate.SharedKeys.v11376, maskMove84)]⟩,
     ⟨(blockIndex 50), (blockIndex 241), mark50, mark241, template156, [
       (EN.Certificate.SharedKeys.v11329, maskMove84)]⟩,
     ⟨(blockIndex 50), (blockIndex 242), mark50, mark242, template156, [
       (EN.Certificate.SharedKeys.v11464, maskMove83)]⟩,
     ⟨(blockIndex 50), (blockIndex 243), mark50, mark243, template156, [
       (EN.Certificate.SharedKeys.v11463, maskMove84)]⟩,
     ⟨(blockIndex 50), (blockIndex 244), mark50, mark244, template157, [
       (EN.Certificate.SharedKeys.v11626, maskMove86)]⟩] (by checked_rfl)

end Representatives2336

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2368


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 245), mark50, mark245, template157, [
      (EN.Certificate.SharedKeys.v11696, maskMove85)]⟩,
     ⟨(blockIndex 50), (blockIndex 246), mark50, mark246, template157, [
       (EN.Certificate.SharedKeys.v11734, maskMove86)]⟩,
     ⟨(blockIndex 50), (blockIndex 247), mark50, mark247, template157, [
       (EN.Certificate.SharedKeys.v11695, maskMove86)]⟩,
     ⟨(blockIndex 50), (blockIndex 248), mark50, mark248, template157, [
       (EN.Certificate.SharedKeys.v11651, maskMove86)]⟩,
     ⟨(blockIndex 50), (blockIndex 249), mark50, mark249, template157, [
       (EN.Certificate.SharedKeys.v11714, maskMove87)]⟩,
     ⟨(blockIndex 50), (blockIndex 250), mark50, mark250, template157, [
       (EN.Certificate.SharedKeys.v11740, maskMove86)]⟩,
     ⟨(blockIndex 50), (blockIndex 251), mark50, mark251, template157, [
       (EN.Certificate.SharedKeys.v11713, maskMove88)]⟩,
     ⟨(blockIndex 50), (blockIndex 252), mark50, mark252, template157, [
       (EN.Certificate.SharedKeys.v11669, maskMove88)]⟩,
     ⟨(blockIndex 50), (blockIndex 253), mark50, mark253, template157, [
       (EN.Certificate.SharedKeys.v11746, maskMove85)]⟩,
     ⟨(blockIndex 50), (blockIndex 254), mark50, mark254, template157, [
       (EN.Certificate.SharedKeys.v11745, maskMove86)]⟩,
     ⟨(blockIndex 50), (blockIndex 255), mark50, mark255, template116, [
       (EN.Certificate.SharedKeys.v10977, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 256), mark50, mark256, template116, [
       (EN.Certificate.SharedKeys.v11009, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 257), mark50, mark257, template116, [
       (EN.Certificate.SharedKeys.v10996, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 258), mark50, mark258, template116, [
       (EN.Certificate.SharedKeys.v11003, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 259), mark50, mark259, template116, [
       (EN.Certificate.SharedKeys.v11027, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 260), mark50, mark260, template116, [
       (EN.Certificate.SharedKeys.v11016, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 261), mark50, mark261, template116, [
       (EN.Certificate.SharedKeys.v11022, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 262), mark50, mark262, template116, [
       (EN.Certificate.SharedKeys.v11034, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 263), mark50, mark263, template116, [
       (EN.Certificate.SharedKeys.v11041, maskMove89)]⟩,
     ⟨(blockIndex 50), (blockIndex 264), mark50, mark264, template117, [
       (EN.Certificate.SharedKeys.v11269, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 265), mark50, mark265, template117, [
       (EN.Certificate.SharedKeys.v11354, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 266), mark50, mark266, template117, [
       (EN.Certificate.SharedKeys.v11341, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 267), mark50, mark267, template117, [
       (EN.Certificate.SharedKeys.v11348, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 268), mark50, mark268, template117, [
       (EN.Certificate.SharedKeys.v11308, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 269), mark50, mark269, template117, [
       (EN.Certificate.SharedKeys.v11375, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 270), mark50, mark270, template117, [
       (EN.Certificate.SharedKeys.v11361, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 271), mark50, mark271, template117, [
       (EN.Certificate.SharedKeys.v11368, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 272), mark50, mark272, template117, [
       (EN.Certificate.SharedKeys.v11382, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 273), mark50, mark273, template117, [
       (EN.Certificate.SharedKeys.v11389, maskMove91)]⟩,
     ⟨(blockIndex 50), (blockIndex 274), mark50, mark274, template142, [
       (EN.Certificate.SharedKeys.v11282, maskMove92)]⟩,
     ⟨(blockIndex 50), (blockIndex 275), mark50, mark275, template142, [
       (EN.Certificate.SharedKeys.v11435, maskMove92)]⟩,
     ⟨(blockIndex 50), (blockIndex 276), mark50, mark276, template142, [
       (EN.Certificate.SharedKeys.v11422, maskMove92)]⟩] (by checked_rfl)

end Representatives2368

namespace Representatives2400


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 277), mark50, mark277, template142, [
      (EN.Certificate.SharedKeys.v11429, maskMove92)]⟩,
     ⟨(blockIndex 50), (blockIndex 278), mark50, mark278, template142, [
       (EN.Certificate.SharedKeys.v11402, maskMove92)]⟩,
     ⟨(blockIndex 50), (blockIndex 279), mark50, mark279, template142, [
       (EN.Certificate.SharedKeys.v11361, maskMove92)]⟩,
     ⟨(blockIndex 50), (blockIndex 280), mark50, mark280, template142, [
       (EN.Certificate.SharedKeys.v11368, maskMove93)]⟩,
     ⟨(blockIndex 50), (blockIndex 281), mark50, mark281, template142, [
       (EN.Certificate.SharedKeys.v11321, maskMove92)]⟩,
     ⟨(blockIndex 50), (blockIndex 282), mark50, mark282, template142, [
       (EN.Certificate.SharedKeys.v11442, maskMove92)]⟩,
     ⟨(blockIndex 50), (blockIndex 283), mark50, mark283, template142, [
       (EN.Certificate.SharedKeys.v11449, maskMove92)]⟩,
     ⟨(blockIndex 50), (blockIndex 284), mark50, mark284, template118, [
       (EN.Certificate.SharedKeys.v11618, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 285), mark50, mark285, template118, [
       (EN.Certificate.SharedKeys.v11694, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 286), mark50, mark286, template118, [
       (EN.Certificate.SharedKeys.v11681, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 287), mark50, mark287, template118, [
       (EN.Certificate.SharedKeys.v11688, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 288), mark50, mark288, template118, [
       (EN.Certificate.SharedKeys.v11643, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 289), mark50, mark289, template118, [
       (EN.Certificate.SharedKeys.v11712, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 290), mark50, mark290, template118, [
       (EN.Certificate.SharedKeys.v11701, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 291), mark50, mark291, template118, [
       (EN.Certificate.SharedKeys.v11707, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 292), mark50, mark292, template118, [
       (EN.Certificate.SharedKeys.v11661, maskMove95)]⟩,
     ⟨(blockIndex 50), (blockIndex 293), mark50, mark293, template118, [
       (EN.Certificate.SharedKeys.v11719, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 294), mark50, mark294, template118, [
       (EN.Certificate.SharedKeys.v11726, maskMove94)]⟩,
     ⟨(blockIndex 50), (blockIndex 295), mark50, mark295, template119, [
       (EN.Certificate.SharedKeys.v11777, maskMove98)]⟩,
     ⟨(blockIndex 50), (blockIndex 296), mark50, mark296, template119, [
       (EN.Certificate.SharedKeys.v11795, maskMove97)]⟩,
     ⟨(blockIndex 50), (blockIndex 297), mark50, mark297, template119, [
       (EN.Certificate.SharedKeys.v11788, maskMove98)]⟩,
     ⟨(blockIndex 50), (blockIndex 298), mark50, mark298, template119, [
       (EN.Certificate.SharedKeys.v11794, maskMove99)]⟩,
     ⟨(blockIndex 50), (blockIndex 299), mark50, mark299, template119, [
       (EN.Certificate.SharedKeys.v11806, maskMove97)]⟩,
     ⟨(blockIndex 50), (blockIndex 300), mark50, mark300, template119, [
       (EN.Certificate.SharedKeys.v11800, maskMove98)]⟩,
     ⟨(blockIndex 50), (blockIndex 301), mark50, mark301, template119, [
       (EN.Certificate.SharedKeys.v11805, maskMove98)]⟩,
     ⟨(blockIndex 50), (blockIndex 302), mark50, mark302, template119, [
       (EN.Certificate.SharedKeys.v11817, maskMove97)]⟩,
     ⟨(blockIndex 50), (blockIndex 303), mark50, mark303, template119, [
       (EN.Certificate.SharedKeys.v11810, maskMove98)]⟩,
     ⟨(blockIndex 50), (blockIndex 304), mark50, mark304, template119, [
       (EN.Certificate.SharedKeys.v11816, maskMove98)]⟩,
     ⟨(blockIndex 50), (blockIndex 305), mark50, mark305, template120, [
       (EN.Certificate.SharedKeys.v11842, maskMove104)]⟩,
     ⟨(blockIndex 50), (blockIndex 306), mark50, mark306, template120, [
       (EN.Certificate.SharedKeys.v11866, maskMove103)]⟩,
     ⟨(blockIndex 50), (blockIndex 307), mark50, mark307, template120, [
       (EN.Certificate.SharedKeys.v11860, maskMove104)]⟩,
     ⟨(blockIndex 50), (blockIndex 308), mark50, mark308, template120, [
       (EN.Certificate.SharedKeys.v11865, maskMove105)]⟩] (by checked_rfl)

end Representatives2400

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2432


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 50), (blockIndex 309), mark50, mark309, template120, [
      (EN.Certificate.SharedKeys.v11842, maskMove108)]⟩,
     ⟨(blockIndex 50), (blockIndex 310), mark50, mark310, template120, [
       (EN.Certificate.SharedKeys.v11877, maskMove103)]⟩,
     ⟨(blockIndex 50), (blockIndex 311), mark50, mark311, template120, [
       (EN.Certificate.SharedKeys.v11870, maskMove104)]⟩,
     ⟨(blockIndex 50), (blockIndex 312), mark50, mark312, template120, [
       (EN.Certificate.SharedKeys.v11876, maskMove104)]⟩,
     ⟨(blockIndex 50), (blockIndex 313), mark50, mark313, template120, [
       (EN.Certificate.SharedKeys.v11877, maskMove107)]⟩,
     ⟨(blockIndex 50), (blockIndex 314), mark50, mark314, template120, [
       (EN.Certificate.SharedKeys.v11870, maskMove108)]⟩,
     ⟨(blockIndex 50), (blockIndex 315), mark50, mark315, template120, [
       (EN.Certificate.SharedKeys.v11876, maskMove108)]⟩,
     ⟨(blockIndex 50), (blockIndex 316), mark50, mark316, template143, [
       (EN.Certificate.SharedKeys.v11848, maskMove111)]⟩,
     ⟨(blockIndex 50), (blockIndex 317), mark50, mark317, template143, [
       (EN.Certificate.SharedKeys.v11890, maskMove110)]⟩,
     ⟨(blockIndex 50), (blockIndex 318), mark50, mark318, template143, [
       (EN.Certificate.SharedKeys.v11883, maskMove111)]⟩,
     ⟨(blockIndex 50), (blockIndex 319), mark50, mark319, template143, [
       (EN.Certificate.SharedKeys.v11889, maskMove112)]⟩,
     ⟨(blockIndex 50), (blockIndex 320), mark50, mark320, template143, [
       (EN.Certificate.SharedKeys.v11878, maskMove109)]⟩,
     ⟨(blockIndex 50), (blockIndex 321), mark50, mark321, template143, [
       (EN.Certificate.SharedKeys.v11870, maskMove111)]⟩,
     ⟨(blockIndex 50), (blockIndex 322), mark50, mark322, template143, [
       (EN.Certificate.SharedKeys.v11876, maskMove112)]⟩,
     ⟨(blockIndex 50), (blockIndex 323), mark50, mark323, template143, [
       (EN.Certificate.SharedKeys.v11854, maskMove115)]⟩,
     ⟨(blockIndex 50), (blockIndex 324), mark50, mark324, template143, [
       (EN.Certificate.SharedKeys.v11901, maskMove110)]⟩,
     ⟨(blockIndex 50), (blockIndex 325), mark50, mark325, template143, [
       (EN.Certificate.SharedKeys.v11895, maskMove111)]⟩,
     ⟨(blockIndex 50), (blockIndex 326), mark50, mark326, template143, [
       (EN.Certificate.SharedKeys.v11900, maskMove111)]⟩,
     ⟨(blockIndex 50), (blockIndex 327), mark50, mark327, template121, [
       (EN.Certificate.SharedKeys.v11913, maskMove118)]⟩,
     ⟨(blockIndex 50), (blockIndex 328), mark50, mark328, template121, [
       (EN.Certificate.SharedKeys.v11930, maskMove117)]⟩,
     ⟨(blockIndex 50), (blockIndex 329), mark50, mark329, template121, [
       (EN.Certificate.SharedKeys.v11924, maskMove118)]⟩,
     ⟨(blockIndex 50), (blockIndex 330), mark50, mark330, template121, [
       (EN.Certificate.SharedKeys.v11929, maskMove119)]⟩,
     ⟨(blockIndex 50), (blockIndex 331), mark50, mark331, template121, [
       (EN.Certificate.SharedKeys.v11913, maskMove122)]⟩,
     ⟨(blockIndex 50), (blockIndex 332), mark50, mark332, template121, [
       (EN.Certificate.SharedKeys.v11940, maskMove117)]⟩,
     ⟨(blockIndex 50), (blockIndex 333), mark50, mark333, template121, [
       (EN.Certificate.SharedKeys.v11934, maskMove118)]⟩,
     ⟨(blockIndex 50), (blockIndex 334), mark50, mark334, template121, [
       (EN.Certificate.SharedKeys.v11939, maskMove118)]⟩,
     ⟨(blockIndex 50), (blockIndex 335), mark50, mark335, template121, [
       (EN.Certificate.SharedKeys.v11919, maskMove130)]⟩,
     ⟨(blockIndex 50), (blockIndex 336), mark50, mark336, template121, [
       (EN.Certificate.SharedKeys.v11940, maskMove121)]⟩,
     ⟨(blockIndex 50), (blockIndex 337), mark50, mark337, template121, [
       (EN.Certificate.SharedKeys.v11934, maskMove122)]⟩,
     ⟨(blockIndex 50), (blockIndex 338), mark50, mark338, template121, [
       (EN.Certificate.SharedKeys.v11939, maskMove122)]⟩,
     ⟨(blockIndex 51), (blockIndex 51), mark51, mark51, template122, [
       (EN.Certificate.SharedKeys.v17763, maskMove167), (EN.Certificate.SharedKeys.v23638,
       maskMove533)]⟩,
     ⟨(blockIndex 51), (blockIndex 53), mark51, mark53, template122, [
       (EN.Certificate.SharedKeys.v17764, maskMove167), (EN.Certificate.SharedKeys.v23639,
       maskMove533)]⟩] (by checked_rfl)

end Representatives2432

namespace Representatives2464


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 57), mark51, mark57, template122, [
      (EN.Certificate.SharedKeys.v17765, maskMove167), (EN.Certificate.SharedKeys.v23640,
      maskMove533)]⟩,
     ⟨(blockIndex 51), (blockIndex 59), mark51, mark59, template122, [
       (EN.Certificate.SharedKeys.v17766, maskMove167), (EN.Certificate.SharedKeys.v23641,
       maskMove533)]⟩,
     ⟨(blockIndex 51), (blockIndex 60), mark51, mark60, template122, [
       (EN.Certificate.SharedKeys.v17760, maskMove168), (EN.Certificate.SharedKeys.v23642,
       maskMove534)]⟩,
     ⟨(blockIndex 51), (blockIndex 61), mark51, mark61, template124, [
       (EN.Certificate.SharedKeys.v19493, maskMove169), (EN.Certificate.SharedKeys.v23731,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 62), mark51, mark62, template124, [
       (EN.Certificate.SharedKeys.v19471, maskMove169), (EN.Certificate.SharedKeys.v23739,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 63), mark51, mark63, template124, [
       (EN.Certificate.SharedKeys.v19496, maskMove169), (EN.Certificate.SharedKeys.v23752,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 64), mark51, mark64, template124, [
       (EN.Certificate.SharedKeys.v19497, maskMove169), (EN.Certificate.SharedKeys.v23753,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 65), mark51, mark65, template124, [
       (EN.Certificate.SharedKeys.v19498, maskMove169), (EN.Certificate.SharedKeys.v23746,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 66), mark51, mark66, template124, [
       (EN.Certificate.SharedKeys.v19478, maskMove169), (EN.Certificate.SharedKeys.v23754,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 67), mark51, mark67, template124, [
       (EN.Certificate.SharedKeys.v19499, maskMove169), (EN.Certificate.SharedKeys.v23755,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 68), mark51, mark68, template124, [
       (EN.Certificate.SharedKeys.v19500, maskMove169), (EN.Certificate.SharedKeys.v23756,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 69), mark51, mark69, template124, [
       (EN.Certificate.SharedKeys.v19484, maskMove169), (EN.Certificate.SharedKeys.v23757,
       maskMove535)]⟩,
     ⟨(blockIndex 51), (blockIndex 70), mark51, mark70, template144, [
       (EN.Certificate.SharedKeys.v19495, maskMove175), (EN.Certificate.SharedKeys.v23733,
       maskMove538)]⟩,
     ⟨(blockIndex 51), (blockIndex 71), mark51, mark71, template144, [
       (EN.Certificate.SharedKeys.v19480, maskMove175), (EN.Certificate.SharedKeys.v23761,
       maskMove538)]⟩,
     ⟨(blockIndex 51), (blockIndex 72), mark51, mark72, template144, [
       (EN.Certificate.SharedKeys.v19503, maskMove175), (EN.Certificate.SharedKeys.v23765,
       maskMove538)]⟩,
     ⟨(blockIndex 51), (blockIndex 73), mark51, mark73, template144, [
       (EN.Certificate.SharedKeys.v19504, maskMove175), (EN.Certificate.SharedKeys.v23766,
       maskMove538)]⟩,
     ⟨(blockIndex 51), (blockIndex 74), mark51, mark74, template144, [
       (EN.Certificate.SharedKeys.v19473, maskMove175), (EN.Certificate.SharedKeys.v23741,
       maskMove538)]⟩,
     ⟨(blockIndex 51), (blockIndex 75), mark51, mark75, template144, [
       (EN.Certificate.SharedKeys.v19499, maskMove175), (EN.Certificate.SharedKeys.v23755,
       maskMove538)]⟩,
     ⟨(blockIndex 51), (blockIndex 76), mark51, mark76, template144, [
       (EN.Certificate.SharedKeys.v19500, maskMove176), (EN.Certificate.SharedKeys.v23756,
       maskMove539)]⟩,
     ⟨(blockIndex 51), (blockIndex 77), mark51, mark77, template144, [
       (EN.Certificate.SharedKeys.v19502, maskMove175), (EN.Certificate.SharedKeys.v23748,
       maskMove538)]⟩,
     ⟨(blockIndex 51), (blockIndex 78), mark51, mark78, template144, [
       (EN.Certificate.SharedKeys.v19486, maskMove175), (EN.Certificate.SharedKeys.v23767,
       maskMove538)]⟩,
     ⟨(blockIndex 51), (blockIndex 79), mark51, mark79, template125, [
       (EN.Certificate.SharedKeys.v20388, maskMove180), (EN.Certificate.SharedKeys.v23934,
       maskMove543)]⟩,
     ⟨(blockIndex 51), (blockIndex 80), mark51, mark80, template125, [
       (EN.Certificate.SharedKeys.v20393, maskMove180), (EN.Certificate.SharedKeys.v23939,
       maskMove543)]⟩,
     ⟨(blockIndex 51), (blockIndex 81), mark51, mark81, template125, [
       (EN.Certificate.SharedKeys.v20405, maskMove180), (EN.Certificate.SharedKeys.v23946,
       maskMove543)]⟩,
     ⟨(blockIndex 51), (blockIndex 82), mark51, mark82, template125, [
       (EN.Certificate.SharedKeys.v20406, maskMove180), (EN.Certificate.SharedKeys.v23947,
       maskMove543)]⟩,
     ⟨(blockIndex 51), (blockIndex 83), mark51, mark83, template125, [
       (EN.Certificate.SharedKeys.v20400, maskMove180), (EN.Certificate.SharedKeys.v23939,
       maskMove544)]⟩,
     ⟨(blockIndex 51), (blockIndex 84), mark51, mark84, template125, [
       (EN.Certificate.SharedKeys.v20396, maskMove181), (EN.Certificate.SharedKeys.v23942,
       maskMove545)]⟩,
     ⟨(blockIndex 51), (blockIndex 85), mark51, mark85, template125, [
       (EN.Certificate.SharedKeys.v20407, maskMove180), (EN.Certificate.SharedKeys.v23948,
       maskMove543)]⟩,
     ⟨(blockIndex 51), (blockIndex 86), mark51, mark86, template125, [
       (EN.Certificate.SharedKeys.v20408, maskMove180), (EN.Certificate.SharedKeys.v23949,
       maskMove543)]⟩,
     ⟨(blockIndex 51), (blockIndex 87), mark51, mark87, template125, [
       (EN.Certificate.SharedKeys.v20402, maskMove181), (EN.Certificate.SharedKeys.v23942,
       maskMove546)]⟩,
     ⟨(blockIndex 51), (blockIndex 88), mark51, mark88, template125, [
       (EN.Certificate.SharedKeys.v20409, maskMove180), (EN.Certificate.SharedKeys.v23950,
       maskMove543)]⟩,
     ⟨(blockIndex 51), (blockIndex 92), mark51, mark92, template126, [
       (EN.Certificate.SharedKeys.v22486, maskMove205), (EN.Certificate.SharedKeys.v29683,
       maskMove573)]⟩] (by checked_rfl)

end Representatives2464

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2496


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 96), mark51, mark96, template126, [
      (EN.Certificate.SharedKeys.v22490, maskMove206), (EN.Certificate.SharedKeys.v29684,
      maskMove573)]⟩,
     ⟨(blockIndex 51), (blockIndex 98), mark51, mark98, template126, [
       (EN.Certificate.SharedKeys.v22487, maskMove207), (EN.Certificate.SharedKeys.v29686,
       maskMove573)]⟩,
     ⟨(blockIndex 51), (blockIndex 102), mark51, mark102, template126, [
       (EN.Certificate.SharedKeys.v22491, maskMove206), (EN.Certificate.SharedKeys.v29687,
       maskMove573)]⟩,
     ⟨(blockIndex 51), (blockIndex 103), mark51, mark103, template126, [
       (EN.Certificate.SharedKeys.v22485, maskMove206), (EN.Certificate.SharedKeys.v29690,
       maskMove573)]⟩,
     ⟨(blockIndex 51), (blockIndex 104), mark51, mark104, template128, [
       (EN.Certificate.SharedKeys.v24803, maskMove208), (EN.Certificate.SharedKeys.v29757,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 105), mark51, mark105, template128, [
       (EN.Certificate.SharedKeys.v24812, maskMove208), (EN.Certificate.SharedKeys.v29776,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 106), mark51, mark106, template128, [
       (EN.Certificate.SharedKeys.v24820, maskMove208), (EN.Certificate.SharedKeys.v29784,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 107), mark51, mark107, template128, [
       (EN.Certificate.SharedKeys.v24822, maskMove208), (EN.Certificate.SharedKeys.v29785,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 108), mark51, mark108, template128, [
       (EN.Certificate.SharedKeys.v24821, maskMove208), (EN.Certificate.SharedKeys.v29767,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 109), mark51, mark109, template128, [
       (EN.Certificate.SharedKeys.v24823, maskMove208), (EN.Certificate.SharedKeys.v29786,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 110), mark51, mark110, template128, [
       (EN.Certificate.SharedKeys.v24824, maskMove208), (EN.Certificate.SharedKeys.v29787,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 111), mark51, mark111, template128, [
       (EN.Certificate.SharedKeys.v24825, maskMove208), (EN.Certificate.SharedKeys.v29788,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 112), mark51, mark112, template128, [
       (EN.Certificate.SharedKeys.v24827, maskMove208), (EN.Certificate.SharedKeys.v29790,
       maskMove574)]⟩,
     ⟨(blockIndex 51), (blockIndex 113), mark51, mark113, template145, [
       (EN.Certificate.SharedKeys.v24807, maskMove211), (EN.Certificate.SharedKeys.v29760,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 114), mark51, mark114, template145, [
       (EN.Certificate.SharedKeys.v24842, maskMove211), (EN.Certificate.SharedKeys.v29800,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 115), mark51, mark115, template145, [
       (EN.Certificate.SharedKeys.v24846, maskMove211), (EN.Certificate.SharedKeys.v29805,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 116), mark51, mark116, template145, [
       (EN.Certificate.SharedKeys.v24847, maskMove211), (EN.Certificate.SharedKeys.v29806,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 117), mark51, mark117, template145, [
       (EN.Certificate.SharedKeys.v24816, maskMove211), (EN.Certificate.SharedKeys.v29779,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 118), mark51, mark118, template145, [
       (EN.Certificate.SharedKeys.v24824, maskMove211), (EN.Certificate.SharedKeys.v29787,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 119), mark51, mark119, template145, [
       (EN.Certificate.SharedKeys.v24837, maskMove211), (EN.Certificate.SharedKeys.v29794,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 120), mark51, mark120, template145, [
       (EN.Certificate.SharedKeys.v24831, maskMove211), (EN.Certificate.SharedKeys.v29770,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 121), mark51, mark121, template145, [
       (EN.Certificate.SharedKeys.v24849, maskMove211), (EN.Certificate.SharedKeys.v29808,
       maskMove577)]⟩,
     ⟨(blockIndex 51), (blockIndex 122), mark51, mark122, template129, [
       (EN.Certificate.SharedKeys.v25335, maskMove214), (EN.Certificate.SharedKeys.v29945,
       maskMove580)]⟩,
     ⟨(blockIndex 51), (blockIndex 123), mark51, mark123, template129, [
       (EN.Certificate.SharedKeys.v25340, maskMove214), (EN.Certificate.SharedKeys.v29962,
       maskMove580)]⟩,
     ⟨(blockIndex 51), (blockIndex 124), mark51, mark124, template129, [
       (EN.Certificate.SharedKeys.v25347, maskMove214), (EN.Certificate.SharedKeys.v29970,
       maskMove580)]⟩,
     ⟨(blockIndex 51), (blockIndex 125), mark51, mark125, template129, [
       (EN.Certificate.SharedKeys.v25349, maskMove214), (EN.Certificate.SharedKeys.v29971,
       maskMove580)]⟩,
     ⟨(blockIndex 51), (blockIndex 126), mark51, mark126, template129, [
       (EN.Certificate.SharedKeys.v25348, maskMove214), (EN.Certificate.SharedKeys.v29952,
       maskMove580)]⟩,
     ⟨(blockIndex 51), (blockIndex 127), mark51, mark127, template129, [
       (EN.Certificate.SharedKeys.v25343, maskMove216), (EN.Certificate.SharedKeys.v29965,
       maskMove581)]⟩,
     ⟨(blockIndex 51), (blockIndex 128), mark51, mark128, template129, [
       (EN.Certificate.SharedKeys.v25350, maskMove214), (EN.Certificate.SharedKeys.v29972,
       maskMove580)]⟩,
     ⟨(blockIndex 51), (blockIndex 129), mark51, mark129, template129, [
       (EN.Certificate.SharedKeys.v25352, maskMove214), (EN.Certificate.SharedKeys.v29973,
       maskMove580)]⟩,
     ⟨(blockIndex 51), (blockIndex 130), mark51, mark130, template129, [
       (EN.Certificate.SharedKeys.v25351, maskMove214), (EN.Certificate.SharedKeys.v29956,
       maskMove581)]⟩,
     ⟨(blockIndex 51), (blockIndex 131), mark51, mark131, template129, [
       (EN.Certificate.SharedKeys.v25354, maskMove214), (EN.Certificate.SharedKeys.v29975,
       maskMove580)]⟩] (by checked_rfl)

end Representatives2496

namespace Representatives2528


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 132), mark51, mark132, template130, [
      (EN.Certificate.SharedKeys.v22833, maskMove245), (EN.Certificate.SharedKeys.v33121,
      maskMove611)]⟩,
     ⟨(blockIndex 51), (blockIndex 133), mark51, mark133, template130, [
       (EN.Certificate.SharedKeys.v22813, maskMove245), (EN.Certificate.SharedKeys.v33128,
       maskMove611)]⟩,
     ⟨(blockIndex 51), (blockIndex 134), mark51, mark134, template130, [
       (EN.Certificate.SharedKeys.v22830, maskMove245), (EN.Certificate.SharedKeys.v33137,
       maskMove611)]⟩,
     ⟨(blockIndex 51), (blockIndex 135), mark51, mark135, template130, [
       (EN.Certificate.SharedKeys.v22834, maskMove245), (EN.Certificate.SharedKeys.v33138,
       maskMove611)]⟩,
     ⟨(blockIndex 51), (blockIndex 136), mark51, mark136, template130, [
       (EN.Certificate.SharedKeys.v22814, maskMove246), (EN.Certificate.SharedKeys.v33131,
       maskMove612)]⟩,
     ⟨(blockIndex 51), (blockIndex 137), mark51, mark137, template130, [
       (EN.Certificate.SharedKeys.v22831, maskMove245), (EN.Certificate.SharedKeys.v33139,
       maskMove611)]⟩,
     ⟨(blockIndex 51), (blockIndex 138), mark51, mark138, template130, [
       (EN.Certificate.SharedKeys.v22835, maskMove245), (EN.Certificate.SharedKeys.v33140,
       maskMove611)]⟩,
     ⟨(blockIndex 51), (blockIndex 139), mark51, mark139, template130, [
       (EN.Certificate.SharedKeys.v22821, maskMove245), (EN.Certificate.SharedKeys.v33141,
       maskMove611)]⟩,
     ⟨(blockIndex 51), (blockIndex 140), mark51, mark140, template130, [
       (EN.Certificate.SharedKeys.v22832, maskMove245), (EN.Certificate.SharedKeys.v33143,
       maskMove611)]⟩,
     ⟨(blockIndex 51), (blockIndex 141), mark51, mark141, template131, [
       (EN.Certificate.SharedKeys.v26691, maskMove248), (EN.Certificate.SharedKeys.v33230,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 142), mark51, mark142, template131, [
       (EN.Certificate.SharedKeys.v26657, maskMove248), (EN.Certificate.SharedKeys.v33251,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 143), mark51, mark143, template131, [
       (EN.Certificate.SharedKeys.v26697, maskMove248), (EN.Certificate.SharedKeys.v33260,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 144), mark51, mark144, template131, [
       (EN.Certificate.SharedKeys.v26699, maskMove248), (EN.Certificate.SharedKeys.v33261,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 145), mark51, mark145, template131, [
       (EN.Certificate.SharedKeys.v26698, maskMove248), (EN.Certificate.SharedKeys.v33241,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 146), mark51, mark146, template131, [
       (EN.Certificate.SharedKeys.v26667, maskMove248), (EN.Certificate.SharedKeys.v33262,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 147), mark51, mark147, template131, [
       (EN.Certificate.SharedKeys.v26700, maskMove248), (EN.Certificate.SharedKeys.v33263,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 148), mark51, mark148, template131, [
       (EN.Certificate.SharedKeys.v26701, maskMove248), (EN.Certificate.SharedKeys.v33264,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 149), mark51, mark149, template131, [
       (EN.Certificate.SharedKeys.v26676, maskMove248), (EN.Certificate.SharedKeys.v33265,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 150), mark51, mark150, template131, [
       (EN.Certificate.SharedKeys.v26702, maskMove248), (EN.Certificate.SharedKeys.v33267,
       maskMove614)]⟩,
     ⟨(blockIndex 51), (blockIndex 151), mark51, mark151, template146, [
       (EN.Certificate.SharedKeys.v26694, maskMove254), (EN.Certificate.SharedKeys.v33233,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 152), mark51, mark152, template146, [
       (EN.Certificate.SharedKeys.v26670, maskMove254), (EN.Certificate.SharedKeys.v33278,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 153), mark51, mark153, template146, [
       (EN.Certificate.SharedKeys.v26712, maskMove254), (EN.Certificate.SharedKeys.v33284,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 154), mark51, mark154, template146, [
       (EN.Certificate.SharedKeys.v26713, maskMove254), (EN.Certificate.SharedKeys.v33285,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 155), mark51, mark155, template146, [
       (EN.Certificate.SharedKeys.v26660, maskMove254), (EN.Certificate.SharedKeys.v33254,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 156), mark51, mark156, template146, [
       (EN.Certificate.SharedKeys.v26700, maskMove254), (EN.Certificate.SharedKeys.v33263,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 157), mark51, mark157, template146, [
       (EN.Certificate.SharedKeys.v26709, maskMove254), (EN.Certificate.SharedKeys.v33271,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 158), mark51, mark158, template146, [
       (EN.Certificate.SharedKeys.v26705, maskMove254), (EN.Certificate.SharedKeys.v33244,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 159), mark51, mark159, template146, [
       (EN.Certificate.SharedKeys.v26679, maskMove254), (EN.Certificate.SharedKeys.v33286,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 160), mark51, mark160, template146, [
       (EN.Certificate.SharedKeys.v26714, maskMove254), (EN.Certificate.SharedKeys.v33288,
       maskMove621)]⟩,
     ⟨(blockIndex 51), (blockIndex 161), mark51, mark161, template132, [
       (EN.Certificate.SharedKeys.v28960, maskMove256), (EN.Certificate.SharedKeys.v33880,
       maskMove623)]⟩,
     ⟨(blockIndex 51), (blockIndex 162), mark51, mark162, template132, [
       (EN.Certificate.SharedKeys.v28967, maskMove256), (EN.Certificate.SharedKeys.v33899,
       maskMove623)]⟩,
     ⟨(blockIndex 51), (blockIndex 163), mark51, mark163, template132, [
       (EN.Certificate.SharedKeys.v28985, maskMove256), (EN.Certificate.SharedKeys.v33908,
       maskMove623)]⟩] (by checked_rfl)

end Representatives2528

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2560


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 164), mark51, mark164, template132, [
      (EN.Certificate.SharedKeys.v28986, maskMove256), (EN.Certificate.SharedKeys.v33909,
      maskMove623)]⟩,
     ⟨(blockIndex 51), (blockIndex 165), mark51, mark165, template132, [
       (EN.Certificate.SharedKeys.v28977, maskMove256), (EN.Certificate.SharedKeys.v33888,
       maskMove623)]⟩,
     ⟨(blockIndex 51), (blockIndex 166), mark51, mark166, template132, [
       (EN.Certificate.SharedKeys.v28971, maskMove257), (EN.Certificate.SharedKeys.v33902,
       maskMove624)]⟩,
     ⟨(blockIndex 51), (blockIndex 167), mark51, mark167, template132, [
       (EN.Certificate.SharedKeys.v28987, maskMove256), (EN.Certificate.SharedKeys.v33910,
       maskMove623)]⟩,
     ⟨(blockIndex 51), (blockIndex 168), mark51, mark168, template132, [
       (EN.Certificate.SharedKeys.v28988, maskMove256), (EN.Certificate.SharedKeys.v33911,
       maskMove623)]⟩,
     ⟨(blockIndex 51), (blockIndex 169), mark51, mark169, template132, [
       (EN.Certificate.SharedKeys.v28980, maskMove257), (EN.Certificate.SharedKeys.v33892,
       maskMove624)]⟩,
     ⟨(blockIndex 51), (blockIndex 170), mark51, mark170, template132, [
       (EN.Certificate.SharedKeys.v28989, maskMove256), (EN.Certificate.SharedKeys.v33912,
       maskMove623)]⟩,
     ⟨(blockIndex 51), (blockIndex 171), mark51, mark171, template132, [
       (EN.Certificate.SharedKeys.v28991, maskMove256), (EN.Certificate.SharedKeys.v33914,
       maskMove623)]⟩,
     ⟨(blockIndex 51), (blockIndex 177), mark51, mark177, template158, [
       (EN.Certificate.SharedKeys.v22498, maskMove285), (EN.Certificate.SharedKeys.v29691,
       maskMove652)]⟩,
     ⟨(blockIndex 51), (blockIndex 183), mark51, mark183, template158, [
       (EN.Certificate.SharedKeys.v22499, maskMove285), (EN.Certificate.SharedKeys.v29692,
       maskMove652)]⟩,
     ⟨(blockIndex 51), (blockIndex 186), mark51, mark186, template158, [
       (EN.Certificate.SharedKeys.v22495, maskMove286), (EN.Certificate.SharedKeys.v29694,
       maskMove651)]⟩,
     ⟨(blockIndex 51), (blockIndex 187), mark51, mark187, template159, [
       (EN.Certificate.SharedKeys.v24805, maskMove287), (EN.Certificate.SharedKeys.v29758,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 188), mark51, mark188, template159, [
       (EN.Certificate.SharedKeys.v24814, maskMove287), (EN.Certificate.SharedKeys.v29777,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 189), mark51, mark189, template159, [
       (EN.Certificate.SharedKeys.v24835, maskMove287), (EN.Certificate.SharedKeys.v29792,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 190), mark51, mark190, template159, [
       (EN.Certificate.SharedKeys.v24822, maskMove287), (EN.Certificate.SharedKeys.v29785,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 191), mark51, mark191, template159, [
       (EN.Certificate.SharedKeys.v24829, maskMove287), (EN.Certificate.SharedKeys.v29768,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 192), mark51, mark192, template159, [
       (EN.Certificate.SharedKeys.v24836, maskMove287), (EN.Certificate.SharedKeys.v29793,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 193), mark51, mark193, template159, [
       (EN.Certificate.SharedKeys.v24838, maskMove287), (EN.Certificate.SharedKeys.v29795,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 194), mark51, mark194, template159, [
       (EN.Certificate.SharedKeys.v24837, maskMove287), (EN.Certificate.SharedKeys.v29794,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 195), mark51, mark195, template159, [
       (EN.Certificate.SharedKeys.v24840, maskMove287), (EN.Certificate.SharedKeys.v29797,
       maskMove653)]⟩,
     ⟨(blockIndex 51), (blockIndex 196), mark51, mark196, template160, [
       (EN.Certificate.SharedKeys.v24808, maskMove290), (EN.Certificate.SharedKeys.v29761,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 197), mark51, mark197, template160, [
       (EN.Certificate.SharedKeys.v24843, maskMove290), (EN.Certificate.SharedKeys.v29801,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 198), mark51, mark198, template160, [
       (EN.Certificate.SharedKeys.v24850, maskMove290), (EN.Certificate.SharedKeys.v29810,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 199), mark51, mark199, template160, [
       (EN.Certificate.SharedKeys.v24847, maskMove290), (EN.Certificate.SharedKeys.v29806,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 200), mark51, mark200, template160, [
       (EN.Certificate.SharedKeys.v24817, maskMove290), (EN.Certificate.SharedKeys.v29780,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 201), mark51, mark201, template160, [
       (EN.Certificate.SharedKeys.v24838, maskMove290), (EN.Certificate.SharedKeys.v29795,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 202), mark51, mark202, template160, [
       (EN.Certificate.SharedKeys.v24825, maskMove290), (EN.Certificate.SharedKeys.v29788,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 203), mark51, mark203, template160, [
       (EN.Certificate.SharedKeys.v24832, maskMove290), (EN.Certificate.SharedKeys.v29771,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 204), mark51, mark204, template160, [
       (EN.Certificate.SharedKeys.v24852, maskMove290), (EN.Certificate.SharedKeys.v29812,
       maskMove656)]⟩,
     ⟨(blockIndex 51), (blockIndex 205), mark51, mark205, template161, [
       (EN.Certificate.SharedKeys.v25336, maskMove293), (EN.Certificate.SharedKeys.v29946,
       maskMove659)]⟩,
     ⟨(blockIndex 51), (blockIndex 206), mark51, mark206, template161, [
       (EN.Certificate.SharedKeys.v25341, maskMove293), (EN.Certificate.SharedKeys.v29963,
       maskMove659)]⟩,
     ⟨(blockIndex 51), (blockIndex 207), mark51, mark207, template161, [
       (EN.Certificate.SharedKeys.v25355, maskMove293), (EN.Certificate.SharedKeys.v29977,
       maskMove659)]⟩] (by checked_rfl)

end Representatives2560

namespace Representatives2592


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 208), mark51, mark208, template161, [
      (EN.Certificate.SharedKeys.v25349, maskMove293), (EN.Certificate.SharedKeys.v29971,
      maskMove659)]⟩,
     ⟨(blockIndex 51), (blockIndex 209), mark51, mark209, template161, [
       (EN.Certificate.SharedKeys.v25349, maskMove294), (EN.Certificate.SharedKeys.v29953,
       maskMove659)]⟩,
     ⟨(blockIndex 51), (blockIndex 210), mark51, mark210, template161, [
       (EN.Certificate.SharedKeys.v25344, maskMove295), (EN.Certificate.SharedKeys.v29966,
       maskMove660)]⟩,
     ⟨(blockIndex 51), (blockIndex 211), mark51, mark211, template161, [
       (EN.Certificate.SharedKeys.v25356, maskMove293), (EN.Certificate.SharedKeys.v29978,
       maskMove659)]⟩,
     ⟨(blockIndex 51), (blockIndex 212), mark51, mark212, template161, [
       (EN.Certificate.SharedKeys.v25352, maskMove295), (EN.Certificate.SharedKeys.v29973,
       maskMove660)]⟩,
     ⟨(blockIndex 51), (blockIndex 213), mark51, mark213, template161, [
       (EN.Certificate.SharedKeys.v25352, maskMove296), (EN.Certificate.SharedKeys.v29957,
       maskMove660)]⟩,
     ⟨(blockIndex 51), (blockIndex 214), mark51, mark214, template161, [
       (EN.Certificate.SharedKeys.v25358, maskMove293), (EN.Certificate.SharedKeys.v29980,
       maskMove659)]⟩,
     ⟨(blockIndex 51), (blockIndex 215), mark51, mark215, template162, [
       (EN.Certificate.SharedKeys.v22840, maskMove302), (EN.Certificate.SharedKeys.v33122,
       maskMove665)]⟩,
     ⟨(blockIndex 51), (blockIndex 216), mark51, mark216, template162, [
       (EN.Certificate.SharedKeys.v22817, maskMove302), (EN.Certificate.SharedKeys.v33129,
       maskMove665)]⟩,
     ⟨(blockIndex 51), (blockIndex 217), mark51, mark217, template162, [
       (EN.Certificate.SharedKeys.v22841, maskMove302), (EN.Certificate.SharedKeys.v33145,
       maskMove665)]⟩,
     ⟨(blockIndex 51), (blockIndex 218), mark51, mark218, template162, [
       (EN.Certificate.SharedKeys.v22834, maskMove302), (EN.Certificate.SharedKeys.v33138,
       maskMove665)]⟩,
     ⟨(blockIndex 51), (blockIndex 219), mark51, mark219, template162, [
       (EN.Certificate.SharedKeys.v22818, maskMove303), (EN.Certificate.SharedKeys.v33132,
       maskMove666)]⟩,
     ⟨(blockIndex 51), (blockIndex 220), mark51, mark220, template162, [
       (EN.Certificate.SharedKeys.v22842, maskMove302), (EN.Certificate.SharedKeys.v33146,
       maskMove665)]⟩,
     ⟨(blockIndex 51), (blockIndex 221), mark51, mark221, template162, [
       (EN.Certificate.SharedKeys.v22835, maskMove303), (EN.Certificate.SharedKeys.v33140,
       maskMove666)]⟩,
     ⟨(blockIndex 51), (blockIndex 222), mark51, mark222, template162, [
       (EN.Certificate.SharedKeys.v22824, maskMove302), (EN.Certificate.SharedKeys.v33147,
       maskMove665)]⟩,
     ⟨(blockIndex 51), (blockIndex 223), mark51, mark223, template162, [
       (EN.Certificate.SharedKeys.v22838, maskMove302), (EN.Certificate.SharedKeys.v33149,
       maskMove665)]⟩,
     ⟨(blockIndex 51), (blockIndex 224), mark51, mark224, template163, [
       (EN.Certificate.SharedKeys.v26693, maskMove305), (EN.Certificate.SharedKeys.v33231,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 225), mark51, mark225, template163, [
       (EN.Certificate.SharedKeys.v26659, maskMove305), (EN.Certificate.SharedKeys.v33252,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 226), mark51, mark226, template163, [
       (EN.Certificate.SharedKeys.v26708, maskMove305), (EN.Certificate.SharedKeys.v33269,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 227), mark51, mark227, template163, [
       (EN.Certificate.SharedKeys.v26699, maskMove305), (EN.Certificate.SharedKeys.v33261,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 228), mark51, mark228, template163, [
       (EN.Certificate.SharedKeys.v26704, maskMove305), (EN.Certificate.SharedKeys.v33242,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 229), mark51, mark229, template163, [
       (EN.Certificate.SharedKeys.v26669, maskMove305), (EN.Certificate.SharedKeys.v33270,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 230), mark51, mark230, template163, [
       (EN.Certificate.SharedKeys.v26710, maskMove305), (EN.Certificate.SharedKeys.v33272,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 231), mark51, mark231, template163, [
       (EN.Certificate.SharedKeys.v26709, maskMove305), (EN.Certificate.SharedKeys.v33271,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 232), mark51, mark232, template163, [
       (EN.Certificate.SharedKeys.v26678, maskMove305), (EN.Certificate.SharedKeys.v33273,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 233), mark51, mark233, template163, [
       (EN.Certificate.SharedKeys.v26711, maskMove305), (EN.Certificate.SharedKeys.v33275,
       maskMove668)]⟩,
     ⟨(blockIndex 51), (blockIndex 234), mark51, mark234, template164, [
       (EN.Certificate.SharedKeys.v26695, maskMove311), (EN.Certificate.SharedKeys.v33234,
       maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 235), mark51, mark235, template164, [
       (EN.Certificate.SharedKeys.v26671, maskMove311), (EN.Certificate.SharedKeys.v33279,
       maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 236), mark51, mark236, template164, [
       (EN.Certificate.SharedKeys.v26715, maskMove311), (EN.Certificate.SharedKeys.v33290,
       maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 237), mark51, mark237, template164, [
       (EN.Certificate.SharedKeys.v26713, maskMove311), (EN.Certificate.SharedKeys.v33285,
       maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 238), mark51, mark238, template164, [
       (EN.Certificate.SharedKeys.v26661, maskMove311), (EN.Certificate.SharedKeys.v33255,
       maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 239), mark51, mark239, template164, [
       (EN.Certificate.SharedKeys.v26710, maskMove311), (EN.Certificate.SharedKeys.v33272,
       maskMove673)]⟩] (by checked_rfl)

end Representatives2592

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2624


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 240), mark51, mark240, template164, [
      (EN.Certificate.SharedKeys.v26701, maskMove311), (EN.Certificate.SharedKeys.v33264,
      maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 241), mark51, mark241, template164, [
       (EN.Certificate.SharedKeys.v26706, maskMove311), (EN.Certificate.SharedKeys.v33245,
       maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 242), mark51, mark242, template164, [
       (EN.Certificate.SharedKeys.v26680, maskMove311), (EN.Certificate.SharedKeys.v33291,
       maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 243), mark51, mark243, template164, [
       (EN.Certificate.SharedKeys.v26716, maskMove311), (EN.Certificate.SharedKeys.v33293,
       maskMove673)]⟩,
     ⟨(blockIndex 51), (blockIndex 244), mark51, mark244, template165, [
       (EN.Certificate.SharedKeys.v28961, maskMove313), (EN.Certificate.SharedKeys.v33881,
       maskMove675)]⟩,
     ⟨(blockIndex 51), (blockIndex 245), mark51, mark245, template165, [
       (EN.Certificate.SharedKeys.v28968, maskMove313), (EN.Certificate.SharedKeys.v33900,
       maskMove675)]⟩,
     ⟨(blockIndex 51), (blockIndex 246), mark51, mark246, template165, [
       (EN.Certificate.SharedKeys.v28992, maskMove313), (EN.Certificate.SharedKeys.v33916,
       maskMove675)]⟩,
     ⟨(blockIndex 51), (blockIndex 247), mark51, mark247, template165, [
       (EN.Certificate.SharedKeys.v28986, maskMove313), (EN.Certificate.SharedKeys.v33909,
       maskMove675)]⟩,
     ⟨(blockIndex 51), (blockIndex 248), mark51, mark248, template165, [
       (EN.Certificate.SharedKeys.v28978, maskMove313), (EN.Certificate.SharedKeys.v33889,
       maskMove675)]⟩,
     ⟨(blockIndex 51), (blockIndex 249), mark51, mark249, template165, [
       (EN.Certificate.SharedKeys.v28972, maskMove314), (EN.Certificate.SharedKeys.v33903,
       maskMove676)]⟩,
     ⟨(blockIndex 51), (blockIndex 250), mark51, mark250, template165, [
       (EN.Certificate.SharedKeys.v28993, maskMove313), (EN.Certificate.SharedKeys.v33917,
       maskMove675)]⟩,
     ⟨(blockIndex 51), (blockIndex 251), mark51, mark251, template165, [
       (EN.Certificate.SharedKeys.v28988, maskMove314), (EN.Certificate.SharedKeys.v33911,
       maskMove676)]⟩,
     ⟨(blockIndex 51), (blockIndex 252), mark51, mark252, template165, [
       (EN.Certificate.SharedKeys.v28981, maskMove314), (EN.Certificate.SharedKeys.v33893,
       maskMove676)]⟩,
     ⟨(blockIndex 51), (blockIndex 253), mark51, mark253, template165, [
       (EN.Certificate.SharedKeys.v28994, maskMove313), (EN.Certificate.SharedKeys.v33918,
       maskMove675)]⟩,
     ⟨(blockIndex 51), (blockIndex 254), mark51, mark254, template165, [
       (EN.Certificate.SharedKeys.v28996, maskMove313), (EN.Certificate.SharedKeys.v33920,
       maskMove675)]⟩,
     ⟨(blockIndex 51), (blockIndex 255), mark51, mark255, template133, [
       (EN.Certificate.SharedKeys.v30319, maskMove348), (EN.Certificate.SharedKeys.v35896,
       maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 256), mark51, mark256, template133, [
       (EN.Certificate.SharedKeys.v30305, maskMove348), (EN.Certificate.SharedKeys.v35899,
       maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 257), mark51, mark257, template133, [
       (EN.Certificate.SharedKeys.v30313, maskMove348), (EN.Certificate.SharedKeys.v35903,
       maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 258), mark51, mark258, template133, [
       (EN.Certificate.SharedKeys.v30316, maskMove348), (EN.Certificate.SharedKeys.v35904,
       maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 259), mark51, mark259, template133, [
       (EN.Certificate.SharedKeys.v30306, maskMove349), (EN.Certificate.SharedKeys.v35901,
       maskMove709)]⟩,
     ⟨(blockIndex 51), (blockIndex 260), mark51, mark260, template133, [
       (EN.Certificate.SharedKeys.v30314, maskMove348), (EN.Certificate.SharedKeys.v35905,
       maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 261), mark51, mark261, template133, [
       (EN.Certificate.SharedKeys.v30317, maskMove348), (EN.Certificate.SharedKeys.v35906,
       maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 262), mark51, mark262, template133, [
       (EN.Certificate.SharedKeys.v30315, maskMove348), (EN.Certificate.SharedKeys.v35891,
       maskMove707)]⟩,
     ⟨(blockIndex 51), (blockIndex 263), mark51, mark263, template133, [
       (EN.Certificate.SharedKeys.v30318, maskMove348), (EN.Certificate.SharedKeys.v35892,
       maskMove708)]⟩,
     ⟨(blockIndex 51), (blockIndex 264), mark51, mark264, template134, [
       (EN.Certificate.SharedKeys.v34866, maskMove352), (EN.Certificate.SharedKeys.v35938,
       maskMove712)]⟩,
     ⟨(blockIndex 51), (blockIndex 265), mark51, mark265, template134, [
       (EN.Certificate.SharedKeys.v34879, maskMove352), (EN.Certificate.SharedKeys.v35943,
       maskMove712)]⟩,
     ⟨(blockIndex 51), (blockIndex 266), mark51, mark266, template134, [
       (EN.Certificate.SharedKeys.v34884, maskMove352), (EN.Certificate.SharedKeys.v35947,
       maskMove712)]⟩,
     ⟨(blockIndex 51), (blockIndex 267), mark51, mark267, template134, [
       (EN.Certificate.SharedKeys.v34885, maskMove352), (EN.Certificate.SharedKeys.v35948,
       maskMove712)]⟩,
     ⟨(blockIndex 51), (blockIndex 268), mark51, mark268, template134, [
       (EN.Certificate.SharedKeys.v34873, maskMove352), (EN.Certificate.SharedKeys.v35914,
       maskMove712)]⟩,
     ⟨(blockIndex 51), (blockIndex 269), mark51, mark269, template134, [
       (EN.Certificate.SharedKeys.v34886, maskMove352), (EN.Certificate.SharedKeys.v35949,
       maskMove712)]⟩,
     ⟨(blockIndex 51), (blockIndex 270), mark51, mark270, template134, [
       (EN.Certificate.SharedKeys.v34887, maskMove352), (EN.Certificate.SharedKeys.v35950,
       maskMove712)]⟩,
     ⟨(blockIndex 51), (blockIndex 271), mark51, mark271, template134, [
       (EN.Certificate.SharedKeys.v34888, maskMove352), (EN.Certificate.SharedKeys.v35951,
       maskMove712)]⟩] (by checked_rfl)

end Representatives2624

namespace Representatives2656


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 272), mark51, mark272, template134, [
      (EN.Certificate.SharedKeys.v34889, maskMove352), (EN.Certificate.SharedKeys.v35930,
      maskMove712)]⟩,
     ⟨(blockIndex 51), (blockIndex 273), mark51, mark273, template134, [
       (EN.Certificate.SharedKeys.v34890, maskMove352), (EN.Certificate.SharedKeys.v35931,
       maskMove713)]⟩,
     ⟨(blockIndex 51), (blockIndex 274), mark51, mark274, template147, [
       (EN.Certificate.SharedKeys.v34868, maskMove360), (EN.Certificate.SharedKeys.v35940,
       maskMove720)]⟩,
     ⟨(blockIndex 51), (blockIndex 275), mark51, mark275, template147, [
       (EN.Certificate.SharedKeys.v34893, maskMove360), (EN.Certificate.SharedKeys.v35954,
       maskMove720)]⟩,
     ⟨(blockIndex 51), (blockIndex 276), mark51, mark276, template147, [
       (EN.Certificate.SharedKeys.v34896, maskMove360), (EN.Certificate.SharedKeys.v35956,
       maskMove720)]⟩,
     ⟨(blockIndex 51), (blockIndex 277), mark51, mark277, template147, [
       (EN.Certificate.SharedKeys.v34897, maskMove360), (EN.Certificate.SharedKeys.v35957,
       maskMove720)]⟩,
     ⟨(blockIndex 51), (blockIndex 278), mark51, mark278, template147, [
       (EN.Certificate.SharedKeys.v34881, maskMove360), (EN.Certificate.SharedKeys.v35945,
       maskMove720)]⟩,
     ⟨(blockIndex 51), (blockIndex 279), mark51, mark279, template147, [
       (EN.Certificate.SharedKeys.v34887, maskMove360), (EN.Certificate.SharedKeys.v35950,
       maskMove720)]⟩,
     ⟨(blockIndex 51), (blockIndex 280), mark51, mark280, template147, [
       (EN.Certificate.SharedKeys.v34888, maskMove361), (EN.Certificate.SharedKeys.v35951,
       maskMove721)]⟩,
     ⟨(blockIndex 51), (blockIndex 281), mark51, mark281, template147, [
       (EN.Certificate.SharedKeys.v34875, maskMove360), (EN.Certificate.SharedKeys.v35916,
       maskMove720)]⟩,
     ⟨(blockIndex 51), (blockIndex 282), mark51, mark282, template147, [
       (EN.Certificate.SharedKeys.v34898, maskMove360), (EN.Certificate.SharedKeys.v35933,
       maskMove720)]⟩,
     ⟨(blockIndex 51), (blockIndex 283), mark51, mark283, template147, [
       (EN.Certificate.SharedKeys.v34899, maskMove360), (EN.Certificate.SharedKeys.v35934,
       maskMove721)]⟩,
     ⟨(blockIndex 51), (blockIndex 284), mark51, mark284, template135, [
       (EN.Certificate.SharedKeys.v35166, maskMove364), (EN.Certificate.SharedKeys.v35985,
       maskMove724)]⟩,
     ⟨(blockIndex 51), (blockIndex 285), mark51, mark285, template135, [
       (EN.Certificate.SharedKeys.v35178, maskMove364), (EN.Certificate.SharedKeys.v35988,
       maskMove724)]⟩,
     ⟨(blockIndex 51), (blockIndex 286), mark51, mark286, template135, [
       (EN.Certificate.SharedKeys.v35183, maskMove364), (EN.Certificate.SharedKeys.v35992,
       maskMove724)]⟩,
     ⟨(blockIndex 51), (blockIndex 287), mark51, mark287, template135, [
       (EN.Certificate.SharedKeys.v35184, maskMove364), (EN.Certificate.SharedKeys.v35993,
       maskMove724)]⟩,
     ⟨(blockIndex 51), (blockIndex 288), mark51, mark288, template135, [
       (EN.Certificate.SharedKeys.v35171, maskMove364), (EN.Certificate.SharedKeys.v35966,
       maskMove724)]⟩,
     ⟨(blockIndex 51), (blockIndex 289), mark51, mark289, template135, [
       (EN.Certificate.SharedKeys.v35180, maskMove365), (EN.Certificate.SharedKeys.v35990,
       maskMove726)]⟩,
     ⟨(blockIndex 51), (blockIndex 290), mark51, mark290, template135, [
       (EN.Certificate.SharedKeys.v35185, maskMove364), (EN.Certificate.SharedKeys.v35994,
       maskMove724)]⟩,
     ⟨(blockIndex 51), (blockIndex 291), mark51, mark291, template135, [
       (EN.Certificate.SharedKeys.v35186, maskMove364), (EN.Certificate.SharedKeys.v35995,
       maskMove724)]⟩,
     ⟨(blockIndex 51), (blockIndex 292), mark51, mark292, template135, [
       (EN.Certificate.SharedKeys.v35174, maskMove365), (EN.Certificate.SharedKeys.v35968,
       maskMove726)]⟩,
     ⟨(blockIndex 51), (blockIndex 293), mark51, mark293, template135, [
       (EN.Certificate.SharedKeys.v35187, maskMove364), (EN.Certificate.SharedKeys.v35980,
       maskMove724)]⟩,
     ⟨(blockIndex 51), (blockIndex 294), mark51, mark294, template135, [
       (EN.Certificate.SharedKeys.v35188, maskMove364), (EN.Certificate.SharedKeys.v35981,
       maskMove725)]⟩,
     ⟨(blockIndex 51), (blockIndex 295), mark51, mark295, template136, [
       (EN.Certificate.SharedKeys.v30654, maskMove392), (EN.Certificate.SharedKeys.v36020,
       maskMove767)]⟩,
     ⟨(blockIndex 51), (blockIndex 296), mark51, mark296, template136, [
       (EN.Certificate.SharedKeys.v30635, maskMove392), (EN.Certificate.SharedKeys.v36023,
       maskMove767)]⟩,
     ⟨(blockIndex 51), (blockIndex 297), mark51, mark297, template136, [
       (EN.Certificate.SharedKeys.v30648, maskMove392), (EN.Certificate.SharedKeys.v36027,
       maskMove767)]⟩,
     ⟨(blockIndex 51), (blockIndex 298), mark51, mark298, template136, [
       (EN.Certificate.SharedKeys.v30651, maskMove392), (EN.Certificate.SharedKeys.v36028,
       maskMove767)]⟩,
     ⟨(blockIndex 51), (blockIndex 299), mark51, mark299, template136, [
       (EN.Certificate.SharedKeys.v30636, maskMove393), (EN.Certificate.SharedKeys.v36025,
       maskMove769)]⟩,
     ⟨(blockIndex 51), (blockIndex 300), mark51, mark300, template136, [
       (EN.Certificate.SharedKeys.v30649, maskMove392), (EN.Certificate.SharedKeys.v36029,
       maskMove767)]⟩,
     ⟨(blockIndex 51), (blockIndex 301), mark51, mark301, template136, [
       (EN.Certificate.SharedKeys.v30652, maskMove392), (EN.Certificate.SharedKeys.v36030,
       maskMove767)]⟩,
     ⟨(blockIndex 51), (blockIndex 302), mark51, mark302, template136, [
       (EN.Certificate.SharedKeys.v30641, maskMove392), (EN.Certificate.SharedKeys.v36003,
       maskMove767)]⟩,
     ⟨(blockIndex 51), (blockIndex 303), mark51, mark303, template136, [
       (EN.Certificate.SharedKeys.v30650, maskMove392), (EN.Certificate.SharedKeys.v36015,
       maskMove767)]⟩] (by checked_rfl)

end Representatives2656

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2688


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 304), mark51, mark304, template136, [
      (EN.Certificate.SharedKeys.v30653, maskMove392), (EN.Certificate.SharedKeys.v36016,
      maskMove768)]⟩,
     ⟨(blockIndex 51), (blockIndex 305), mark51, mark305, template137, [
       (EN.Certificate.SharedKeys.v35643, maskMove396), (EN.Certificate.SharedKeys.v36072,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 306), mark51, mark306, template137, [
       (EN.Certificate.SharedKeys.v35650, maskMove396), (EN.Certificate.SharedKeys.v36077,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 307), mark51, mark307, template137, [
       (EN.Certificate.SharedKeys.v35654, maskMove396), (EN.Certificate.SharedKeys.v36081,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 308), mark51, mark308, template137, [
       (EN.Certificate.SharedKeys.v35655, maskMove396), (EN.Certificate.SharedKeys.v36082,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 309), mark51, mark309, template137, [
       (EN.Certificate.SharedKeys.v35643, maskMove397), (EN.Certificate.SharedKeys.v36039,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 310), mark51, mark310, template137, [
       (EN.Certificate.SharedKeys.v35656, maskMove396), (EN.Certificate.SharedKeys.v36083,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 311), mark51, mark311, template137, [
       (EN.Certificate.SharedKeys.v35657, maskMove396), (EN.Certificate.SharedKeys.v36084,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 312), mark51, mark312, template137, [
       (EN.Certificate.SharedKeys.v35658, maskMove396), (EN.Certificate.SharedKeys.v36085,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 313), mark51, mark313, template137, [
       (EN.Certificate.SharedKeys.v35656, maskMove397), (EN.Certificate.SharedKeys.v36048,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 314), mark51, mark314, template137, [
       (EN.Certificate.SharedKeys.v35657, maskMove397), (EN.Certificate.SharedKeys.v36064,
       maskMove772)]⟩,
     ⟨(blockIndex 51), (blockIndex 315), mark51, mark315, template137, [
       (EN.Certificate.SharedKeys.v35658, maskMove397), (EN.Certificate.SharedKeys.v36065,
       maskMove773)]⟩,
     ⟨(blockIndex 51), (blockIndex 316), mark51, mark316, template148, [
       (EN.Certificate.SharedKeys.v35645, maskMove404), (EN.Certificate.SharedKeys.v36074,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 317), mark51, mark317, template148, [
       (EN.Certificate.SharedKeys.v35661, maskMove404), (EN.Certificate.SharedKeys.v36088,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 318), mark51, mark318, template148, [
       (EN.Certificate.SharedKeys.v35665, maskMove404), (EN.Certificate.SharedKeys.v36090,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 319), mark51, mark319, template148, [
       (EN.Certificate.SharedKeys.v35666, maskMove404), (EN.Certificate.SharedKeys.v36091,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 320), mark51, mark320, template148, [
       (EN.Certificate.SharedKeys.v35652, maskMove404), (EN.Certificate.SharedKeys.v36079,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 321), mark51, mark321, template148, [
       (EN.Certificate.SharedKeys.v35657, maskMove404), (EN.Certificate.SharedKeys.v36084,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 322), mark51, mark322, template148, [
       (EN.Certificate.SharedKeys.v35658, maskMove405), (EN.Certificate.SharedKeys.v36085,
       maskMove784)]⟩,
     ⟨(blockIndex 51), (blockIndex 323), mark51, mark323, template148, [
       (EN.Certificate.SharedKeys.v35647, maskMove406), (EN.Certificate.SharedKeys.v36041,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 324), mark51, mark324, template148, [
       (EN.Certificate.SharedKeys.v35663, maskMove406), (EN.Certificate.SharedKeys.v36050,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 325), mark51, mark325, template148, [
       (EN.Certificate.SharedKeys.v35667, maskMove404), (EN.Certificate.SharedKeys.v36067,
       maskMove783)]⟩,
     ⟨(blockIndex 51), (blockIndex 326), mark51, mark326, template148, [
       (EN.Certificate.SharedKeys.v35668, maskMove404), (EN.Certificate.SharedKeys.v36068,
       maskMove784)]⟩,
     ⟨(blockIndex 51), (blockIndex 327), mark51, mark327, template138, [
       (EN.Certificate.SharedKeys.v35866, maskMove409), (EN.Certificate.SharedKeys.v36127,
       maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 328), mark51, mark328, template138, [
       (EN.Certificate.SharedKeys.v35871, maskMove409), (EN.Certificate.SharedKeys.v36130,
       maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 329), mark51, mark329, template138, [
       (EN.Certificate.SharedKeys.v35875, maskMove409), (EN.Certificate.SharedKeys.v36134,
       maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 330), mark51, mark330, template138, [
       (EN.Certificate.SharedKeys.v35876, maskMove409), (EN.Certificate.SharedKeys.v36135,
       maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 331), mark51, mark331, template138, [
       (EN.Certificate.SharedKeys.v35866, maskMove410), (EN.Certificate.SharedKeys.v36101,
       maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 332), mark51, mark332, template138, [
       (EN.Certificate.SharedKeys.v35873, maskMove411), (EN.Certificate.SharedKeys.v36132,
       maskMove791)]⟩,
     ⟨(blockIndex 51), (blockIndex 333), mark51, mark333, template138, [
       (EN.Certificate.SharedKeys.v35877, maskMove409), (EN.Certificate.SharedKeys.v36136,
       maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 334), mark51, mark334, template138, [
       (EN.Certificate.SharedKeys.v35878, maskMove409), (EN.Certificate.SharedKeys.v36137,
       maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 335), mark51, mark335, template138, [
       (EN.Certificate.SharedKeys.v35868, maskMove413), (EN.Certificate.SharedKeys.v36103,
       maskMove791)]⟩] (by checked_rfl)

end Representatives2688

namespace Representatives2720


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 51), (blockIndex 336), mark51, mark336, template138, [
      (EN.Certificate.SharedKeys.v35873, maskMove412), (EN.Certificate.SharedKeys.v36110,
      maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 337), mark51, mark337, template138, [
       (EN.Certificate.SharedKeys.v35877, maskMove410), (EN.Certificate.SharedKeys.v36122,
       maskMove789)]⟩,
     ⟨(blockIndex 51), (blockIndex 338), mark51, mark338, template138, [
       (EN.Certificate.SharedKeys.v35878, maskMove410), (EN.Certificate.SharedKeys.v36123,
       maskMove790)]⟩,
     ⟨(blockIndex 60), (blockIndex 60), mark60, mark60, template122, [
       (EN.Certificate.SharedKeys.v17758, maskMove167), (EN.Certificate.SharedKeys.v23645,
       maskMove533)]⟩,
     ⟨(blockIndex 60), (blockIndex 61), mark60, mark61, template124, [
       (EN.Certificate.SharedKeys.v19488, maskMove169), (EN.Certificate.SharedKeys.v23735,
       maskMove535)]⟩,
     ⟨(blockIndex 60), (blockIndex 62), mark60, mark62, template124, [
       (EN.Certificate.SharedKeys.v19469, maskMove169), (EN.Certificate.SharedKeys.v23743,
       maskMove535)]⟩,
     ⟨(blockIndex 60), (blockIndex 63), mark60, mark63, template124, [
       (EN.Certificate.SharedKeys.v19489, maskMove169), (EN.Certificate.SharedKeys.v23758,
       maskMove535)]⟩,
     ⟨(blockIndex 60), (blockIndex 65), mark60, mark65, template124, [
       (EN.Certificate.SharedKeys.v19490, maskMove169), (EN.Certificate.SharedKeys.v23750,
       maskMove535)]⟩,
     ⟨(blockIndex 60), (blockIndex 66), mark60, mark66, template124, [
       (EN.Certificate.SharedKeys.v19476, maskMove169), (EN.Certificate.SharedKeys.v23763,
       maskMove535)]⟩,
     ⟨(blockIndex 60), (blockIndex 67), mark60, mark67, template124, [
       (EN.Certificate.SharedKeys.v19491, maskMove169), (EN.Certificate.SharedKeys.v23768,
       maskMove535)]⟩,
     ⟨(blockIndex 60), (blockIndex 69), mark60, mark69, template124, [
       (EN.Certificate.SharedKeys.v19482, maskMove169), (EN.Certificate.SharedKeys.v23771,
       maskMove535)]⟩,
     ⟨(blockIndex 60), (blockIndex 79), mark60, mark79, template125, [
       (EN.Certificate.SharedKeys.v20390, maskMove180), (EN.Certificate.SharedKeys.v23936,
       maskMove543)]⟩,
     ⟨(blockIndex 60), (blockIndex 80), mark60, mark80, template125, [
       (EN.Certificate.SharedKeys.v20398, maskMove180), (EN.Certificate.SharedKeys.v23944,
       maskMove543)]⟩,
     ⟨(blockIndex 60), (blockIndex 81), mark60, mark81, template125, [
       (EN.Certificate.SharedKeys.v20410, maskMove180), (EN.Certificate.SharedKeys.v23951,
       maskMove543)]⟩,
     ⟨(blockIndex 60), (blockIndex 83), mark60, mark83, template125, [
       (EN.Certificate.SharedKeys.v20404, maskMove180), (EN.Certificate.SharedKeys.v23945,
       maskMove544)]⟩,
     ⟨(blockIndex 60), (blockIndex 88), mark60, mark88, template125, [
       (EN.Certificate.SharedKeys.v20412, maskMove180), (EN.Certificate.SharedKeys.v23953,
       maskMove543)]⟩,
     ⟨(blockIndex 60), (blockIndex 103), mark60, mark103, template126, [
       (EN.Certificate.SharedKeys.v22493, maskMove205), (EN.Certificate.SharedKeys.v29698,
       maskMove573)]⟩,
     ⟨(blockIndex 60), (blockIndex 104), mark60, mark104, template128, [
       (EN.Certificate.SharedKeys.v24809, maskMove208), (EN.Certificate.SharedKeys.v29764,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 105), mark60, mark105, template128, [
       (EN.Certificate.SharedKeys.v24818, maskMove208), (EN.Certificate.SharedKeys.v29783,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 106), mark60, mark106, template128, [
       (EN.Certificate.SharedKeys.v24826, maskMove208), (EN.Certificate.SharedKeys.v29791,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 107), mark60, mark107, template128, [
       (EN.Certificate.SharedKeys.v24839, maskMove208), (EN.Certificate.SharedKeys.v29798,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 108), mark60, mark108, template128, [
       (EN.Certificate.SharedKeys.v24833, maskMove208), (EN.Certificate.SharedKeys.v29774,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 109), mark60, mark109, template128, [
       (EN.Certificate.SharedKeys.v24844, maskMove208), (EN.Certificate.SharedKeys.v29804,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 110), mark60, mark110, template128, [
       (EN.Certificate.SharedKeys.v24848, maskMove208), (EN.Certificate.SharedKeys.v29809,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 111), mark60, mark111, template128, [
       (EN.Certificate.SharedKeys.v24851, maskMove208), (EN.Certificate.SharedKeys.v29813,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 112), mark60, mark112, template128, [
       (EN.Certificate.SharedKeys.v24854, maskMove208), (EN.Certificate.SharedKeys.v29818,
       maskMove574)]⟩,
     ⟨(blockIndex 60), (blockIndex 122), mark60, mark122, template129, [
       (EN.Certificate.SharedKeys.v25337, maskMove214), (EN.Certificate.SharedKeys.v29949,
       maskMove580)]⟩,
     ⟨(blockIndex 60), (blockIndex 123), mark60, mark123, template129, [
       (EN.Certificate.SharedKeys.v25345, maskMove214), (EN.Certificate.SharedKeys.v29969,
       maskMove580)]⟩,
     ⟨(blockIndex 60), (blockIndex 124), mark60, mark124, template129, [
       (EN.Certificate.SharedKeys.v25353, maskMove214), (EN.Certificate.SharedKeys.v29976,
       maskMove580)]⟩,
     ⟨(blockIndex 60), (blockIndex 125), mark60, mark125, template129, [
       (EN.Certificate.SharedKeys.v25357, maskMove214), (EN.Certificate.SharedKeys.v29981,
       maskMove580)]⟩,
     ⟨(blockIndex 60), (blockIndex 126), mark60, mark126, template129, [
       (EN.Certificate.SharedKeys.v25353, maskMove215), (EN.Certificate.SharedKeys.v29960,
       maskMove580)]⟩,
     ⟨(blockIndex 60), (blockIndex 131), mark60, mark131, template129, [
       (EN.Certificate.SharedKeys.v25360, maskMove214), (EN.Certificate.SharedKeys.v29986,
       maskMove580)]⟩] (by checked_rfl)

end Representatives2720

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2752


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 132), mark60, mark132, template130, [
      (EN.Certificate.SharedKeys.v22828, maskMove245), (EN.Certificate.SharedKeys.v33126,
      maskMove611)]⟩,
     ⟨(blockIndex 60), (blockIndex 133), mark60, mark133, template130, [
       (EN.Certificate.SharedKeys.v22812, maskMove245), (EN.Certificate.SharedKeys.v33136,
       maskMove611)]⟩,
     ⟨(blockIndex 60), (blockIndex 134), mark60, mark134, template130, [
       (EN.Certificate.SharedKeys.v22826, maskMove245), (EN.Certificate.SharedKeys.v33144,
       maskMove611)]⟩,
     ⟨(blockIndex 60), (blockIndex 135), mark60, mark135, template130, [
       (EN.Certificate.SharedKeys.v22829, maskMove245), (EN.Certificate.SharedKeys.v33150,
       maskMove611)]⟩,
     ⟨(blockIndex 60), (blockIndex 139), mark60, mark139, template130, [
       (EN.Certificate.SharedKeys.v22820, maskMove245), (EN.Certificate.SharedKeys.v33154,
       maskMove611)]⟩,
     ⟨(blockIndex 60), (blockIndex 140), mark60, mark140, template130, [
       (EN.Certificate.SharedKeys.v22827, maskMove245), (EN.Certificate.SharedKeys.v33159,
       maskMove611)]⟩,
     ⟨(blockIndex 60), (blockIndex 141), mark60, mark141, template131, [
       (EN.Certificate.SharedKeys.v26683, maskMove248), (EN.Certificate.SharedKeys.v33238,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 142), mark60, mark142, template131, [
       (EN.Certificate.SharedKeys.v26655, maskMove248), (EN.Certificate.SharedKeys.v33259,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 143), mark60, mark143, template131, [
       (EN.Certificate.SharedKeys.v26684, maskMove248), (EN.Certificate.SharedKeys.v33268,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 144), mark60, mark144, template131, [
       (EN.Certificate.SharedKeys.v26686, maskMove248), (EN.Certificate.SharedKeys.v33276,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 145), mark60, mark145, template131, [
       (EN.Certificate.SharedKeys.v26685, maskMove248), (EN.Certificate.SharedKeys.v33249,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 146), mark60, mark146, template131, [
       (EN.Certificate.SharedKeys.v26665, maskMove248), (EN.Certificate.SharedKeys.v33283,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 147), mark60, mark147, template131, [
       (EN.Certificate.SharedKeys.v26687, maskMove248), (EN.Certificate.SharedKeys.v33289,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 148), mark60, mark148, template131, [
       (EN.Certificate.SharedKeys.v26688, maskMove248), (EN.Certificate.SharedKeys.v33294,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 149), mark60, mark149, template131, [
       (EN.Certificate.SharedKeys.v26674, maskMove248), (EN.Certificate.SharedKeys.v33298,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 150), mark60, mark150, template131, [
       (EN.Certificate.SharedKeys.v26689, maskMove248), (EN.Certificate.SharedKeys.v33303,
       maskMove614)]⟩,
     ⟨(blockIndex 60), (blockIndex 161), mark60, mark161, template132, [
       (EN.Certificate.SharedKeys.v28963, maskMove256), (EN.Certificate.SharedKeys.v33885,
       maskMove623)]⟩,
     ⟨(blockIndex 60), (blockIndex 162), mark60, mark162, template132, [
       (EN.Certificate.SharedKeys.v28974, maskMove256), (EN.Certificate.SharedKeys.v33907,
       maskMove623)]⟩,
     ⟨(blockIndex 60), (blockIndex 163), mark60, mark163, template132, [
       (EN.Certificate.SharedKeys.v28990, maskMove256), (EN.Certificate.SharedKeys.v33915,
       maskMove623)]⟩,
     ⟨(blockIndex 60), (blockIndex 164), mark60, mark164, template132, [
       (EN.Certificate.SharedKeys.v28995, maskMove256), (EN.Certificate.SharedKeys.v33921,
       maskMove623)]⟩,
     ⟨(blockIndex 60), (blockIndex 165), mark60, mark165, template132, [
       (EN.Certificate.SharedKeys.v28983, maskMove256), (EN.Certificate.SharedKeys.v33897,
       maskMove623)]⟩,
     ⟨(blockIndex 60), (blockIndex 170), mark60, mark170, template132, [
       (EN.Certificate.SharedKeys.v28998, maskMove256), (EN.Certificate.SharedKeys.v33925,
       maskMove623)]⟩,
     ⟨(blockIndex 60), (blockIndex 171), mark60, mark171, template132, [
       (EN.Certificate.SharedKeys.v29001, maskMove256), (EN.Certificate.SharedKeys.v33930,
       maskMove623)]⟩,
     ⟨(blockIndex 60), (blockIndex 255), mark60, mark255, template133, [
       (EN.Certificate.SharedKeys.v30312, maskMove348), (EN.Certificate.SharedKeys.v35897,
       maskMove707)]⟩,
     ⟨(blockIndex 60), (blockIndex 256), mark60, mark256, template133, [
       (EN.Certificate.SharedKeys.v30304, maskMove348), (EN.Certificate.SharedKeys.v35902,
       maskMove707)]⟩,
     ⟨(blockIndex 60), (blockIndex 257), mark60, mark257, template133, [
       (EN.Certificate.SharedKeys.v30310, maskMove348), (EN.Certificate.SharedKeys.v35907,
       maskMove707)]⟩,
     ⟨(blockIndex 60), (blockIndex 262), mark60, mark262, template133, [
       (EN.Certificate.SharedKeys.v30311, maskMove348), (EN.Certificate.SharedKeys.v35893,
       maskMove707)]⟩,
     ⟨(blockIndex 60), (blockIndex 264), mark60, mark264, template134, [
       (EN.Certificate.SharedKeys.v34870, maskMove352), (EN.Certificate.SharedKeys.v35941,
       maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 265), mark60, mark265, template134, [
       (EN.Certificate.SharedKeys.v34883, maskMove352), (EN.Certificate.SharedKeys.v35946,
       maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 266), mark60, mark266, template134, [
       (EN.Certificate.SharedKeys.v34891, maskMove352), (EN.Certificate.SharedKeys.v35952,
       maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 268), mark60, mark268, template134, [
       (EN.Certificate.SharedKeys.v34877, maskMove352), (EN.Certificate.SharedKeys.v35917,
       maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 269), mark60, mark269, template134, [
       (EN.Certificate.SharedKeys.v34895, maskMove352), (EN.Certificate.SharedKeys.v35955,
       maskMove712)]⟩] (by checked_rfl)

end Representatives2752

namespace Representatives2784


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 270), mark60, mark270, template134, [
      (EN.Certificate.SharedKeys.v34900, maskMove352), (EN.Certificate.SharedKeys.v35958,
      maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 272), mark60, mark272, template134, [
       (EN.Certificate.SharedKeys.v34903, maskMove352), (EN.Certificate.SharedKeys.v35935,
       maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 284), mark60, mark284, template135, [
       (EN.Certificate.SharedKeys.v35168, maskMove364), (EN.Certificate.SharedKeys.v35986,
       maskMove724)]⟩,
     ⟨(blockIndex 60), (blockIndex 285), mark60, mark285, template135, [
       (EN.Certificate.SharedKeys.v35182, maskMove364), (EN.Certificate.SharedKeys.v35991,
       maskMove724)]⟩,
     ⟨(blockIndex 60), (blockIndex 286), mark60, mark286, template135, [
       (EN.Certificate.SharedKeys.v35189, maskMove364), (EN.Certificate.SharedKeys.v35996,
       maskMove724)]⟩,
     ⟨(blockIndex 60), (blockIndex 288), mark60, mark288, template135, [
       (EN.Certificate.SharedKeys.v35176, maskMove364), (EN.Certificate.SharedKeys.v35969,
       maskMove724)]⟩,
     ⟨(blockIndex 60), (blockIndex 293), mark60, mark293, template135, [
       (EN.Certificate.SharedKeys.v35192, maskMove364), (EN.Certificate.SharedKeys.v35982,
       maskMove724)]⟩,
     ⟨(blockIndex 60), (blockIndex 295), mark60, mark295, template136, [
       (EN.Certificate.SharedKeys.v30647, maskMove392), (EN.Certificate.SharedKeys.v36021,
       maskMove767)]⟩,
     ⟨(blockIndex 60), (blockIndex 296), mark60, mark296, template136, [
       (EN.Certificate.SharedKeys.v30634, maskMove392), (EN.Certificate.SharedKeys.v36026,
       maskMove767)]⟩,
     ⟨(blockIndex 60), (blockIndex 297), mark60, mark297, template136, [
       (EN.Certificate.SharedKeys.v30645, maskMove392), (EN.Certificate.SharedKeys.v36031,
       maskMove767)]⟩,
     ⟨(blockIndex 60), (blockIndex 302), mark60, mark302, template136, [
       (EN.Certificate.SharedKeys.v30640, maskMove392), (EN.Certificate.SharedKeys.v36004,
       maskMove767)]⟩,
     ⟨(blockIndex 60), (blockIndex 303), mark60, mark303, template136, [
       (EN.Certificate.SharedKeys.v30646, maskMove392), (EN.Certificate.SharedKeys.v36017,
       maskMove767)]⟩,
     ⟨(blockIndex 60), (blockIndex 305), mark60, mark305, template137, [
       (EN.Certificate.SharedKeys.v35648, maskMove396), (EN.Certificate.SharedKeys.v36075,
       maskMove772)]⟩,
     ⟨(blockIndex 60), (blockIndex 306), mark60, mark306, template137, [
       (EN.Certificate.SharedKeys.v35653, maskMove396), (EN.Certificate.SharedKeys.v36080,
       maskMove772)]⟩,
     ⟨(blockIndex 60), (blockIndex 307), mark60, mark307, template137, [
       (EN.Certificate.SharedKeys.v35659, maskMove396), (EN.Certificate.SharedKeys.v36086,
       maskMove772)]⟩,
     ⟨(blockIndex 60), (blockIndex 309), mark60, mark309, template137, [
       (EN.Certificate.SharedKeys.v35648, maskMove397), (EN.Certificate.SharedKeys.v36042,
       maskMove772)]⟩,
     ⟨(blockIndex 60), (blockIndex 310), mark60, mark310, template137, [
       (EN.Certificate.SharedKeys.v35664, maskMove396), (EN.Certificate.SharedKeys.v36089,
       maskMove772)]⟩,
     ⟨(blockIndex 60), (blockIndex 311), mark60, mark311, template137, [
       (EN.Certificate.SharedKeys.v35669, maskMove396), (EN.Certificate.SharedKeys.v36092,
       maskMove772)]⟩,
     ⟨(blockIndex 60), (blockIndex 313), mark60, mark313, template137, [
       (EN.Certificate.SharedKeys.v35664, maskMove397), (EN.Certificate.SharedKeys.v36051,
       maskMove772)]⟩,
     ⟨(blockIndex 60), (blockIndex 314), mark60, mark314, template137, [
       (EN.Certificate.SharedKeys.v35669, maskMove397), (EN.Certificate.SharedKeys.v36069,
       maskMove772)]⟩,
     ⟨(blockIndex 60), (blockIndex 327), mark60, mark327, template138, [
       (EN.Certificate.SharedKeys.v35869, maskMove409), (EN.Certificate.SharedKeys.v36128,
       maskMove789)]⟩,
     ⟨(blockIndex 60), (blockIndex 328), mark60, mark328, template138, [
       (EN.Certificate.SharedKeys.v35874, maskMove409), (EN.Certificate.SharedKeys.v36133,
       maskMove789)]⟩,
     ⟨(blockIndex 60), (blockIndex 329), mark60, mark329, template138, [
       (EN.Certificate.SharedKeys.v35879, maskMove409), (EN.Certificate.SharedKeys.v36138,
       maskMove789)]⟩,
     ⟨(blockIndex 60), (blockIndex 331), mark60, mark331, template138, [
       (EN.Certificate.SharedKeys.v35869, maskMove410), (EN.Certificate.SharedKeys.v36104,
       maskMove789)]⟩,
     ⟨(blockIndex 60), (blockIndex 336), mark60, mark336, template138, [
       (EN.Certificate.SharedKeys.v35874, maskMove412), (EN.Certificate.SharedKeys.v36111,
       maskMove789)]⟩,
     ⟨(blockIndex 60), (blockIndex 337), mark60, mark337, template138, [
       (EN.Certificate.SharedKeys.v35879, maskMove412), (EN.Certificate.SharedKeys.v36124,
       maskMove789)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), mark61, mark61, template166, [
       (EN.Certificate.SharedKeys.v19979, maskMove170), (EN.Certificate.SharedKeys.v23871,
       maskMove536)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), mark61, mark62, template166, [
       (EN.Certificate.SharedKeys.v19980, maskMove170), (EN.Certificate.SharedKeys.v23872,
       maskMove536)]⟩,
     ⟨(blockIndex 61), (blockIndex 63), mark61, mark63, template166, [
       (EN.Certificate.SharedKeys.v19982, maskMove170), (EN.Certificate.SharedKeys.v23874,
       maskMove536)]⟩,
     ⟨(blockIndex 61), (blockIndex 65), mark61, mark65, template166, [
       (EN.Certificate.SharedKeys.v19981, maskMove171), (EN.Certificate.SharedKeys.v23873,
       maskMove537)]⟩,
     ⟨(blockIndex 61), (blockIndex 66), mark61, mark66, template166, [
       (EN.Certificate.SharedKeys.v19983, maskMove170), (EN.Certificate.SharedKeys.v23875,
       maskMove536)]⟩,
     ⟨(blockIndex 61), (blockIndex 67), mark61, mark67, template166, [
       (EN.Certificate.SharedKeys.v19984, maskMove170), (EN.Certificate.SharedKeys.v23876,
       maskMove536)]⟩] (by checked_rfl)

end Representatives2784

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2816


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 69), mark61, mark69, template166, [
      (EN.Certificate.SharedKeys.v19985, maskMove171), (EN.Certificate.SharedKeys.v23877,
      maskMove537)]⟩,
     ⟨(blockIndex 61), (blockIndex 70), mark61, mark70, template167, [
       (EN.Certificate.SharedKeys.v20436, maskMove177), (EN.Certificate.SharedKeys.v23983,
       maskMove540)]⟩,
     ⟨(blockIndex 61), (blockIndex 71), mark61, mark71, template167, [
       (EN.Certificate.SharedKeys.v20437, maskMove177), (EN.Certificate.SharedKeys.v23984,
       maskMove540)]⟩,
     ⟨(blockIndex 61), (blockIndex 72), mark61, mark72, template167, [
       (EN.Certificate.SharedKeys.v20439, maskMove177), (EN.Certificate.SharedKeys.v23986,
       maskMove540)]⟩,
     ⟨(blockIndex 61), (blockIndex 74), mark61, mark74, template167, [
       (EN.Certificate.SharedKeys.v20437, maskMove179), (EN.Certificate.SharedKeys.v23984,
       maskMove542)]⟩,
     ⟨(blockIndex 61), (blockIndex 75), mark61, mark75, template167, [
       (EN.Certificate.SharedKeys.v20439, maskMove179), (EN.Certificate.SharedKeys.v23986,
       maskMove542)]⟩,
     ⟨(blockIndex 61), (blockIndex 77), mark61, mark77, template167, [
       (EN.Certificate.SharedKeys.v20438, maskMove179), (EN.Certificate.SharedKeys.v23985,
       maskMove542)]⟩,
     ⟨(blockIndex 61), (blockIndex 78), mark61, mark78, template167, [
       (EN.Certificate.SharedKeys.v20440, maskMove177), (EN.Certificate.SharedKeys.v23987,
       maskMove540)]⟩,
     ⟨(blockIndex 61), (blockIndex 79), mark61, mark79, template168, [
       (EN.Certificate.SharedKeys.v20598, maskMove182), (EN.Certificate.SharedKeys.v24053,
       maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 80), mark61, mark80, template168, [
       (EN.Certificate.SharedKeys.v20599, maskMove182), (EN.Certificate.SharedKeys.v24054,
       maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 81), mark61, mark81, template168, [
       (EN.Certificate.SharedKeys.v20602, maskMove182), (EN.Certificate.SharedKeys.v24056,
       maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 83), mark61, mark83, template168, [
       (EN.Certificate.SharedKeys.v20600, maskMove182), (EN.Certificate.SharedKeys.v24054,
       maskMove549)]⟩,
     ⟨(blockIndex 61), (blockIndex 84), mark61, mark84, template168, [
       (EN.Certificate.SharedKeys.v20603, maskMove182), (EN.Certificate.SharedKeys.v24057,
       maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 85), mark61, mark85, template168, [
       (EN.Certificate.SharedKeys.v20605, maskMove182), (EN.Certificate.SharedKeys.v24058,
       maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 87), mark61, mark87, template168, [
       (EN.Certificate.SharedKeys.v20604, maskMove182), (EN.Certificate.SharedKeys.v24057,
       maskMove549)]⟩,
     ⟨(blockIndex 61), (blockIndex 88), mark61, mark88, template168, [
       (EN.Certificate.SharedKeys.v20606, maskMove182), (EN.Certificate.SharedKeys.v24059,
       maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 104), mark61, mark104, template169, [
       (EN.Certificate.SharedKeys.v25017, maskMove209), (EN.Certificate.SharedKeys.v29858,
       maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 105), mark61, mark105, template169, [
       (EN.Certificate.SharedKeys.v25018, maskMove209), (EN.Certificate.SharedKeys.v29860,
       maskMove575)]⟩,
     ⟨(blockIndex 61), (blockIndex 106), mark61, mark106, template169, [
       (EN.Certificate.SharedKeys.v25018, maskMove210), (EN.Certificate.SharedKeys.v29860,
       maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 107), mark61, mark107, template169, [
       (EN.Certificate.SharedKeys.v25020, maskMove209), (EN.Certificate.SharedKeys.v29861,
       maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 108), mark61, mark108, template169, [
       (EN.Certificate.SharedKeys.v25019, maskMove209), (EN.Certificate.SharedKeys.v29859,
       maskMove575)]⟩,
     ⟨(blockIndex 61), (blockIndex 109), mark61, mark109, template169, [
       (EN.Certificate.SharedKeys.v25021, maskMove209), (EN.Certificate.SharedKeys.v29862,
       maskMove575)]⟩,
     ⟨(blockIndex 61), (blockIndex 110), mark61, mark110, template169, [
       (EN.Certificate.SharedKeys.v25021, maskMove210), (EN.Certificate.SharedKeys.v29862,
       maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 111), mark61, mark111, template169, [
       (EN.Certificate.SharedKeys.v25022, maskMove209), (EN.Certificate.SharedKeys.v29863,
       maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 112), mark61, mark112, template169, [
       (EN.Certificate.SharedKeys.v25023, maskMove210), (EN.Certificate.SharedKeys.v29865,
       maskMove575)]⟩,
     ⟨(blockIndex 61), (blockIndex 113), mark61, mark113, template170, [
       (EN.Certificate.SharedKeys.v25392, maskMove212), (EN.Certificate.SharedKeys.v30024,
       maskMove578)]⟩,
     ⟨(blockIndex 61), (blockIndex 114), mark61, mark114, template170, [
       (EN.Certificate.SharedKeys.v25393, maskMove212), (EN.Certificate.SharedKeys.v30026,
       maskMove578)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), mark61, mark115, template170, [
       (EN.Certificate.SharedKeys.v25394, maskMove212), (EN.Certificate.SharedKeys.v30027,
       maskMove578)]⟩,
     ⟨(blockIndex 61), (blockIndex 116), mark61, mark116, template170, [
       (EN.Certificate.SharedKeys.v25396, maskMove212), (EN.Certificate.SharedKeys.v30028,
       maskMove578)]⟩,
     ⟨(blockIndex 61), (blockIndex 117), mark61, mark117, template170, [
       (EN.Certificate.SharedKeys.v25394, maskMove213), (EN.Certificate.SharedKeys.v30027,
       maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 118), mark61, mark118, template170, [
       (EN.Certificate.SharedKeys.v25393, maskMove213), (EN.Certificate.SharedKeys.v30026,
       maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 119), mark61, mark119, template170, [
       (EN.Certificate.SharedKeys.v25396, maskMove213), (EN.Certificate.SharedKeys.v30028,
       maskMove579)]⟩] (by checked_rfl)

end Representatives2816

namespace Representatives2848


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 120), mark61, mark120, template170, [
      (EN.Certificate.SharedKeys.v25395, maskMove213), (EN.Certificate.SharedKeys.v30025,
      maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 121), mark61, mark121, template170, [
       (EN.Certificate.SharedKeys.v25397, maskMove213), (EN.Certificate.SharedKeys.v30030,
       maskMove578)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), mark61, mark122, template171, [
       (EN.Certificate.SharedKeys.v25528, maskMove217), (EN.Certificate.SharedKeys.v30145,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 123), mark61, mark123, template171, [
       (EN.Certificate.SharedKeys.v25529, maskMove217), (EN.Certificate.SharedKeys.v30148,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 124), mark61, mark124, template171, [
       (EN.Certificate.SharedKeys.v25530, maskMove217), (EN.Certificate.SharedKeys.v30149,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), mark61, mark125, template171, [
       (EN.Certificate.SharedKeys.v25532, maskMove217), (EN.Certificate.SharedKeys.v30150,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), mark61, mark126, template171, [
       (EN.Certificate.SharedKeys.v25530, maskMove218), (EN.Certificate.SharedKeys.v30146,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), mark61, mark127, template171, [
       (EN.Certificate.SharedKeys.v25533, maskMove217), (EN.Certificate.SharedKeys.v30152,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), mark61, mark128, template171, [
       (EN.Certificate.SharedKeys.v25534, maskMove217), (EN.Certificate.SharedKeys.v30153,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 129), mark61, mark129, template171, [
       (EN.Certificate.SharedKeys.v25535, maskMove217), (EN.Certificate.SharedKeys.v30154,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 130), mark61, mark130, template171, [
       (EN.Certificate.SharedKeys.v25534, maskMove218), (EN.Certificate.SharedKeys.v30151,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), mark61, mark131, template171, [
       (EN.Certificate.SharedKeys.v25537, maskMove217), (EN.Certificate.SharedKeys.v30156,
       maskMove582)]⟩,
     ⟨(blockIndex 61), (blockIndex 132), mark61, mark132, template172, [
       (EN.Certificate.SharedKeys.v27879, maskMove247), (EN.Certificate.SharedKeys.v33584,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 133), mark61, mark133, template172, [
       (EN.Certificate.SharedKeys.v27869, maskMove247), (EN.Certificate.SharedKeys.v33585,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 134), mark61, mark134, template172, [
       (EN.Certificate.SharedKeys.v27880, maskMove247), (EN.Certificate.SharedKeys.v33587,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 135), mark61, mark135, template172, [
       (EN.Certificate.SharedKeys.v27881, maskMove247), (EN.Certificate.SharedKeys.v33588,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 136), mark61, mark136, template172, [
       (EN.Certificate.SharedKeys.v27883, maskMove247), (EN.Certificate.SharedKeys.v33589,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 137), mark61, mark137, template172, [
       (EN.Certificate.SharedKeys.v27886, maskMove247), (EN.Certificate.SharedKeys.v33590,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 138), mark61, mark138, template172, [
       (EN.Certificate.SharedKeys.v27887, maskMove247), (EN.Certificate.SharedKeys.v33591,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 139), mark61, mark139, template172, [
       (EN.Certificate.SharedKeys.v27884, maskMove247), (EN.Certificate.SharedKeys.v33592,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 140), mark61, mark140, template172, [
       (EN.Certificate.SharedKeys.v27888, maskMove247), (EN.Certificate.SharedKeys.v33594,
       maskMove613)]⟩,
     ⟨(blockIndex 61), (blockIndex 141), mark61, mark141, template173, [
       (EN.Certificate.SharedKeys.v28031, maskMove249), (EN.Certificate.SharedKeys.v33740,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 142), mark61, mark142, template173, [
       (EN.Certificate.SharedKeys.v28032, maskMove249), (EN.Certificate.SharedKeys.v33742,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 143), mark61, mark143, template173, [
       (EN.Certificate.SharedKeys.v28034, maskMove249), (EN.Certificate.SharedKeys.v33744,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 144), mark61, mark144, template173, [
       (EN.Certificate.SharedKeys.v28036, maskMove249), (EN.Certificate.SharedKeys.v33745,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 145), mark61, mark145, template173, [
       (EN.Certificate.SharedKeys.v28033, maskMove249), (EN.Certificate.SharedKeys.v33741,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 146), mark61, mark146, template173, [
       (EN.Certificate.SharedKeys.v28037, maskMove249), (EN.Certificate.SharedKeys.v33746,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 147), mark61, mark147, template173, [
       (EN.Certificate.SharedKeys.v28038, maskMove249), (EN.Certificate.SharedKeys.v33747,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 148), mark61, mark148, template173, [
       (EN.Certificate.SharedKeys.v28039, maskMove249), (EN.Certificate.SharedKeys.v33748,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 149), mark61, mark149, template173, [
       (EN.Certificate.SharedKeys.v28040, maskMove249), (EN.Certificate.SharedKeys.v33749,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 150), mark61, mark150, template173, [
       (EN.Certificate.SharedKeys.v28042, maskMove249), (EN.Certificate.SharedKeys.v33751,
       maskMove615)]⟩,
     ⟨(blockIndex 61), (blockIndex 151), mark61, mark151, template174, [
       (EN.Certificate.SharedKeys.v29269, maskMove255), (EN.Certificate.SharedKeys.v34104,
       maskMove622)]⟩] (by checked_rfl)

end Representatives2848

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2880


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 152), mark61, mark152, template174, [
      (EN.Certificate.SharedKeys.v29270, maskMove255), (EN.Certificate.SharedKeys.v34105,
      maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 153), mark61, mark153, template174, [
       (EN.Certificate.SharedKeys.v29271, maskMove255), (EN.Certificate.SharedKeys.v34107,
       maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 154), mark61, mark154, template174, [
       (EN.Certificate.SharedKeys.v29273, maskMove255), (EN.Certificate.SharedKeys.v34108,
       maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 155), mark61, mark155, template174, [
       (EN.Certificate.SharedKeys.v29274, maskMove255), (EN.Certificate.SharedKeys.v34110,
       maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 156), mark61, mark156, template174, [
       (EN.Certificate.SharedKeys.v29276, maskMove255), (EN.Certificate.SharedKeys.v34111,
       maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 157), mark61, mark157, template174, [
       (EN.Certificate.SharedKeys.v29277, maskMove255), (EN.Certificate.SharedKeys.v34112,
       maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 158), mark61, mark158, template174, [
       (EN.Certificate.SharedKeys.v29275, maskMove255), (EN.Certificate.SharedKeys.v34109,
       maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 159), mark61, mark159, template174, [
       (EN.Certificate.SharedKeys.v29278, maskMove255), (EN.Certificate.SharedKeys.v34113,
       maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 160), mark61, mark160, template174, [
       (EN.Certificate.SharedKeys.v29280, maskMove255), (EN.Certificate.SharedKeys.v34115,
       maskMove622)]⟩,
     ⟨(blockIndex 61), (blockIndex 161), mark61, mark161, template175, [
       (EN.Certificate.SharedKeys.v29569, maskMove258), (EN.Certificate.SharedKeys.v34286,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 162), mark61, mark162, template175, [
       (EN.Certificate.SharedKeys.v29570, maskMove258), (EN.Certificate.SharedKeys.v34288,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 163), mark61, mark163, template175, [
       (EN.Certificate.SharedKeys.v29572, maskMove258), (EN.Certificate.SharedKeys.v34290,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 164), mark61, mark164, template175, [
       (EN.Certificate.SharedKeys.v29574, maskMove258), (EN.Certificate.SharedKeys.v34291,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 165), mark61, mark165, template175, [
       (EN.Certificate.SharedKeys.v29571, maskMove258), (EN.Certificate.SharedKeys.v34287,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 166), mark61, mark166, template175, [
       (EN.Certificate.SharedKeys.v29575, maskMove258), (EN.Certificate.SharedKeys.v34293,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 167), mark61, mark167, template175, [
       (EN.Certificate.SharedKeys.v29577, maskMove258), (EN.Certificate.SharedKeys.v34294,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 168), mark61, mark168, template175, [
       (EN.Certificate.SharedKeys.v29578, maskMove258), (EN.Certificate.SharedKeys.v34295,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 169), mark61, mark169, template175, [
       (EN.Certificate.SharedKeys.v29576, maskMove258), (EN.Certificate.SharedKeys.v34292,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 170), mark61, mark170, template175, [
       (EN.Certificate.SharedKeys.v29579, maskMove258), (EN.Certificate.SharedKeys.v34296,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 171), mark61, mark171, template175, [
       (EN.Certificate.SharedKeys.v29581, maskMove258), (EN.Certificate.SharedKeys.v34298,
       maskMove625)]⟩,
     ⟨(blockIndex 61), (blockIndex 255), mark61, mark255, template176, [
       (EN.Certificate.SharedKeys.v35003, maskMove350), (EN.Certificate.SharedKeys.v36165,
       maskMove710)]⟩,
     ⟨(blockIndex 61), (blockIndex 256), mark61, mark256, template176, [
       (EN.Certificate.SharedKeys.v35004, maskMove350), (EN.Certificate.SharedKeys.v36167,
       maskMove710)]⟩,
     ⟨(blockIndex 61), (blockIndex 257), mark61, mark257, template176, [
       (EN.Certificate.SharedKeys.v35006, maskMove350), (EN.Certificate.SharedKeys.v36168,
       maskMove710)]⟩,
     ⟨(blockIndex 61), (blockIndex 259), mark61, mark259, template176, [
       (EN.Certificate.SharedKeys.v35007, maskMove350), (EN.Certificate.SharedKeys.v36169,
       maskMove710)]⟩,
     ⟨(blockIndex 61), (blockIndex 260), mark61, mark260, template176, [
       (EN.Certificate.SharedKeys.v35008, maskMove350), (EN.Certificate.SharedKeys.v36170,
       maskMove710)]⟩,
     ⟨(blockIndex 61), (blockIndex 262), mark61, mark262, template176, [
       (EN.Certificate.SharedKeys.v35009, maskMove350), (EN.Certificate.SharedKeys.v36172,
       maskMove710)]⟩,
     ⟨(blockIndex 61), (blockIndex 264), mark61, mark264, template177, [
       (EN.Certificate.SharedKeys.v35087, maskMove353), (EN.Certificate.SharedKeys.v36216,
       maskMove714)]⟩,
     ⟨(blockIndex 61), (blockIndex 265), mark61, mark265, template177, [
       (EN.Certificate.SharedKeys.v35089, maskMove353), (EN.Certificate.SharedKeys.v36219,
       maskMove714)]⟩,
     ⟨(blockIndex 61), (blockIndex 266), mark61, mark266, template177, [
       (EN.Certificate.SharedKeys.v35091, maskMove353), (EN.Certificate.SharedKeys.v36220,
       maskMove714)]⟩,
     ⟨(blockIndex 61), (blockIndex 268), mark61, mark268, template177, [
       (EN.Certificate.SharedKeys.v35088, maskMove353), (EN.Certificate.SharedKeys.v36217,
       maskMove714)]⟩,
     ⟨(blockIndex 61), (blockIndex 269), mark61, mark269, template177, [
       (EN.Certificate.SharedKeys.v35092, maskMove353), (EN.Certificate.SharedKeys.v36221,
       maskMove714)]⟩,
     ⟨(blockIndex 61), (blockIndex 270), mark61, mark270, template177, [
       (EN.Certificate.SharedKeys.v35093, maskMove353), (EN.Certificate.SharedKeys.v36222,
       maskMove714)]⟩] (by checked_rfl)

end Representatives2880

namespace Representatives2912


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 272), mark61, mark272, template177, [
      (EN.Certificate.SharedKeys.v35094, maskMove353), (EN.Certificate.SharedKeys.v36224,
      maskMove714)]⟩,
     ⟨(blockIndex 61), (blockIndex 274), mark61, mark274, template178, [
       (EN.Certificate.SharedKeys.v35292, maskMove362), (EN.Certificate.SharedKeys.v36282,
       maskMove722)]⟩,
     ⟨(blockIndex 61), (blockIndex 275), mark61, mark275, template178, [
       (EN.Certificate.SharedKeys.v35293, maskMove362), (EN.Certificate.SharedKeys.v36284,
       maskMove722)]⟩,
     ⟨(blockIndex 61), (blockIndex 276), mark61, mark276, template178, [
       (EN.Certificate.SharedKeys.v35295, maskMove362), (EN.Certificate.SharedKeys.v36285,
       maskMove722)]⟩,
     ⟨(blockIndex 61), (blockIndex 278), mark61, mark278, template178, [
       (EN.Certificate.SharedKeys.v35297, maskMove362), (EN.Certificate.SharedKeys.v36287,
       maskMove722)]⟩,
     ⟨(blockIndex 61), (blockIndex 279), mark61, mark279, template178, [
       (EN.Certificate.SharedKeys.v35298, maskMove362), (EN.Certificate.SharedKeys.v36288,
       maskMove722)]⟩,
     ⟨(blockIndex 61), (blockIndex 281), mark61, mark281, template178, [
       (EN.Certificate.SharedKeys.v35296, maskMove362), (EN.Certificate.SharedKeys.v36286,
       maskMove722)]⟩,
     ⟨(blockIndex 61), (blockIndex 282), mark61, mark282, template178, [
       (EN.Certificate.SharedKeys.v35299, maskMove362), (EN.Certificate.SharedKeys.v36290,
       maskMove722)]⟩,
     ⟨(blockIndex 61), (blockIndex 284), mark61, mark284, template179, [
       (EN.Certificate.SharedKeys.v35394, maskMove366), (EN.Certificate.SharedKeys.v36343,
       maskMove727)]⟩,
     ⟨(blockIndex 61), (blockIndex 285), mark61, mark285, template179, [
       (EN.Certificate.SharedKeys.v35396, maskMove366), (EN.Certificate.SharedKeys.v36346,
       maskMove727)]⟩,
     ⟨(blockIndex 61), (blockIndex 286), mark61, mark286, template179, [
       (EN.Certificate.SharedKeys.v35398, maskMove366), (EN.Certificate.SharedKeys.v36347,
       maskMove727)]⟩,
     ⟨(blockIndex 61), (blockIndex 288), mark61, mark288, template179, [
       (EN.Certificate.SharedKeys.v35395, maskMove366), (EN.Certificate.SharedKeys.v36344,
       maskMove727)]⟩,
     ⟨(blockIndex 61), (blockIndex 289), mark61, mark289, template179, [
       (EN.Certificate.SharedKeys.v35400, maskMove366), (EN.Certificate.SharedKeys.v36349,
       maskMove727)]⟩,
     ⟨(blockIndex 61), (blockIndex 290), mark61, mark290, template179, [
       (EN.Certificate.SharedKeys.v35401, maskMove366), (EN.Certificate.SharedKeys.v36350,
       maskMove727)]⟩,
     ⟨(blockIndex 61), (blockIndex 292), mark61, mark292, template179, [
       (EN.Certificate.SharedKeys.v35399, maskMove366), (EN.Certificate.SharedKeys.v36348,
       maskMove727)]⟩,
     ⟨(blockIndex 61), (blockIndex 293), mark61, mark293, template179, [
       (EN.Certificate.SharedKeys.v35402, maskMove366), (EN.Certificate.SharedKeys.v36352,
       maskMove727)]⟩,
     ⟨(blockIndex 61), (blockIndex 295), mark61, mark295, template180, [
       (EN.Certificate.SharedKeys.v35774, maskMove394), (EN.Certificate.SharedKeys.v36454,
       maskMove770)]⟩,
     ⟨(blockIndex 61), (blockIndex 296), mark61, mark296, template180, [
       (EN.Certificate.SharedKeys.v35775, maskMove394), (EN.Certificate.SharedKeys.v36455,
       maskMove770)]⟩,
     ⟨(blockIndex 61), (blockIndex 297), mark61, mark297, template180, [
       (EN.Certificate.SharedKeys.v35777, maskMove394), (EN.Certificate.SharedKeys.v36457,
       maskMove770)]⟩,
     ⟨(blockIndex 61), (blockIndex 299), mark61, mark299, template180, [
       (EN.Certificate.SharedKeys.v35778, maskMove394), (EN.Certificate.SharedKeys.v36461,
       maskMove770)]⟩,
     ⟨(blockIndex 61), (blockIndex 300), mark61, mark300, template180, [
       (EN.Certificate.SharedKeys.v35779, maskMove394), (EN.Certificate.SharedKeys.v36462,
       maskMove770)]⟩,
     ⟨(blockIndex 61), (blockIndex 302), mark61, mark302, template180, [
       (EN.Certificate.SharedKeys.v35780, maskMove394), (EN.Certificate.SharedKeys.v36458,
       maskMove770)]⟩,
     ⟨(blockIndex 61), (blockIndex 303), mark61, mark303, template180, [
       (EN.Certificate.SharedKeys.v35781, maskMove394), (EN.Certificate.SharedKeys.v36460,
       maskMove770)]⟩,
     ⟨(blockIndex 61), (blockIndex 305), mark61, mark305, template181, [
       (EN.Certificate.SharedKeys.v35825, maskMove398), (EN.Certificate.SharedKeys.v36526,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 306), mark61, mark306, template181, [
       (EN.Certificate.SharedKeys.v35827, maskMove398), (EN.Certificate.SharedKeys.v36527,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 307), mark61, mark307, template181, [
       (EN.Certificate.SharedKeys.v35829, maskMove398), (EN.Certificate.SharedKeys.v36529,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 309), mark61, mark309, template181, [
       (EN.Certificate.SharedKeys.v35826, maskMove398), (EN.Certificate.SharedKeys.v36516,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 310), mark61, mark310, template181, [
       (EN.Certificate.SharedKeys.v35830, maskMove398), (EN.Certificate.SharedKeys.v36533,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 311), mark61, mark311, template181, [
       (EN.Certificate.SharedKeys.v35831, maskMove398), (EN.Certificate.SharedKeys.v36534,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 313), mark61, mark313, template181, [
       (EN.Certificate.SharedKeys.v35832, maskMove398), (EN.Certificate.SharedKeys.v36530,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 314), mark61, mark314, template181, [
       (EN.Certificate.SharedKeys.v35833, maskMove398), (EN.Certificate.SharedKeys.v36532,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 316), mark61, mark316, template182, [
       (EN.Certificate.SharedKeys.v36033, maskMove407), (EN.Certificate.SharedKeys.v36587,
       maskMove785)]⟩] (by checked_rfl)

end Representatives2912

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives2944


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 317), mark61, mark317, template182, [
      (EN.Certificate.SharedKeys.v36034, maskMove407), (EN.Certificate.SharedKeys.v36588,
      maskMove785)]⟩,
     ⟨(blockIndex 61), (blockIndex 318), mark61, mark318, template182, [
       (EN.Certificate.SharedKeys.v36036, maskMove407), (EN.Certificate.SharedKeys.v36590,
       maskMove785)]⟩,
     ⟨(blockIndex 61), (blockIndex 320), mark61, mark320, template182, [
       (EN.Certificate.SharedKeys.v36038, maskMove407), (EN.Certificate.SharedKeys.v36595,
       maskMove785)]⟩,
     ⟨(blockIndex 61), (blockIndex 321), mark61, mark321, template182, [
       (EN.Certificate.SharedKeys.v36039, maskMove407), (EN.Certificate.SharedKeys.v36596,
       maskMove785)]⟩,
     ⟨(blockIndex 61), (blockIndex 323), mark61, mark323, template182, [
       (EN.Certificate.SharedKeys.v36037, maskMove407), (EN.Certificate.SharedKeys.v36591,
       maskMove785)]⟩,
     ⟨(blockIndex 61), (blockIndex 324), mark61, mark324, template182, [
       (EN.Certificate.SharedKeys.v36040, maskMove407), (EN.Certificate.SharedKeys.v36592,
       maskMove785)]⟩,
     ⟨(blockIndex 61), (blockIndex 325), mark61, mark325, template182, [
       (EN.Certificate.SharedKeys.v36041, maskMove407), (EN.Certificate.SharedKeys.v36594,
       maskMove785)]⟩,
     ⟨(blockIndex 61), (blockIndex 327), mark61, mark327, template183, [
       (EN.Certificate.SharedKeys.v36094, maskMove414), (EN.Certificate.SharedKeys.v36637,
       maskMove792)]⟩,
     ⟨(blockIndex 61), (blockIndex 328), mark61, mark328, template183, [
       (EN.Certificate.SharedKeys.v36096, maskMove414), (EN.Certificate.SharedKeys.v36638,
       maskMove792)]⟩,
     ⟨(blockIndex 61), (blockIndex 329), mark61, mark329, template183, [
       (EN.Certificate.SharedKeys.v36098, maskMove414), (EN.Certificate.SharedKeys.v36640,
       maskMove792)]⟩,
     ⟨(blockIndex 61), (blockIndex 331), mark61, mark331, template183, [
       (EN.Certificate.SharedKeys.v36095, maskMove414), (EN.Certificate.SharedKeys.v36630,
       maskMove792)]⟩,
     ⟨(blockIndex 61), (blockIndex 332), mark61, mark332, template183, [
       (EN.Certificate.SharedKeys.v36100, maskMove414), (EN.Certificate.SharedKeys.v36645,
       maskMove792)]⟩,
     ⟨(blockIndex 61), (blockIndex 333), mark61, mark333, template183, [
       (EN.Certificate.SharedKeys.v36101, maskMove414), (EN.Certificate.SharedKeys.v36646,
       maskMove792)]⟩,
     ⟨(blockIndex 61), (blockIndex 335), mark61, mark335, template183, [
       (EN.Certificate.SharedKeys.v36099, maskMove414), (EN.Certificate.SharedKeys.v36641,
       maskMove792)]⟩,
     ⟨(blockIndex 61), (blockIndex 336), mark61, mark336, template183, [
       (EN.Certificate.SharedKeys.v36102, maskMove414), (EN.Certificate.SharedKeys.v36642,
       maskMove792)]⟩,
     ⟨(blockIndex 61), (blockIndex 337), mark61, mark337, template183, [
       (EN.Certificate.SharedKeys.v36103, maskMove414), (EN.Certificate.SharedKeys.v36644,
       maskMove792)]⟩,
     ⟨(blockIndex 62), (blockIndex 62), mark62, mark62, template166, [
       (EN.Certificate.SharedKeys.v19979, maskMove172), (EN.Certificate.SharedKeys.v23879,
       maskMove536)]⟩,
     ⟨(blockIndex 62), (blockIndex 63), mark62, mark63, template166, [
       (EN.Certificate.SharedKeys.v19981, maskMove172), (EN.Certificate.SharedKeys.v23881,
       maskMove536)]⟩,
     ⟨(blockIndex 62), (blockIndex 65), mark62, mark65, template166, [
       (EN.Certificate.SharedKeys.v19982, maskMove174), (EN.Certificate.SharedKeys.v23880,
       maskMove537)]⟩,
     ⟨(blockIndex 62), (blockIndex 66), mark62, mark66, template166, [
       (EN.Certificate.SharedKeys.v19983, maskMove172), (EN.Certificate.SharedKeys.v23882,
       maskMove536)]⟩,
     ⟨(blockIndex 62), (blockIndex 67), mark62, mark67, template166, [
       (EN.Certificate.SharedKeys.v19985, maskMove172), (EN.Certificate.SharedKeys.v23883,
       maskMove536)]⟩,
     ⟨(blockIndex 62), (blockIndex 69), mark62, mark69, template166, [
       (EN.Certificate.SharedKeys.v19984, maskMove174), (EN.Certificate.SharedKeys.v23884,
       maskMove537)]⟩,
     ⟨(blockIndex 62), (blockIndex 71), mark62, mark71, template167, [
       (EN.Certificate.SharedKeys.v20441, maskMove177), (EN.Certificate.SharedKeys.v23989,
       maskMove540)]⟩,
     ⟨(blockIndex 62), (blockIndex 72), mark62, mark72, template167, [
       (EN.Certificate.SharedKeys.v20443, maskMove177), (EN.Certificate.SharedKeys.v23991,
       maskMove540)]⟩,
     ⟨(blockIndex 62), (blockIndex 74), mark62, mark74, template167, [
       (EN.Certificate.SharedKeys.v20444, maskMove177), (EN.Certificate.SharedKeys.v23992,
       maskMove540)]⟩,
     ⟨(blockIndex 62), (blockIndex 75), mark62, mark75, template167, [
       (EN.Certificate.SharedKeys.v20446, maskMove177), (EN.Certificate.SharedKeys.v23994,
       maskMove540)]⟩,
     ⟨(blockIndex 62), (blockIndex 77), mark62, mark77, template167, [
       (EN.Certificate.SharedKeys.v20445, maskMove177), (EN.Certificate.SharedKeys.v23993,
       maskMove540)]⟩,
     ⟨(blockIndex 62), (blockIndex 78), mark62, mark78, template167, [
       (EN.Certificate.SharedKeys.v20447, maskMove177), (EN.Certificate.SharedKeys.v23995,
       maskMove540)]⟩,
     ⟨(blockIndex 62), (blockIndex 79), mark62, mark79, template168, [
       (EN.Certificate.SharedKeys.v20599, maskMove182), (EN.Certificate.SharedKeys.v24054,
       maskMove547)]⟩,
     ⟨(blockIndex 62), (blockIndex 80), mark62, mark80, template168, [
       (EN.Certificate.SharedKeys.v20608, maskMove182), (EN.Certificate.SharedKeys.v24061,
       maskMove547)]⟩,
     ⟨(blockIndex 62), (blockIndex 81), mark62, mark81, template168, [
       (EN.Certificate.SharedKeys.v20611, maskMove182), (EN.Certificate.SharedKeys.v24064,
       maskMove547)]⟩,
     ⟨(blockIndex 62), (blockIndex 83), mark62, mark83, template168, [
       (EN.Certificate.SharedKeys.v20609, maskMove182), (EN.Certificate.SharedKeys.v24062,
       maskMove547)]⟩] (by checked_rfl)

end Representatives2944

namespace Representatives2976


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 84), mark62, mark84, template168, [
      (EN.Certificate.SharedKeys.v20612, maskMove182), (EN.Certificate.SharedKeys.v24065,
      maskMove547)]⟩,
     ⟨(blockIndex 62), (blockIndex 85), mark62, mark85, template168, [
       (EN.Certificate.SharedKeys.v20614, maskMove182), (EN.Certificate.SharedKeys.v24067,
       maskMove547)]⟩,
     ⟨(blockIndex 62), (blockIndex 87), mark62, mark87, template168, [
       (EN.Certificate.SharedKeys.v20613, maskMove182), (EN.Certificate.SharedKeys.v24066,
       maskMove547)]⟩,
     ⟨(blockIndex 62), (blockIndex 88), mark62, mark88, template168, [
       (EN.Certificate.SharedKeys.v20615, maskMove182), (EN.Certificate.SharedKeys.v24068,
       maskMove547)]⟩,
     ⟨(blockIndex 62), (blockIndex 105), mark62, mark105, template169, [
       (EN.Certificate.SharedKeys.v25024, maskMove209), (EN.Certificate.SharedKeys.v29877,
       maskMove575)]⟩,
     ⟨(blockIndex 62), (blockIndex 106), mark62, mark106, template169, [
       (EN.Certificate.SharedKeys.v25025, maskMove209), (EN.Certificate.SharedKeys.v29878,
       maskMove576)]⟩,
     ⟨(blockIndex 62), (blockIndex 107), mark62, mark107, template169, [
       (EN.Certificate.SharedKeys.v25028, maskMove209), (EN.Certificate.SharedKeys.v29879,
       maskMove575)]⟩,
     ⟨(blockIndex 62), (blockIndex 108), mark62, mark108, template169, [
       (EN.Certificate.SharedKeys.v25026, maskMove209), (EN.Certificate.SharedKeys.v29868,
       maskMove575)]⟩,
     ⟨(blockIndex 62), (blockIndex 109), mark62, mark109, template169, [
       (EN.Certificate.SharedKeys.v25029, maskMove209), (EN.Certificate.SharedKeys.v29880,
       maskMove575)]⟩,
     ⟨(blockIndex 62), (blockIndex 110), mark62, mark110, template169, [
       (EN.Certificate.SharedKeys.v25030, maskMove209), (EN.Certificate.SharedKeys.v29881,
       maskMove575)]⟩,
     ⟨(blockIndex 62), (blockIndex 111), mark62, mark111, template169, [
       (EN.Certificate.SharedKeys.v25031, maskMove209), (EN.Certificate.SharedKeys.v29882,
       maskMove575)]⟩,
     ⟨(blockIndex 62), (blockIndex 112), mark62, mark112, template169, [
       (EN.Certificate.SharedKeys.v25033, maskMove209), (EN.Certificate.SharedKeys.v29884,
       maskMove575)]⟩,
     ⟨(blockIndex 62), (blockIndex 114), mark62, mark114, template170, [
       (EN.Certificate.SharedKeys.v25398, maskMove212), (EN.Certificate.SharedKeys.v30042,
       maskMove578)]⟩,
     ⟨(blockIndex 62), (blockIndex 115), mark62, mark115, template170, [
       (EN.Certificate.SharedKeys.v25399, maskMove212), (EN.Certificate.SharedKeys.v30043,
       maskMove578)]⟩,
     ⟨(blockIndex 62), (blockIndex 116), mark62, mark116, template170, [
       (EN.Certificate.SharedKeys.v25401, maskMove212), (EN.Certificate.SharedKeys.v30044,
       maskMove578)]⟩,
     ⟨(blockIndex 62), (blockIndex 117), mark62, mark117, template170, [
       (EN.Certificate.SharedKeys.v25402, maskMove212), (EN.Certificate.SharedKeys.v30045,
       maskMove578)]⟩,
     ⟨(blockIndex 62), (blockIndex 118), mark62, mark118, template170, [
       (EN.Certificate.SharedKeys.v25403, maskMove212), (EN.Certificate.SharedKeys.v30046,
       maskMove578)]⟩,
     ⟨(blockIndex 62), (blockIndex 119), mark62, mark119, template170, [
       (EN.Certificate.SharedKeys.v25405, maskMove212), (EN.Certificate.SharedKeys.v30047,
       maskMove578)]⟩,
     ⟨(blockIndex 62), (blockIndex 120), mark62, mark120, template170, [
       (EN.Certificate.SharedKeys.v25404, maskMove212), (EN.Certificate.SharedKeys.v30037,
       maskMove579)]⟩,
     ⟨(blockIndex 62), (blockIndex 121), mark62, mark121, template170, [
       (EN.Certificate.SharedKeys.v25407, maskMove212), (EN.Certificate.SharedKeys.v30049,
       maskMove578)]⟩,
     ⟨(blockIndex 62), (blockIndex 122), mark62, mark122, template171, [
       (EN.Certificate.SharedKeys.v25529, maskMove217), (EN.Certificate.SharedKeys.v30148,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 123), mark62, mark123, template171, [
       (EN.Certificate.SharedKeys.v25538, maskMove217), (EN.Certificate.SharedKeys.v30181,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 124), mark62, mark124, template171, [
       (EN.Certificate.SharedKeys.v25539, maskMove217), (EN.Certificate.SharedKeys.v30182,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 125), mark62, mark125, template171, [
       (EN.Certificate.SharedKeys.v25541, maskMove217), (EN.Certificate.SharedKeys.v30183,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 126), mark62, mark126, template171, [
       (EN.Certificate.SharedKeys.v25539, maskMove218), (EN.Certificate.SharedKeys.v30160,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 127), mark62, mark127, template171, [
       (EN.Certificate.SharedKeys.v25542, maskMove217), (EN.Certificate.SharedKeys.v30185,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 128), mark62, mark128, template171, [
       (EN.Certificate.SharedKeys.v25543, maskMove217), (EN.Certificate.SharedKeys.v30186,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 129), mark62, mark129, template171, [
       (EN.Certificate.SharedKeys.v25544, maskMove217), (EN.Certificate.SharedKeys.v30187,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 130), mark62, mark130, template171, [
       (EN.Certificate.SharedKeys.v25543, maskMove218), (EN.Certificate.SharedKeys.v30184,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 131), mark62, mark131, template171, [
       (EN.Certificate.SharedKeys.v25546, maskMove217), (EN.Certificate.SharedKeys.v30189,
       maskMove582)]⟩,
     ⟨(blockIndex 62), (blockIndex 132), mark62, mark132, template172, [
       (EN.Certificate.SharedKeys.v27869, maskMove247), (EN.Certificate.SharedKeys.v33585,
       maskMove613)]⟩,
     ⟨(blockIndex 62), (blockIndex 133), mark62, mark133, template172, [
       (EN.Certificate.SharedKeys.v27868, maskMove247), (EN.Certificate.SharedKeys.v33596,
       maskMove613)]⟩] (by checked_rfl)

end Representatives2976

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3008


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 134), mark62, mark134, template172, [
      (EN.Certificate.SharedKeys.v27870, maskMove247), (EN.Certificate.SharedKeys.v33598,
      maskMove613)]⟩,
     ⟨(blockIndex 62), (blockIndex 135), mark62, mark135, template172, [
       (EN.Certificate.SharedKeys.v27871, maskMove247), (EN.Certificate.SharedKeys.v33599,
       maskMove613)]⟩,
     ⟨(blockIndex 62), (blockIndex 136), mark62, mark136, template172, [
       (EN.Certificate.SharedKeys.v27873, maskMove247), (EN.Certificate.SharedKeys.v33600,
       maskMove613)]⟩,
     ⟨(blockIndex 62), (blockIndex 137), mark62, mark137, template172, [
       (EN.Certificate.SharedKeys.v27876, maskMove247), (EN.Certificate.SharedKeys.v33601,
       maskMove613)]⟩,
     ⟨(blockIndex 62), (blockIndex 138), mark62, mark138, template172, [
       (EN.Certificate.SharedKeys.v27877, maskMove247), (EN.Certificate.SharedKeys.v33602,
       maskMove613)]⟩,
     ⟨(blockIndex 62), (blockIndex 139), mark62, mark139, template172, [
       (EN.Certificate.SharedKeys.v27874, maskMove247), (EN.Certificate.SharedKeys.v33603,
       maskMove613)]⟩,
     ⟨(blockIndex 62), (blockIndex 140), mark62, mark140, template172, [
       (EN.Certificate.SharedKeys.v27878, maskMove247), (EN.Certificate.SharedKeys.v33605,
       maskMove613)]⟩,
     ⟨(blockIndex 62), (blockIndex 141), mark62, mark141, template173, [
       (EN.Certificate.SharedKeys.v28032, maskMove249), (EN.Certificate.SharedKeys.v33742,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 142), mark62, mark142, template173, [
       (EN.Certificate.SharedKeys.v28031, maskMove250), (EN.Certificate.SharedKeys.v33765,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 143), mark62, mark143, template173, [
       (EN.Certificate.SharedKeys.v28033, maskMove250), (EN.Certificate.SharedKeys.v33767,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 144), mark62, mark144, template173, [
       (EN.Certificate.SharedKeys.v28035, maskMove250), (EN.Certificate.SharedKeys.v33768,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 145), mark62, mark145, template173, [
       (EN.Certificate.SharedKeys.v28034, maskMove250), (EN.Certificate.SharedKeys.v33754,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 146), mark62, mark146, template173, [
       (EN.Certificate.SharedKeys.v28037, maskMove250), (EN.Certificate.SharedKeys.v33769,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 147), mark62, mark147, template173, [
       (EN.Certificate.SharedKeys.v28040, maskMove250), (EN.Certificate.SharedKeys.v33770,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 148), mark62, mark148, template173, [
       (EN.Certificate.SharedKeys.v28041, maskMove250), (EN.Certificate.SharedKeys.v33771,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 149), mark62, mark149, template173, [
       (EN.Certificate.SharedKeys.v28038, maskMove250), (EN.Certificate.SharedKeys.v33772,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 150), mark62, mark150, template173, [
       (EN.Certificate.SharedKeys.v28042, maskMove250), (EN.Certificate.SharedKeys.v33774,
       maskMove615)]⟩,
     ⟨(blockIndex 62), (blockIndex 151), mark62, mark151, template174, [
       (EN.Certificate.SharedKeys.v29270, maskMove255), (EN.Certificate.SharedKeys.v34105,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 152), mark62, mark152, template174, [
       (EN.Certificate.SharedKeys.v29281, maskMove255), (EN.Certificate.SharedKeys.v34117,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 153), mark62, mark153, template174, [
       (EN.Certificate.SharedKeys.v29282, maskMove255), (EN.Certificate.SharedKeys.v34119,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 154), mark62, mark154, template174, [
       (EN.Certificate.SharedKeys.v29284, maskMove255), (EN.Certificate.SharedKeys.v34120,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 155), mark62, mark155, template174, [
       (EN.Certificate.SharedKeys.v29285, maskMove255), (EN.Certificate.SharedKeys.v34122,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 156), mark62, mark156, template174, [
       (EN.Certificate.SharedKeys.v29287, maskMove255), (EN.Certificate.SharedKeys.v34123,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 157), mark62, mark157, template174, [
       (EN.Certificate.SharedKeys.v29288, maskMove255), (EN.Certificate.SharedKeys.v34124,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 158), mark62, mark158, template174, [
       (EN.Certificate.SharedKeys.v29286, maskMove255), (EN.Certificate.SharedKeys.v34121,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 159), mark62, mark159, template174, [
       (EN.Certificate.SharedKeys.v29289, maskMove255), (EN.Certificate.SharedKeys.v34125,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 160), mark62, mark160, template174, [
       (EN.Certificate.SharedKeys.v29291, maskMove255), (EN.Certificate.SharedKeys.v34127,
       maskMove622)]⟩,
     ⟨(blockIndex 62), (blockIndex 161), mark62, mark161, template175, [
       (EN.Certificate.SharedKeys.v29570, maskMove258), (EN.Certificate.SharedKeys.v34288,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 162), mark62, mark162, template175, [
       (EN.Certificate.SharedKeys.v29582, maskMove258), (EN.Certificate.SharedKeys.v34313,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 163), mark62, mark163, template175, [
       (EN.Certificate.SharedKeys.v29584, maskMove258), (EN.Certificate.SharedKeys.v34315,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 164), mark62, mark164, template175, [
       (EN.Certificate.SharedKeys.v29586, maskMove258), (EN.Certificate.SharedKeys.v34316,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 165), mark62, mark165, template175, [
       (EN.Certificate.SharedKeys.v29583, maskMove258), (EN.Certificate.SharedKeys.v34301,
       maskMove625)]⟩] (by checked_rfl)

end Representatives3008

namespace Representatives3040


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 166), mark62, mark166, template175, [
      (EN.Certificate.SharedKeys.v29587, maskMove258), (EN.Certificate.SharedKeys.v34318,
      maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 167), mark62, mark167, template175, [
       (EN.Certificate.SharedKeys.v29589, maskMove258), (EN.Certificate.SharedKeys.v34319,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 168), mark62, mark168, template175, [
       (EN.Certificate.SharedKeys.v29590, maskMove258), (EN.Certificate.SharedKeys.v34320,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 169), mark62, mark169, template175, [
       (EN.Certificate.SharedKeys.v29588, maskMove258), (EN.Certificate.SharedKeys.v34317,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 170), mark62, mark170, template175, [
       (EN.Certificate.SharedKeys.v29591, maskMove258), (EN.Certificate.SharedKeys.v34321,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 171), mark62, mark171, template175, [
       (EN.Certificate.SharedKeys.v29593, maskMove258), (EN.Certificate.SharedKeys.v34323,
       maskMove625)]⟩,
     ⟨(blockIndex 62), (blockIndex 255), mark62, mark255, template176, [
       (EN.Certificate.SharedKeys.v35004, maskMove350), (EN.Certificate.SharedKeys.v36167,
       maskMove710)]⟩,
     ⟨(blockIndex 62), (blockIndex 256), mark62, mark256, template176, [
       (EN.Certificate.SharedKeys.v35011, maskMove350), (EN.Certificate.SharedKeys.v36182,
       maskMove710)]⟩,
     ⟨(blockIndex 62), (blockIndex 257), mark62, mark257, template176, [
       (EN.Certificate.SharedKeys.v35013, maskMove350), (EN.Certificate.SharedKeys.v36183,
       maskMove710)]⟩,
     ⟨(blockIndex 62), (blockIndex 259), mark62, mark259, template176, [
       (EN.Certificate.SharedKeys.v35014, maskMove350), (EN.Certificate.SharedKeys.v36184,
       maskMove710)]⟩,
     ⟨(blockIndex 62), (blockIndex 260), mark62, mark260, template176, [
       (EN.Certificate.SharedKeys.v35015, maskMove350), (EN.Certificate.SharedKeys.v36185,
       maskMove710)]⟩,
     ⟨(blockIndex 62), (blockIndex 262), mark62, mark262, template176, [
       (EN.Certificate.SharedKeys.v35016, maskMove350), (EN.Certificate.SharedKeys.v36187,
       maskMove710)]⟩,
     ⟨(blockIndex 62), (blockIndex 264), mark62, mark264, template177, [
       (EN.Certificate.SharedKeys.v35089, maskMove353), (EN.Certificate.SharedKeys.v36219,
       maskMove714)]⟩,
     ⟨(blockIndex 62), (blockIndex 265), mark62, mark265, template177, [
       (EN.Certificate.SharedKeys.v35104, maskMove353), (EN.Certificate.SharedKeys.v36226,
       maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 266), mark62, mark266, template177, [
       (EN.Certificate.SharedKeys.v35106, maskMove353), (EN.Certificate.SharedKeys.v36228,
       maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 268), mark62, mark268, template177, [
       (EN.Certificate.SharedKeys.v35097, maskMove353), (EN.Certificate.SharedKeys.v36218,
       maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 269), mark62, mark269, template177, [
       (EN.Certificate.SharedKeys.v35107, maskMove353), (EN.Certificate.SharedKeys.v36231,
       maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 270), mark62, mark270, template177, [
       (EN.Certificate.SharedKeys.v35108, maskMove353), (EN.Certificate.SharedKeys.v36232,
       maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 272), mark62, mark272, template177, [
       (EN.Certificate.SharedKeys.v35109, maskMove353), (EN.Certificate.SharedKeys.v36230,
       maskMove716)]⟩,
     ⟨(blockIndex 62), (blockIndex 274), mark62, mark274, template178, [
       (EN.Certificate.SharedKeys.v35293, maskMove362), (EN.Certificate.SharedKeys.v36284,
       maskMove722)]⟩,
     ⟨(blockIndex 62), (blockIndex 275), mark62, mark275, template178, [
       (EN.Certificate.SharedKeys.v35301, maskMove362), (EN.Certificate.SharedKeys.v36301,
       maskMove722)]⟩,
     ⟨(blockIndex 62), (blockIndex 276), mark62, mark276, template178, [
       (EN.Certificate.SharedKeys.v35303, maskMove362), (EN.Certificate.SharedKeys.v36302,
       maskMove722)]⟩,
     ⟨(blockIndex 62), (blockIndex 278), mark62, mark278, template178, [
       (EN.Certificate.SharedKeys.v35305, maskMove362), (EN.Certificate.SharedKeys.v36304,
       maskMove722)]⟩,
     ⟨(blockIndex 62), (blockIndex 279), mark62, mark279, template178, [
       (EN.Certificate.SharedKeys.v35306, maskMove362), (EN.Certificate.SharedKeys.v36305,
       maskMove722)]⟩,
     ⟨(blockIndex 62), (blockIndex 281), mark62, mark281, template178, [
       (EN.Certificate.SharedKeys.v35304, maskMove362), (EN.Certificate.SharedKeys.v36303,
       maskMove722)]⟩,
     ⟨(blockIndex 62), (blockIndex 282), mark62, mark282, template178, [
       (EN.Certificate.SharedKeys.v35307, maskMove362), (EN.Certificate.SharedKeys.v36307,
       maskMove722)]⟩,
     ⟨(blockIndex 62), (blockIndex 284), mark62, mark284, template179, [
       (EN.Certificate.SharedKeys.v35396, maskMove366), (EN.Certificate.SharedKeys.v36346,
       maskMove727)]⟩,
     ⟨(blockIndex 62), (blockIndex 285), mark62, mark285, template179, [
       (EN.Certificate.SharedKeys.v35413, maskMove366), (EN.Certificate.SharedKeys.v36354,
       maskMove729)]⟩,
     ⟨(blockIndex 62), (blockIndex 286), mark62, mark286, template179, [
       (EN.Certificate.SharedKeys.v35415, maskMove366), (EN.Certificate.SharedKeys.v36356,
       maskMove729)]⟩,
     ⟨(blockIndex 62), (blockIndex 288), mark62, mark288, template179, [
       (EN.Certificate.SharedKeys.v35405, maskMove366), (EN.Certificate.SharedKeys.v36345,
       maskMove729)]⟩,
     ⟨(blockIndex 62), (blockIndex 289), mark62, mark289, template179, [
       (EN.Certificate.SharedKeys.v35417, maskMove366), (EN.Certificate.SharedKeys.v36360,
       maskMove729)]⟩,
     ⟨(blockIndex 62), (blockIndex 290), mark62, mark290, template179, [
       (EN.Certificate.SharedKeys.v35418, maskMove366), (EN.Certificate.SharedKeys.v36361,
       maskMove729)]⟩] (by checked_rfl)

end Representatives3040

end EN.Certificate.ReplayFlagActions.Block334
end
end
end
end
