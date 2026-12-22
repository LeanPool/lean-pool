/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block325.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part001
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part006
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock325FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock325MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock325TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock325MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042234
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock325.B0018 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6144


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 62), mark59, mark62, template286, [
      (EN.Certificate.SharedKeys.v04960, maskMove19)]⟩,
     ⟨(blockIndex 59), (blockIndex 63), mark59, mark63, template285, [
       (EN.Certificate.SharedKeys.v16247, maskMove202), (EN.Certificate.SharedKeys.v22035,
       maskMove769)]⟩,
     ⟨(blockIndex 59), (blockIndex 64), mark59, mark64, template285, [
       (EN.Certificate.SharedKeys.v16252, maskMove203), (EN.Certificate.SharedKeys.v22037,
       maskMove770)]⟩,
     ⟨(blockIndex 59), (blockIndex 65), mark59, mark65, template287, [
       (EN.Certificate.SharedKeys.v16898, maskMove204), (EN.Certificate.SharedKeys.v22154,
       maskMove771)]⟩,
     ⟨(blockIndex 59), (blockIndex 66), mark59, mark66, template287, [
       (EN.Certificate.SharedKeys.v16908, maskMove204), (EN.Certificate.SharedKeys.v22160,
       maskMove771)]⟩,
     ⟨(blockIndex 59), (blockIndex 67), mark59, mark67, template287, [
       (EN.Certificate.SharedKeys.v16904, maskMove204), (EN.Certificate.SharedKeys.v22147,
       maskMove771)]⟩,
     ⟨(blockIndex 59), (blockIndex 68), mark59, mark68, template287, [
       (EN.Certificate.SharedKeys.v16910, maskMove204), (EN.Certificate.SharedKeys.v22162,
       maskMove771)]⟩,
     ⟨(blockIndex 59), (blockIndex 69), mark59, mark69, template287, [
       (EN.Certificate.SharedKeys.v16901, maskMove205), (EN.Certificate.SharedKeys.v22161,
       maskMove771)]⟩,
     ⟨(blockIndex 59), (blockIndex 70), mark59, mark70, template287, [
       (EN.Certificate.SharedKeys.v16906, maskMove205), (EN.Certificate.SharedKeys.v22163,
       maskMove771)]⟩,
     ⟨(blockIndex 59), (blockIndex 71), mark59, mark71, template288, [
       (EN.Certificate.SharedKeys.v18010, maskMove208), (EN.Certificate.SharedKeys.v22655,
       maskMove774)]⟩,
     ⟨(blockIndex 59), (blockIndex 72), mark59, mark72, template288, [
       (EN.Certificate.SharedKeys.v18013, maskMove208), (EN.Certificate.SharedKeys.v22660,
       maskMove774)]⟩,
     ⟨(blockIndex 59), (blockIndex 73), mark59, mark73, template288, [
       (EN.Certificate.SharedKeys.v18014, maskMove208), (EN.Certificate.SharedKeys.v22662,
       maskMove774)]⟩,
     ⟨(blockIndex 59), (blockIndex 74), mark59, mark74, template288, [
       (EN.Certificate.SharedKeys.v17995, maskMove208), (EN.Certificate.SharedKeys.v22661,
       maskMove774)]⟩,
     ⟨(blockIndex 59), (blockIndex 75), mark59, mark75, template288, [
       (EN.Certificate.SharedKeys.v18015, maskMove208), (EN.Certificate.SharedKeys.v22661,
       maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 76), mark59, mark76, template288, [
       (EN.Certificate.SharedKeys.v18001, maskMove208), (EN.Certificate.SharedKeys.v22663,
       maskMove774)]⟩,
     ⟨(blockIndex 59), (blockIndex 77), mark59, mark77, template289, [
       (EN.Certificate.SharedKeys.v18440, maskMove211), (EN.Certificate.SharedKeys.v22719,
       maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 78), mark59, mark78, template289, [
       (EN.Certificate.SharedKeys.v18446, maskMove211), (EN.Certificate.SharedKeys.v22726,
       maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 79), mark59, mark79, template289, [
       (EN.Certificate.SharedKeys.v18433, maskMove211), (EN.Certificate.SharedKeys.v22711,
       maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 80), mark59, mark80, template289, [
       (EN.Certificate.SharedKeys.v18451, maskMove211), (EN.Certificate.SharedKeys.v22729,
       maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 81), mark59, mark81, template289, [
       (EN.Certificate.SharedKeys.v18447, maskMove211), (EN.Certificate.SharedKeys.v22728,
       maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 82), mark59, mark82, template289, [
       (EN.Certificate.SharedKeys.v18450, maskMove211), (EN.Certificate.SharedKeys.v22727,
       maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 83), mark59, mark83, template289, [
       (EN.Certificate.SharedKeys.v18448, maskMove211), (EN.Certificate.SharedKeys.v22730,
       maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 84), mark59, mark84, template290, [
       (EN.Certificate.SharedKeys.v17027, maskMove219), (EN.Certificate.SharedKeys.v24699,
       maskMove789)]⟩,
     ⟨(blockIndex 59), (blockIndex 85), mark59, mark85, template290, [
       (EN.Certificate.SharedKeys.v17031, maskMove219), (EN.Certificate.SharedKeys.v24708,
       maskMove789)]⟩,
     ⟨(blockIndex 59), (blockIndex 86), mark59, mark86, template290, [
       (EN.Certificate.SharedKeys.v17030, maskMove219), (EN.Certificate.SharedKeys.v24706,
       maskMove789)]⟩,
     ⟨(blockIndex 59), (blockIndex 87), mark59, mark87, template290, [
       (EN.Certificate.SharedKeys.v17020, maskMove219), (EN.Certificate.SharedKeys.v24694,
       maskMove789)]⟩,
     ⟨(blockIndex 59), (blockIndex 88), mark59, mark88, template290, [
       (EN.Certificate.SharedKeys.v17030, maskMove220), (EN.Certificate.SharedKeys.v24703,
       maskMove789)]⟩,
     ⟨(blockIndex 59), (blockIndex 89), mark59, mark89, template290, [
       (EN.Certificate.SharedKeys.v17020, maskMove220), (EN.Certificate.SharedKeys.v24681,
       maskMove789)]⟩,
     ⟨(blockIndex 59), (blockIndex 90), mark59, mark90, template291, [
       (EN.Certificate.SharedKeys.v18454, maskMove223), (EN.Certificate.SharedKeys.v25748,
       maskMove791)]⟩,
     ⟨(blockIndex 59), (blockIndex 91), mark59, mark91, template291, [
       (EN.Certificate.SharedKeys.v18461, maskMove223), (EN.Certificate.SharedKeys.v25755,
       maskMove791)]⟩,
     ⟨(blockIndex 59), (blockIndex 92), mark59, mark92, template291, [
       (EN.Certificate.SharedKeys.v18458, maskMove223), (EN.Certificate.SharedKeys.v25740,
       maskMove791)]⟩,
     ⟨(blockIndex 59), (blockIndex 93), mark59, mark93, template291, [
       (EN.Certificate.SharedKeys.v18463, maskMove223), (EN.Certificate.SharedKeys.v25761,
       maskMove791)]⟩] (by checked_rfl)

end Representatives6144

namespace Representatives6176


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 94), mark59, mark94, template291, [
      (EN.Certificate.SharedKeys.v18443, maskMove223), (EN.Certificate.SharedKeys.v25757,
      maskMove791)]⟩,
     ⟨(blockIndex 59), (blockIndex 95), mark59, mark95, template291, [
       (EN.Certificate.SharedKeys.v18462, maskMove223), (EN.Certificate.SharedKeys.v25759,
       maskMove791)]⟩,
     ⟨(blockIndex 59), (blockIndex 96), mark59, mark96, template291, [
       (EN.Certificate.SharedKeys.v18436, maskMove223), (EN.Certificate.SharedKeys.v25756,
       maskMove791)]⟩,
     ⟨(blockIndex 59), (blockIndex 97), mark59, mark97, template292, [
       (EN.Certificate.SharedKeys.v21917, maskMove231), (EN.Certificate.SharedKeys.v26498,
       maskMove801)]⟩,
     ⟨(blockIndex 59), (blockIndex 98), mark59, mark98, template292, [
       (EN.Certificate.SharedKeys.v21920, maskMove231), (EN.Certificate.SharedKeys.v26506,
       maskMove801)]⟩,
     ⟨(blockIndex 59), (blockIndex 99), mark59, mark99, template292, [
       (EN.Certificate.SharedKeys.v21921, maskMove231), (EN.Certificate.SharedKeys.v26513,
       maskMove801)]⟩,
     ⟨(blockIndex 59), (blockIndex 100), mark59, mark100, template292, [
       (EN.Certificate.SharedKeys.v21907, maskMove231), (EN.Certificate.SharedKeys.v26511,
       maskMove801)]⟩,
     ⟨(blockIndex 59), (blockIndex 101), mark59, mark101, template292, [
       (EN.Certificate.SharedKeys.v21922, maskMove231), (EN.Certificate.SharedKeys.v26508,
       maskMove801)]⟩,
     ⟨(blockIndex 59), (blockIndex 102), mark59, mark102, template292, [
       (EN.Certificate.SharedKeys.v21921, maskMove232), (EN.Certificate.SharedKeys.v26509,
       maskMove801)]⟩,
     ⟨(blockIndex 59), (blockIndex 103), mark59, mark103, template292, [
       (EN.Certificate.SharedKeys.v21907, maskMove232), (EN.Certificate.SharedKeys.v26507,
       maskMove801)]⟩,
     ⟨(blockIndex 59), (blockIndex 104), mark59, mark104, template293, [
       (EN.Certificate.SharedKeys.v22532, maskMove235), (EN.Certificate.SharedKeys.v26553,
       maskMove804)]⟩,
     ⟨(blockIndex 59), (blockIndex 105), mark59, mark105, template293, [
       (EN.Certificate.SharedKeys.v22538, maskMove235), (EN.Certificate.SharedKeys.v26561,
       maskMove804)]⟩,
     ⟨(blockIndex 59), (blockIndex 106), mark59, mark106, template293, [
       (EN.Certificate.SharedKeys.v22524, maskMove235), (EN.Certificate.SharedKeys.v26544,
       maskMove804)]⟩,
     ⟨(blockIndex 59), (blockIndex 107), mark59, mark107, template293, [
       (EN.Certificate.SharedKeys.v22542, maskMove235), (EN.Certificate.SharedKeys.v26568,
       maskMove804)]⟩,
     ⟨(blockIndex 59), (blockIndex 108), mark59, mark108, template293, [
       (EN.Certificate.SharedKeys.v22534, maskMove236), (EN.Certificate.SharedKeys.v26566,
       maskMove804)]⟩,
     ⟨(blockIndex 59), (blockIndex 109), mark59, mark109, template293, [
       (EN.Certificate.SharedKeys.v22540, maskMove235), (EN.Certificate.SharedKeys.v26563,
       maskMove804)]⟩,
     ⟨(blockIndex 59), (blockIndex 110), mark59, mark110, template293, [
       (EN.Certificate.SharedKeys.v22541, maskMove235), (EN.Certificate.SharedKeys.v26564,
       maskMove804)]⟩,
     ⟨(blockIndex 59), (blockIndex 111), mark59, mark111, template293, [
       (EN.Certificate.SharedKeys.v22527, maskMove236), (EN.Certificate.SharedKeys.v26562,
       maskMove804)]⟩,
     ⟨(blockIndex 59), (blockIndex 112), mark59, mark112, template294, [
       (EN.Certificate.SharedKeys.v04944, maskMove18)]⟩,
     ⟨(blockIndex 59), (blockIndex 113), mark59, mark113, template295, [
       (EN.Certificate.SharedKeys.v17968, maskMove328), (EN.Certificate.SharedKeys.v27395,
       maskMove907)]⟩,
     ⟨(blockIndex 59), (blockIndex 114), mark59, mark114, template294, [
       (EN.Certificate.SharedKeys.v04969, maskMove18)]⟩,
     ⟨(blockIndex 59), (blockIndex 115), mark59, mark115, template295, [
       (EN.Certificate.SharedKeys.v17963, maskMove328), (EN.Certificate.SharedKeys.v27394,
       maskMove911)]⟩,
     ⟨(blockIndex 59), (blockIndex 119), mark59, mark119, template295, [
       (EN.Certificate.SharedKeys.v17965, maskMove327), (EN.Certificate.SharedKeys.v27396,
       maskMove908)]⟩,
     ⟨(blockIndex 59), (blockIndex 120), mark59, mark120, template295, [
       (EN.Certificate.SharedKeys.v17964, maskMove328), (EN.Certificate.SharedKeys.v27395,
       maskMove911)]⟩,
     ⟨(blockIndex 59), (blockIndex 121), mark59, mark121, template296, [
       (EN.Certificate.SharedKeys.v22041, maskMove329), (EN.Certificate.SharedKeys.v27404,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 122), mark59, mark122, template296, [
       (EN.Certificate.SharedKeys.v22046, maskMove329), (EN.Certificate.SharedKeys.v27410,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 123), mark59, mark123, template296, [
       (EN.Certificate.SharedKeys.v22047, maskMove329), (EN.Certificate.SharedKeys.v27400,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 124), mark59, mark124, template296, [
       (EN.Certificate.SharedKeys.v22044, maskMove329), (EN.Certificate.SharedKeys.v27413,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 125), mark59, mark125, template296, [
       (EN.Certificate.SharedKeys.v22032, maskMove329), (EN.Certificate.SharedKeys.v27412,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 126), mark59, mark126, template296, [
       (EN.Certificate.SharedKeys.v22048, maskMove329), (EN.Certificate.SharedKeys.v27411,
       maskMove915)]⟩,
     ⟨(blockIndex 59), (blockIndex 127), mark59, mark127, template297, [
       (EN.Certificate.SharedKeys.v24474, maskMove340), (EN.Certificate.SharedKeys.v27462,
       maskMove921)]⟩,
     ⟨(blockIndex 59), (blockIndex 128), mark59, mark128, template297, [
       (EN.Certificate.SharedKeys.v24473, maskMove340), (EN.Certificate.SharedKeys.v27461,
       maskMove920)]⟩] (by checked_rfl)

end Representatives6176

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6208


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 129), mark59, mark129, template297, [
      (EN.Certificate.SharedKeys.v24469, maskMove341), (EN.Certificate.SharedKeys.v27457,
      maskMove920)]⟩,
     ⟨(blockIndex 59), (blockIndex 130), mark59, mark130, template297, [
       (EN.Certificate.SharedKeys.v24464, maskMove340), (EN.Certificate.SharedKeys.v27451,
       maskMove920)]⟩,
     ⟨(blockIndex 59), (blockIndex 131), mark59, mark131, template297, [
       (EN.Certificate.SharedKeys.v24469, maskMove340), (EN.Certificate.SharedKeys.v27447,
       maskMove920)]⟩,
     ⟨(blockIndex 59), (blockIndex 132), mark59, mark132, template297, [
       (EN.Certificate.SharedKeys.v24474, maskMove341), (EN.Certificate.SharedKeys.v27458,
       maskMove921)]⟩,
     ⟨(blockIndex 59), (blockIndex 133), mark59, mark133, template298, [
       (EN.Certificate.SharedKeys.v24684, maskMove346), (EN.Certificate.SharedKeys.v27496,
       maskMove924)]⟩,
     ⟨(blockIndex 59), (blockIndex 134), mark59, mark134, template298, [
       (EN.Certificate.SharedKeys.v24683, maskMove346), (EN.Certificate.SharedKeys.v27500,
       maskMove924)]⟩,
     ⟨(blockIndex 59), (blockIndex 135), mark59, mark135, template298, [
       (EN.Certificate.SharedKeys.v24676, maskMove346), (EN.Certificate.SharedKeys.v27470,
       maskMove924)]⟩,
     ⟨(blockIndex 59), (blockIndex 136), mark59, mark136, template298, [
       (EN.Certificate.SharedKeys.v24687, maskMove346), (EN.Certificate.SharedKeys.v27503,
       maskMove924)]⟩,
     ⟨(blockIndex 59), (blockIndex 137), mark59, mark137, template298, [
       (EN.Certificate.SharedKeys.v24685, maskMove346), (EN.Certificate.SharedKeys.v27501,
       maskMove924)]⟩,
     ⟨(blockIndex 59), (blockIndex 138), mark59, mark138, template298, [
       (EN.Certificate.SharedKeys.v24686, maskMove346), (EN.Certificate.SharedKeys.v27478,
       maskMove924)]⟩,
     ⟨(blockIndex 59), (blockIndex 139), mark59, mark139, template298, [
       (EN.Certificate.SharedKeys.v24689, maskMove346), (EN.Certificate.SharedKeys.v27491,
       maskMove924)]⟩,
     ⟨(blockIndex 59), (blockIndex 140), mark59, mark140, template299, [
       (EN.Certificate.SharedKeys.v18932, maskMove352), (EN.Certificate.SharedKeys.v27454,
       maskMove930)]⟩,
     ⟨(blockIndex 59), (blockIndex 141), mark59, mark141, template299, [
       (EN.Certificate.SharedKeys.v18936, maskMove352), (EN.Certificate.SharedKeys.v27464,
       maskMove929)]⟩,
     ⟨(blockIndex 59), (blockIndex 142), mark59, mark142, template299, [
       (EN.Certificate.SharedKeys.v18935, maskMove352), (EN.Certificate.SharedKeys.v27459,
       maskMove930)]⟩,
     ⟨(blockIndex 59), (blockIndex 143), mark59, mark143, template299, [
       (EN.Certificate.SharedKeys.v18924, maskMove352), (EN.Certificate.SharedKeys.v27463,
       maskMove929)]⟩,
     ⟨(blockIndex 59), (blockIndex 144), mark59, mark144, template299, [
       (EN.Certificate.SharedKeys.v18933, maskMove353), (EN.Certificate.SharedKeys.v27448,
       maskMove929)]⟩,
     ⟨(blockIndex 59), (blockIndex 145), mark59, mark145, template299, [
       (EN.Certificate.SharedKeys.v18937, maskMove352), (EN.Certificate.SharedKeys.v27454,
       maskMove929)]⟩,
     ⟨(blockIndex 59), (blockIndex 146), mark59, mark146, template300, [
       (EN.Certificate.SharedKeys.v22669, maskMove356), (EN.Certificate.SharedKeys.v27550,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 147), mark59, mark147, template300, [
       (EN.Certificate.SharedKeys.v22676, maskMove356), (EN.Certificate.SharedKeys.v27552,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 148), mark59, mark148, template300, [
       (EN.Certificate.SharedKeys.v22675, maskMove356), (EN.Certificate.SharedKeys.v27517,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 149), mark59, mark149, template300, [
       (EN.Certificate.SharedKeys.v22673, maskMove356), (EN.Certificate.SharedKeys.v27553,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 150), mark59, mark150, template300, [
       (EN.Certificate.SharedKeys.v22659, maskMove356), (EN.Certificate.SharedKeys.v27543,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 151), mark59, mark151, template300, [
       (EN.Certificate.SharedKeys.v22670, maskMove357), (EN.Certificate.SharedKeys.v27525,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 152), mark59, mark152, template300, [
       (EN.Certificate.SharedKeys.v22677, maskMove356), (EN.Certificate.SharedKeys.v27532,
       maskMove935)]⟩,
     ⟨(blockIndex 59), (blockIndex 153), mark59, mark153, template301, [
       (EN.Certificate.SharedKeys.v25977, maskMove371), (EN.Certificate.SharedKeys.v27627,
       maskMove947)]⟩,
     ⟨(blockIndex 59), (blockIndex 154), mark59, mark154, template301, [
       (EN.Certificate.SharedKeys.v25981, maskMove371), (EN.Certificate.SharedKeys.v27631,
       maskMove947)]⟩,
     ⟨(blockIndex 59), (blockIndex 155), mark59, mark155, template301, [
       (EN.Certificate.SharedKeys.v25980, maskMove371), (EN.Certificate.SharedKeys.v27633,
       maskMove947)]⟩,
     ⟨(blockIndex 59), (blockIndex 156), mark59, mark156, template301, [
       (EN.Certificate.SharedKeys.v25963, maskMove371), (EN.Certificate.SharedKeys.v27629,
       maskMove948)]⟩,
     ⟨(blockIndex 59), (blockIndex 157), mark59, mark157, template301, [
       (EN.Certificate.SharedKeys.v25980, maskMove370), (EN.Certificate.SharedKeys.v27615,
       maskMove947)]⟩,
     ⟨(blockIndex 59), (blockIndex 158), mark59, mark158, template301, [
       (EN.Certificate.SharedKeys.v25972, maskMove371), (EN.Certificate.SharedKeys.v27617,
       maskMove948)]⟩,
     ⟨(blockIndex 59), (blockIndex 159), mark59, mark159, template301, [
       (EN.Certificate.SharedKeys.v25977, maskMove370), (EN.Certificate.SharedKeys.v27624,
       maskMove948)]⟩,
     ⟨(blockIndex 59), (blockIndex 160), mark59, mark160, template302, [
       (EN.Certificate.SharedKeys.v26537, maskMove373), (EN.Certificate.SharedKeys.v27676,
       maskMove950)]⟩] (by checked_rfl)

end Representatives6208

namespace Representatives6240


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 161), mark59, mark161, template302, [
      (EN.Certificate.SharedKeys.v26539, maskMove373), (EN.Certificate.SharedKeys.v27680,
      maskMove950)]⟩,
     ⟨(blockIndex 59), (blockIndex 162), mark59, mark162, template302, [
       (EN.Certificate.SharedKeys.v26519, maskMove373), (EN.Certificate.SharedKeys.v27641,
       maskMove950)]⟩,
     ⟨(blockIndex 59), (blockIndex 163), mark59, mark163, template302, [
       (EN.Certificate.SharedKeys.v26540, maskMove373), (EN.Certificate.SharedKeys.v27683,
       maskMove950)]⟩,
     ⟨(blockIndex 59), (blockIndex 164), mark59, mark164, template302, [
       (EN.Certificate.SharedKeys.v26504, maskMove373), (EN.Certificate.SharedKeys.v27681,
       maskMove950)]⟩,
     ⟨(blockIndex 59), (blockIndex 165), mark59, mark165, template302, [
       (EN.Certificate.SharedKeys.v26530, maskMove373), (EN.Certificate.SharedKeys.v27650,
       maskMove950)]⟩,
     ⟨(blockIndex 59), (blockIndex 166), mark59, mark166, template302, [
       (EN.Certificate.SharedKeys.v26525, maskMove373), (EN.Certificate.SharedKeys.v27658,
       maskMove950)]⟩,
     ⟨(blockIndex 59), (blockIndex 167), mark59, mark167, template302, [
       (EN.Certificate.SharedKeys.v26534, maskMove373), (EN.Certificate.SharedKeys.v27671,
       maskMove950)]⟩,
     ⟨(blockIndex 59), (blockIndex 168), mark59, mark168, template303, [
       (EN.Certificate.SharedKeys.v18212, maskMove490), (EN.Certificate.SharedKeys.v27416,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 169), mark59, mark169, template303, [
       (EN.Certificate.SharedKeys.v18210, maskMove489), (EN.Certificate.SharedKeys.v27417,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 170), mark59, mark170, template303, [
       (EN.Certificate.SharedKeys.v18213, maskMove489), (EN.Certificate.SharedKeys.v27418,
       maskMove1063)]⟩,
     ⟨(blockIndex 59), (blockIndex 171), mark59, mark171, template303, [
       (EN.Certificate.SharedKeys.v18203, maskMove489), (EN.Certificate.SharedKeys.v27409,
       maskMove1063)]⟩,
     ⟨(blockIndex 59), (blockIndex 172), mark59, mark172, template303, [
       (EN.Certificate.SharedKeys.v18205, maskMove490), (EN.Certificate.SharedKeys.v27402,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 173), mark59, mark173, template303, [
       (EN.Certificate.SharedKeys.v18211, maskMove489), (EN.Certificate.SharedKeys.v27408,
       maskMove1062)]⟩,
     ⟨(blockIndex 59), (blockIndex 174), mark59, mark174, template304, [
       (EN.Certificate.SharedKeys.v22169, maskMove495), (EN.Certificate.SharedKeys.v27436,
       maskMove1065)]⟩,
     ⟨(blockIndex 59), (blockIndex 175), mark59, mark175, template304, [
       (EN.Certificate.SharedKeys.v22178, maskMove495), (EN.Certificate.SharedKeys.v27440,
       maskMove1065)]⟩,
     ⟨(blockIndex 59), (blockIndex 176), mark59, mark176, template304, [
       (EN.Certificate.SharedKeys.v22176, maskMove495), (EN.Certificate.SharedKeys.v27424,
       maskMove1065)]⟩,
     ⟨(blockIndex 59), (blockIndex 177), mark59, mark177, template304, [
       (EN.Certificate.SharedKeys.v22173, maskMove495), (EN.Certificate.SharedKeys.v27442,
       maskMove1065)]⟩,
     ⟨(blockIndex 59), (blockIndex 178), mark59, mark178, template304, [
       (EN.Certificate.SharedKeys.v22158, maskMove495), (EN.Certificate.SharedKeys.v27438,
       maskMove1066)]⟩,
     ⟨(blockIndex 59), (blockIndex 179), mark59, mark179, template304, [
       (EN.Certificate.SharedKeys.v22151, maskMove495), (EN.Certificate.SharedKeys.v27426,
       maskMove1066)]⟩,
     ⟨(blockIndex 59), (blockIndex 180), mark59, mark180, template304, [
       (EN.Certificate.SharedKeys.v22179, maskMove495), (EN.Certificate.SharedKeys.v27433,
       maskMove1066)]⟩,
     ⟨(blockIndex 59), (blockIndex 181), mark59, mark181, template305, [
       (EN.Certificate.SharedKeys.v25633, maskMove503), (EN.Certificate.SharedKeys.v27541,
       maskMove1077)]⟩,
     ⟨(blockIndex 59), (blockIndex 182), mark59, mark182, template305, [
       (EN.Certificate.SharedKeys.v25632, maskMove503), (EN.Certificate.SharedKeys.v27545,
       maskMove1077)]⟩,
     ⟨(blockIndex 59), (blockIndex 183), mark59, mark183, template305, [
       (EN.Certificate.SharedKeys.v25635, maskMove503), (EN.Certificate.SharedKeys.v27548,
       maskMove1077)]⟩,
     ⟨(blockIndex 59), (blockIndex 184), mark59, mark184, template305, [
       (EN.Certificate.SharedKeys.v25623, maskMove503), (EN.Certificate.SharedKeys.v27546,
       maskMove1077)]⟩,
     ⟨(blockIndex 59), (blockIndex 185), mark59, mark185, template305, [
       (EN.Certificate.SharedKeys.v25634, maskMove503), (EN.Certificate.SharedKeys.v27523,
       maskMove1077)]⟩,
     ⟨(blockIndex 59), (blockIndex 186), mark59, mark186, template305, [
       (EN.Certificate.SharedKeys.v25624, maskMove504), (EN.Certificate.SharedKeys.v27515,
       maskMove1077)]⟩,
     ⟨(blockIndex 59), (blockIndex 187), mark59, mark187, template305, [
       (EN.Certificate.SharedKeys.v25636, maskMove503), (EN.Certificate.SharedKeys.v27536,
       maskMove1077)]⟩,
     ⟨(blockIndex 59), (blockIndex 188), mark59, mark188, template306, [
       (EN.Certificate.SharedKeys.v25769, maskMove511), (EN.Certificate.SharedKeys.v27596,
       maskMove1079)]⟩,
     ⟨(blockIndex 59), (blockIndex 189), mark59, mark189, template306, [
       (EN.Certificate.SharedKeys.v25773, maskMove511), (EN.Certificate.SharedKeys.v27600,
       maskMove1079)]⟩,
     ⟨(blockIndex 59), (blockIndex 190), mark59, mark190, template306, [
       (EN.Certificate.SharedKeys.v25764, maskMove511), (EN.Certificate.SharedKeys.v27561,
       maskMove1079)]⟩,
     ⟨(blockIndex 59), (blockIndex 191), mark59, mark191, template306, [
       (EN.Certificate.SharedKeys.v25776, maskMove511), (EN.Certificate.SharedKeys.v27603,
       maskMove1079)]⟩,
     ⟨(blockIndex 59), (blockIndex 192), mark59, mark192, template306, [
       (EN.Certificate.SharedKeys.v25751, maskMove511), (EN.Certificate.SharedKeys.v27601,
       maskMove1079)]⟩] (by checked_rfl)

end Representatives6240

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6272


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 193), mark59, mark193, template306, [
      (EN.Certificate.SharedKeys.v25774, maskMove511), (EN.Certificate.SharedKeys.v27578,
      maskMove1079)]⟩,
     ⟨(blockIndex 59), (blockIndex 194), mark59, mark194, template306, [
       (EN.Certificate.SharedKeys.v25743, maskMove511), (EN.Certificate.SharedKeys.v27570,
       maskMove1079)]⟩,
     ⟨(blockIndex 59), (blockIndex 195), mark59, mark195, template306, [
       (EN.Certificate.SharedKeys.v25775, maskMove511), (EN.Certificate.SharedKeys.v27591,
       maskMove1079)]⟩,
     ⟨(blockIndex 59), (blockIndex 196), mark59, mark196, template307, [
       (EN.Certificate.SharedKeys.v19046, maskMove556), (EN.Certificate.SharedKeys.v27505,
       maskMove1117)]⟩,
     ⟨(blockIndex 59), (blockIndex 197), mark59, mark197, template307, [
       (EN.Certificate.SharedKeys.v19052, maskMove556), (EN.Certificate.SharedKeys.v27507,
       maskMove1117)]⟩,
     ⟨(blockIndex 59), (blockIndex 198), mark59, mark198, template307, [
       (EN.Certificate.SharedKeys.v19049, maskMove556), (EN.Certificate.SharedKeys.v27508,
       maskMove1117)]⟩,
     ⟨(blockIndex 59), (blockIndex 199), mark59, mark199, template307, [
       (EN.Certificate.SharedKeys.v19031, maskMove556), (EN.Certificate.SharedKeys.v27498,
       maskMove1117)]⟩,
     ⟨(blockIndex 59), (blockIndex 200), mark59, mark200, template307, [
       (EN.Certificate.SharedKeys.v19042, maskMove556), (EN.Certificate.SharedKeys.v27480,
       maskMove1117)]⟩,
     ⟨(blockIndex 59), (blockIndex 201), mark59, mark201, template307, [
       (EN.Certificate.SharedKeys.v19024, maskMove556), (EN.Certificate.SharedKeys.v27472,
       maskMove1117)]⟩,
     ⟨(blockIndex 59), (blockIndex 202), mark59, mark202, template307, [
       (EN.Certificate.SharedKeys.v19051, maskMove556), (EN.Certificate.SharedKeys.v27487,
       maskMove1117)]⟩,
     ⟨(blockIndex 59), (blockIndex 203), mark59, mark203, template308, [
       (EN.Certificate.SharedKeys.v22743, maskMove559), (EN.Certificate.SharedKeys.v27605,
       maskMove1119)]⟩,
     ⟨(blockIndex 59), (blockIndex 204), mark59, mark204, template308, [
       (EN.Certificate.SharedKeys.v22753, maskMove559), (EN.Certificate.SharedKeys.v27607,
       maskMove1119)]⟩,
     ⟨(blockIndex 59), (blockIndex 205), mark59, mark205, template308, [
       (EN.Certificate.SharedKeys.v22750, maskMove559), (EN.Certificate.SharedKeys.v27572,
       maskMove1119)]⟩,
     ⟨(blockIndex 59), (blockIndex 206), mark59, mark206, template308, [
       (EN.Certificate.SharedKeys.v22747, maskMove559), (EN.Certificate.SharedKeys.v27608,
       maskMove1119)]⟩,
     ⟨(blockIndex 59), (blockIndex 207), mark59, mark207, template308, [
       (EN.Certificate.SharedKeys.v22725, maskMove559), (EN.Certificate.SharedKeys.v27598,
       maskMove1119)]⟩,
     ⟨(blockIndex 59), (blockIndex 208), mark59, mark208, template308, [
       (EN.Certificate.SharedKeys.v22738, maskMove559), (EN.Certificate.SharedKeys.v27580,
       maskMove1119)]⟩,
     ⟨(blockIndex 59), (blockIndex 209), mark59, mark209, template308, [
       (EN.Certificate.SharedKeys.v22717, maskMove559), (EN.Certificate.SharedKeys.v27563,
       maskMove1119)]⟩,
     ⟨(blockIndex 59), (blockIndex 210), mark59, mark210, template308, [
       (EN.Certificate.SharedKeys.v22752, maskMove559), (EN.Certificate.SharedKeys.v27587,
       maskMove1119)]⟩,
     ⟨(blockIndex 59), (blockIndex 211), mark59, mark211, template309, [
       (EN.Certificate.SharedKeys.v26023, maskMove568), (EN.Certificate.SharedKeys.v27685,
       maskMove1127)]⟩,
     ⟨(blockIndex 59), (blockIndex 212), mark59, mark212, template309, [
       (EN.Certificate.SharedKeys.v26026, maskMove568), (EN.Certificate.SharedKeys.v27687,
       maskMove1127)]⟩,
     ⟨(blockIndex 59), (blockIndex 213), mark59, mark213, template309, [
       (EN.Certificate.SharedKeys.v26025, maskMove568), (EN.Certificate.SharedKeys.v27688,
       maskMove1127)]⟩,
     ⟨(blockIndex 59), (blockIndex 214), mark59, mark214, template309, [
       (EN.Certificate.SharedKeys.v25998, maskMove568), (EN.Certificate.SharedKeys.v27678,
       maskMove1127)]⟩,
     ⟨(blockIndex 59), (blockIndex 215), mark59, mark215, template309, [
       (EN.Certificate.SharedKeys.v26020, maskMove568), (EN.Certificate.SharedKeys.v27660,
       maskMove1127)]⟩,
     ⟨(blockIndex 59), (blockIndex 216), mark59, mark216, template309, [
       (EN.Certificate.SharedKeys.v26011, maskMove568), (EN.Certificate.SharedKeys.v27652,
       maskMove1127)]⟩,
     ⟨(blockIndex 59), (blockIndex 217), mark59, mark217, template309, [
       (EN.Certificate.SharedKeys.v25990, maskMove568), (EN.Certificate.SharedKeys.v27643,
       maskMove1127)]⟩,
     ⟨(blockIndex 59), (blockIndex 218), mark59, mark218, template309, [
       (EN.Certificate.SharedKeys.v26016, maskMove568), (EN.Certificate.SharedKeys.v27667,
       maskMove1127)]⟩,
     ⟨(blockIndex 59), (blockIndex 219), mark59, mark219, template310, [
       (EN.Certificate.SharedKeys.v26592, maskMove570), (EN.Certificate.SharedKeys.v27718,
       maskMove1130)]⟩,
     ⟨(blockIndex 59), (blockIndex 220), mark59, mark220, template310, [
       (EN.Certificate.SharedKeys.v26594, maskMove570), (EN.Certificate.SharedKeys.v27722,
       maskMove1130)]⟩,
     ⟨(blockIndex 59), (blockIndex 221), mark59, mark221, template310, [
       (EN.Certificate.SharedKeys.v26574, maskMove570), (EN.Certificate.SharedKeys.v27697,
       maskMove1130)]⟩,
     ⟨(blockIndex 59), (blockIndex 222), mark59, mark222, template310, [
       (EN.Certificate.SharedKeys.v26595, maskMove570), (EN.Certificate.SharedKeys.v27724,
       maskMove1130)]⟩,
     ⟨(blockIndex 59), (blockIndex 223), mark59, mark223, template310, [
       (EN.Certificate.SharedKeys.v26559, maskMove570), (EN.Certificate.SharedKeys.v27720,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 224), mark59, mark224, template310, [
       (EN.Certificate.SharedKeys.v26585, maskMove570), (EN.Certificate.SharedKeys.v27706,
       maskMove1130)]⟩] (by checked_rfl)

end Representatives6272

namespace Representatives6304


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 225), mark59, mark225, template310, [
      (EN.Certificate.SharedKeys.v26580, maskMove570), (EN.Certificate.SharedKeys.v27708,
      maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 226), mark59, mark226, template310, [
       (EN.Certificate.SharedKeys.v26550, maskMove570), (EN.Certificate.SharedKeys.v27699,
       maskMove1131)]⟩,
     ⟨(blockIndex 59), (blockIndex 227), mark59, mark227, template310, [
       (EN.Certificate.SharedKeys.v26589, maskMove570), (EN.Certificate.SharedKeys.v27715,
       maskMove1131)]⟩,
     ⟨(blockIndex 60), (blockIndex 60), mark60, mark60, template259, [
       (EN.Certificate.SharedKeys.v00999, maskMove1)]⟩,
     ⟨(blockIndex 60), (blockIndex 61), mark60, mark61, template260, [
       (EN.Certificate.SharedKeys.v04989, maskMove18)]⟩,
     ⟨(blockIndex 60), (blockIndex 62), mark60, mark62, template259, [
       (EN.Certificate.SharedKeys.v01020, maskMove1)]⟩,
     ⟨(blockIndex 60), (blockIndex 63), mark60, mark63, template260, [
       (EN.Certificate.SharedKeys.v04967, maskMove19)]⟩,
     ⟨(blockIndex 60), (blockIndex 64), mark60, mark64, template260, [
       (EN.Certificate.SharedKeys.v04985, maskMove19)]⟩,
     ⟨(blockIndex 60), (blockIndex 65), mark60, mark65, template261, [
       (EN.Certificate.SharedKeys.v05447, maskMove21)]⟩,
     ⟨(blockIndex 60), (blockIndex 66), mark60, mark66, template261, [
       (EN.Certificate.SharedKeys.v05463, maskMove20)]⟩,
     ⟨(blockIndex 60), (blockIndex 67), mark60, mark67, template261, [
       (EN.Certificate.SharedKeys.v05439, maskMove20)]⟩,
     ⟨(blockIndex 60), (blockIndex 68), mark60, mark68, template261, [
       (EN.Certificate.SharedKeys.v05482, maskMove20)]⟩,
     ⟨(blockIndex 60), (blockIndex 69), mark60, mark69, template261, [
       (EN.Certificate.SharedKeys.v05475, maskMove20)]⟩,
     ⟨(blockIndex 60), (blockIndex 70), mark60, mark70, template261, [
       (EN.Certificate.SharedKeys.v05488, maskMove20)]⟩,
     ⟨(blockIndex 60), (blockIndex 71), mark60, mark71, template262, [
       (EN.Certificate.SharedKeys.v05990, maskMove23)]⟩,
     ⟨(blockIndex 60), (blockIndex 72), mark60, mark72, template262, [
       (EN.Certificate.SharedKeys.v06015, maskMove23)]⟩,
     ⟨(blockIndex 60), (blockIndex 73), mark60, mark73, template262, [
       (EN.Certificate.SharedKeys.v06054, maskMove23)]⟩,
     ⟨(blockIndex 60), (blockIndex 74), mark60, mark74, template262, [
       (EN.Certificate.SharedKeys.v06041, maskMove22)]⟩,
     ⟨(blockIndex 60), (blockIndex 75), mark60, mark75, template262, [
       (EN.Certificate.SharedKeys.v06040, maskMove23)]⟩,
     ⟨(blockIndex 60), (blockIndex 76), mark60, mark76, template262, [
       (EN.Certificate.SharedKeys.v06060, maskMove23)]⟩,
     ⟨(blockIndex 60), (blockIndex 77), mark60, mark77, template263, [
       (EN.Certificate.SharedKeys.v06287, maskMove24)]⟩,
     ⟨(blockIndex 60), (blockIndex 78), mark60, mark78, template263, [
       (EN.Certificate.SharedKeys.v06322, maskMove24)]⟩,
     ⟨(blockIndex 60), (blockIndex 79), mark60, mark79, template263, [
       (EN.Certificate.SharedKeys.v06245, maskMove24)]⟩,
     ⟨(blockIndex 60), (blockIndex 80), mark60, mark80, template263, [
       (EN.Certificate.SharedKeys.v06385, maskMove24)]⟩,
     ⟨(blockIndex 60), (blockIndex 81), mark60, mark81, template263, [
       (EN.Certificate.SharedKeys.v06371, maskMove24)]⟩,
     ⟨(blockIndex 60), (blockIndex 82), mark60, mark82, template263, [
       (EN.Certificate.SharedKeys.v06350, maskMove24)]⟩,
     ⟨(blockIndex 60), (blockIndex 83), mark60, mark83, template263, [
       (EN.Certificate.SharedKeys.v06392, maskMove24)]⟩,
     ⟨(blockIndex 60), (blockIndex 84), mark60, mark84, template264, [
       (EN.Certificate.SharedKeys.v07022, maskMove25)]⟩,
     ⟨(blockIndex 60), (blockIndex 85), mark60, mark85, template264, [
       (EN.Certificate.SharedKeys.v07069, maskMove25)]⟩,
     ⟨(blockIndex 60), (blockIndex 86), mark60, mark86, template264, [
       (EN.Certificate.SharedKeys.v07042, maskMove25)]⟩,
     ⟨(blockIndex 60), (blockIndex 87), mark60, mark87, template264, [
       (EN.Certificate.SharedKeys.v07055, maskMove25)]⟩,
     ⟨(blockIndex 60), (blockIndex 88), mark60, mark88, template264, [
       (EN.Certificate.SharedKeys.v07048, maskMove25)]⟩] (by checked_rfl)

end Representatives6304

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6336


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 89), mark60, mark89, template264, [
      (EN.Certificate.SharedKeys.v07062, maskMove25)]⟩,
     ⟨(blockIndex 60), (blockIndex 90), mark60, mark90, template265, [
       (EN.Certificate.SharedKeys.v08257, maskMove28)]⟩,
     ⟨(blockIndex 60), (blockIndex 91), mark60, mark91, template265, [
       (EN.Certificate.SharedKeys.v08288, maskMove28)]⟩,
     ⟨(blockIndex 60), (blockIndex 92), mark60, mark92, template265, [
       (EN.Certificate.SharedKeys.v08262, maskMove27)]⟩,
     ⟨(blockIndex 60), (blockIndex 93), mark60, mark93, template265, [
       (EN.Certificate.SharedKeys.v08317, maskMove28)]⟩,
     ⟨(blockIndex 60), (blockIndex 94), mark60, mark94, template265, [
       (EN.Certificate.SharedKeys.v08329, maskMove28)]⟩,
     ⟨(blockIndex 60), (blockIndex 95), mark60, mark95, template265, [
       (EN.Certificate.SharedKeys.v08305, maskMove28)]⟩,
     ⟨(blockIndex 60), (blockIndex 96), mark60, mark96, template265, [
       (EN.Certificate.SharedKeys.v08322, maskMove27)]⟩,
     ⟨(blockIndex 60), (blockIndex 97), mark60, mark97, template266, [
       (EN.Certificate.SharedKeys.v08558, maskMove29)]⟩,
     ⟨(blockIndex 60), (blockIndex 98), mark60, mark98, template266, [
       (EN.Certificate.SharedKeys.v08584, maskMove29)]⟩,
     ⟨(blockIndex 60), (blockIndex 99), mark60, mark99, template266, [
       (EN.Certificate.SharedKeys.v08618, maskMove29)]⟩,
     ⟨(blockIndex 60), (blockIndex 100), mark60, mark100, template266, [
       (EN.Certificate.SharedKeys.v08625, maskMove29)]⟩,
     ⟨(blockIndex 60), (blockIndex 101), mark60, mark101, template266, [
       (EN.Certificate.SharedKeys.v08604, maskMove29)]⟩,
     ⟨(blockIndex 60), (blockIndex 102), mark60, mark102, template266, [
       (EN.Certificate.SharedKeys.v08632, maskMove29)]⟩,
     ⟨(blockIndex 60), (blockIndex 103), mark60, mark103, template266, [
       (EN.Certificate.SharedKeys.v08638, maskMove29)]⟩,
     ⟨(blockIndex 60), (blockIndex 104), mark60, mark104, template267, [
       (EN.Certificate.SharedKeys.v08749, maskMove31)]⟩,
     ⟨(blockIndex 60), (blockIndex 105), mark60, mark105, template267, [
       (EN.Certificate.SharedKeys.v08791, maskMove31)]⟩,
     ⟨(blockIndex 60), (blockIndex 106), mark60, mark106, template267, [
       (EN.Certificate.SharedKeys.v08700, maskMove31)]⟩,
     ⟨(blockIndex 60), (blockIndex 107), mark60, mark107, template267, [
       (EN.Certificate.SharedKeys.v08889, maskMove31)]⟩,
     ⟨(blockIndex 60), (blockIndex 108), mark60, mark108, template267, [
       (EN.Certificate.SharedKeys.v08896, maskMove31)]⟩,
     ⟨(blockIndex 60), (blockIndex 109), mark60, mark109, template267, [
       (EN.Certificate.SharedKeys.v08826, maskMove31)]⟩,
     ⟨(blockIndex 60), (blockIndex 110), mark60, mark110, template267, [
       (EN.Certificate.SharedKeys.v08854, maskMove31)]⟩,
     ⟨(blockIndex 60), (blockIndex 111), mark60, mark111, template267, [
       (EN.Certificate.SharedKeys.v08875, maskMove31)]⟩,
     ⟨(blockIndex 60), (blockIndex 112), mark60, mark112, template268, [
       (EN.Certificate.SharedKeys.v01042, maskMove1)]⟩,
     ⟨(blockIndex 60), (blockIndex 113), mark60, mark113, template269, [
       (EN.Certificate.SharedKeys.v04962, maskMove32)]⟩,
     ⟨(blockIndex 60), (blockIndex 114), mark60, mark114, template268, [
       (EN.Certificate.SharedKeys.v01056, maskMove1)]⟩,
     ⟨(blockIndex 60), (blockIndex 115), mark60, mark115, template269, [
       (EN.Certificate.SharedKeys.v04951, maskMove32)]⟩,
     ⟨(blockIndex 60), (blockIndex 120), mark60, mark120, template269, [
       (EN.Certificate.SharedKeys.v04955, maskMove32)]⟩,
     ⟨(blockIndex 60), (blockIndex 121), mark60, mark121, template270, [
       (EN.Certificate.SharedKeys.v05988, maskMove34)]⟩,
     ⟨(blockIndex 60), (blockIndex 122), mark60, mark122, template270, [
       (EN.Certificate.SharedKeys.v05981, maskMove34)]⟩,
     ⟨(blockIndex 60), (blockIndex 123), mark60, mark123, template270, [
       (EN.Certificate.SharedKeys.v05981, maskMove35)]⟩,
     ⟨(blockIndex 60), (blockIndex 124), mark60, mark124, template270, [
       (EN.Certificate.SharedKeys.v05969, maskMove34)]⟩] (by checked_rfl)

end Representatives6336

namespace Representatives6368


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 125), mark60, mark125, template270, [
      (EN.Certificate.SharedKeys.v05975, maskMove34)]⟩,
     ⟨(blockIndex 60), (blockIndex 126), mark60, mark126, template270, [
       (EN.Certificate.SharedKeys.v05994, maskMove34)]⟩,
     ⟨(blockIndex 60), (blockIndex 127), mark60, mark127, template271, [
       (EN.Certificate.SharedKeys.v05443, maskMove37)]⟩,
     ⟨(blockIndex 60), (blockIndex 128), mark60, mark128, template271, [
       (EN.Certificate.SharedKeys.v05429, maskMove37)]⟩,
     ⟨(blockIndex 60), (blockIndex 129), mark60, mark129, template271, [
       (EN.Certificate.SharedKeys.v05410, maskMove37)]⟩,
     ⟨(blockIndex 60), (blockIndex 130), mark60, mark130, template271, [
       (EN.Certificate.SharedKeys.v05422, maskMove37)]⟩,
     ⟨(blockIndex 60), (blockIndex 131), mark60, mark131, template271, [
       (EN.Certificate.SharedKeys.v05417, maskMove36)]⟩,
     ⟨(blockIndex 60), (blockIndex 132), mark60, mark132, template271, [
       (EN.Certificate.SharedKeys.v05436, maskMove37)]⟩,
     ⟨(blockIndex 60), (blockIndex 133), mark60, mark133, template272, [
       (EN.Certificate.SharedKeys.v06285, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 134), mark60, mark134, template272, [
       (EN.Certificate.SharedKeys.v06278, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 135), mark60, mark135, template272, [
       (EN.Certificate.SharedKeys.v06271, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 136), mark60, mark136, template272, [
       (EN.Certificate.SharedKeys.v06257, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 137), mark60, mark137, template272, [
       (EN.Certificate.SharedKeys.v06264, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 138), mark60, mark138, template272, [
       (EN.Certificate.SharedKeys.v06215, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 139), mark60, mark139, template272, [
       (EN.Certificate.SharedKeys.v06292, maskMove38)]⟩,
     ⟨(blockIndex 60), (blockIndex 140), mark60, mark140, template273, [
       (EN.Certificate.SharedKeys.v07020, maskMove39)]⟩,
     ⟨(blockIndex 60), (blockIndex 141), mark60, mark141, template273, [
       (EN.Certificate.SharedKeys.v07027, maskMove39)]⟩,
     ⟨(blockIndex 60), (blockIndex 142), mark60, mark142, template273, [
       (EN.Certificate.SharedKeys.v07013, maskMove39)]⟩,
     ⟨(blockIndex 60), (blockIndex 143), mark60, mark143, template273, [
       (EN.Certificate.SharedKeys.v07033, maskMove39)]⟩,
     ⟨(blockIndex 60), (blockIndex 144), mark60, mark144, template273, [
       (EN.Certificate.SharedKeys.v07020, maskMove40)]⟩,
     ⟨(blockIndex 60), (blockIndex 145), mark60, mark145, template273, [
       (EN.Certificate.SharedKeys.v07027, maskMove40)]⟩,
     ⟨(blockIndex 60), (blockIndex 146), mark60, mark146, template274, [
       (EN.Certificate.SharedKeys.v08557, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 147), mark60, mark147, template274, [
       (EN.Certificate.SharedKeys.v08564, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 148), mark60, mark148, template274, [
       (EN.Certificate.SharedKeys.v08551, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 149), mark60, mark149, template274, [
       (EN.Certificate.SharedKeys.v08539, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 150), mark60, mark150, template274, [
       (EN.Certificate.SharedKeys.v08545, maskMove41)]⟩,
     ⟨(blockIndex 60), (blockIndex 151), mark60, mark151, template274, [
       (EN.Certificate.SharedKeys.v08557, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 152), mark60, mark152, template274, [
       (EN.Certificate.SharedKeys.v08564, maskMove42)]⟩,
     ⟨(blockIndex 60), (blockIndex 153), mark60, mark153, template275, [
       (EN.Certificate.SharedKeys.v08254, maskMove44)]⟩,
     ⟨(blockIndex 60), (blockIndex 154), mark60, mark154, template275, [
       (EN.Certificate.SharedKeys.v08268, maskMove44)]⟩,
     ⟨(blockIndex 60), (blockIndex 155), mark60, mark155, template275, [
       (EN.Certificate.SharedKeys.v08228, maskMove44)]⟩,
     ⟨(blockIndex 60), (blockIndex 156), mark60, mark156, template275, [
       (EN.Certificate.SharedKeys.v08240, maskMove44)]⟩] (by checked_rfl)

end Representatives6368

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6400


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 157), mark60, mark157, template275, [
      (EN.Certificate.SharedKeys.v08235, maskMove44)]⟩,
     ⟨(blockIndex 60), (blockIndex 158), mark60, mark158, template275, [
       (EN.Certificate.SharedKeys.v08247, maskMove44)]⟩,
     ⟨(blockIndex 60), (blockIndex 159), mark60, mark159, template275, [
       (EN.Certificate.SharedKeys.v08261, maskMove44)]⟩,
     ⟨(blockIndex 60), (blockIndex 160), mark60, mark160, template276, [
       (EN.Certificate.SharedKeys.v08748, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 161), mark60, mark161, template276, [
       (EN.Certificate.SharedKeys.v08755, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 162), mark60, mark162, template276, [
       (EN.Certificate.SharedKeys.v08727, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 163), mark60, mark163, template276, [
       (EN.Certificate.SharedKeys.v08713, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 164), mark60, mark164, template276, [
       (EN.Certificate.SharedKeys.v08720, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 165), mark60, mark165, template276, [
       (EN.Certificate.SharedKeys.v08664, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 166), mark60, mark166, template276, [
       (EN.Certificate.SharedKeys.v08734, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 167), mark60, mark167, template276, [
       (EN.Certificate.SharedKeys.v08741, maskMove45)]⟩,
     ⟨(blockIndex 60), (blockIndex 168), mark60, mark168, template277, [
       (EN.Certificate.SharedKeys.v09499, maskMove57)]⟩,
     ⟨(blockIndex 60), (blockIndex 169), mark60, mark169, template277, [
       (EN.Certificate.SharedKeys.v09507, maskMove46)]⟩,
     ⟨(blockIndex 60), (blockIndex 170), mark60, mark170, template277, [
       (EN.Certificate.SharedKeys.v09493, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 171), mark60, mark171, template277, [
       (EN.Certificate.SharedKeys.v09497, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 172), mark60, mark172, template277, [
       (EN.Certificate.SharedKeys.v09505, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 173), mark60, mark173, template277, [
       (EN.Certificate.SharedKeys.v09502, maskMove50)]⟩,
     ⟨(blockIndex 60), (blockIndex 174), mark60, mark174, template278, [
       (EN.Certificate.SharedKeys.v09570, maskMove58)]⟩,
     ⟨(blockIndex 60), (blockIndex 175), mark60, mark175, template278, [
       (EN.Certificate.SharedKeys.v09596, maskMove58)]⟩,
     ⟨(blockIndex 60), (blockIndex 176), mark60, mark176, template278, [
       (EN.Certificate.SharedKeys.v09529, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 177), mark60, mark177, template278, [
       (EN.Certificate.SharedKeys.v09602, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 178), mark60, mark178, template278, [
       (EN.Certificate.SharedKeys.v09609, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 179), mark60, mark179, template278, [
       (EN.Certificate.SharedKeys.v09562, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 180), mark60, mark180, template278, [
       (EN.Certificate.SharedKeys.v09588, maskMove59)]⟩,
     ⟨(blockIndex 60), (blockIndex 181), mark60, mark181, template279, [
       (EN.Certificate.SharedKeys.v09568, maskMove60)]⟩,
     ⟨(blockIndex 60), (blockIndex 182), mark60, mark182, template279, [
       (EN.Certificate.SharedKeys.v09561, maskMove60)]⟩,
     ⟨(blockIndex 60), (blockIndex 183), mark60, mark183, template279, [
       (EN.Certificate.SharedKeys.v09535, maskMove60)]⟩,
     ⟨(blockIndex 60), (blockIndex 184), mark60, mark184, template279, [
       (EN.Certificate.SharedKeys.v09542, maskMove60)]⟩,
     ⟨(blockIndex 60), (blockIndex 185), mark60, mark185, template279, [
       (EN.Certificate.SharedKeys.v09514, maskMove60)]⟩,
     ⟨(blockIndex 60), (blockIndex 186), mark60, mark186, template279, [
       (EN.Certificate.SharedKeys.v09554, maskMove60)]⟩,
     ⟨(blockIndex 60), (blockIndex 187), mark60, mark187, template279, [
       (EN.Certificate.SharedKeys.v09549, maskMove60)]⟩,
     ⟨(blockIndex 60), (blockIndex 188), mark60, mark188, template280, [
       (EN.Certificate.SharedKeys.v09721, maskMove63)]⟩] (by checked_rfl)

end Representatives6400

namespace Representatives6432


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 189), mark60, mark189, template280, [
      (EN.Certificate.SharedKeys.v09726, maskMove63)]⟩,
     ⟨(blockIndex 60), (blockIndex 190), mark60, mark190, template280, [
       (EN.Certificate.SharedKeys.v09654, maskMove62)]⟩,
     ⟨(blockIndex 60), (blockIndex 191), mark60, mark191, template280, [
       (EN.Certificate.SharedKeys.v09707, maskMove63)]⟩,
     ⟨(blockIndex 60), (blockIndex 192), mark60, mark192, template280, [
       (EN.Certificate.SharedKeys.v09714, maskMove63)]⟩,
     ⟨(blockIndex 60), (blockIndex 193), mark60, mark193, template280, [
       (EN.Certificate.SharedKeys.v09639, maskMove63)]⟩,
     ⟨(blockIndex 60), (blockIndex 194), mark60, mark194, template280, [
       (EN.Certificate.SharedKeys.v09694, maskMove62)]⟩,
     ⟨(blockIndex 60), (blockIndex 195), mark60, mark195, template280, [
       (EN.Certificate.SharedKeys.v09679, maskMove63)]⟩,
     ⟨(blockIndex 60), (blockIndex 196), mark60, mark196, template281, [
       (EN.Certificate.SharedKeys.v09768, maskMove67)]⟩,
     ⟨(blockIndex 60), (blockIndex 197), mark60, mark197, template281, [
       (EN.Certificate.SharedKeys.v09778, maskMove67)]⟩,
     ⟨(blockIndex 60), (blockIndex 198), mark60, mark198, template281, [
       (EN.Certificate.SharedKeys.v09762, maskMove67)]⟩,
     ⟨(blockIndex 60), (blockIndex 199), mark60, mark199, template281, [
       (EN.Certificate.SharedKeys.v09789, maskMove67)]⟩,
     ⟨(blockIndex 60), (blockIndex 200), mark60, mark200, template281, [
       (EN.Certificate.SharedKeys.v09751, maskMove67)]⟩,
     ⟨(blockIndex 60), (blockIndex 201), mark60, mark201, template281, [
       (EN.Certificate.SharedKeys.v09783, maskMove64)]⟩,
     ⟨(blockIndex 60), (blockIndex 202), mark60, mark202, template281, [
       (EN.Certificate.SharedKeys.v09771, maskMove65)]⟩,
     ⟨(blockIndex 60), (blockIndex 203), mark60, mark203, template282, [
       (EN.Certificate.SharedKeys.v09997, maskMove68)]⟩,
     ⟨(blockIndex 60), (blockIndex 204), mark60, mark204, template282, [
       (EN.Certificate.SharedKeys.v10018, maskMove68)]⟩,
     ⟨(blockIndex 60), (blockIndex 205), mark60, mark205, template282, [
       (EN.Certificate.SharedKeys.v09843, maskMove68)]⟩,
     ⟨(blockIndex 60), (blockIndex 206), mark60, mark206, template282, [
       (EN.Certificate.SharedKeys.v10032, maskMove68)]⟩,
     ⟨(blockIndex 60), (blockIndex 207), mark60, mark207, template282, [
       (EN.Certificate.SharedKeys.v10039, maskMove68)]⟩,
     ⟨(blockIndex 60), (blockIndex 208), mark60, mark208, template282, [
       (EN.Certificate.SharedKeys.v09892, maskMove68)]⟩,
     ⟨(blockIndex 60), (blockIndex 209), mark60, mark209, template282, [
       (EN.Certificate.SharedKeys.v09934, maskMove68)]⟩,
     ⟨(blockIndex 60), (blockIndex 210), mark60, mark210, template282, [
       (EN.Certificate.SharedKeys.v09969, maskMove68)]⟩,
     ⟨(blockIndex 60), (blockIndex 211), mark60, mark211, template283, [
       (EN.Certificate.SharedKeys.v09996, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 212), mark60, mark212, template283, [
       (EN.Certificate.SharedKeys.v10003, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 213), mark60, mark213, template283, [
       (EN.Certificate.SharedKeys.v09982, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 214), mark60, mark214, template283, [
       (EN.Certificate.SharedKeys.v09989, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 215), mark60, mark215, template283, [
       (EN.Certificate.SharedKeys.v09828, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 216), mark60, mark216, template283, [
       (EN.Certificate.SharedKeys.v09877, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 217), mark60, mark217, template283, [
       (EN.Certificate.SharedKeys.v09954, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 218), mark60, mark218, template283, [
       (EN.Certificate.SharedKeys.v09919, maskMove69)]⟩,
     ⟨(blockIndex 60), (blockIndex 219), mark60, mark219, template284, [
       (EN.Certificate.SharedKeys.v10193, maskMove71)]⟩,
     ⟨(blockIndex 60), (blockIndex 220), mark60, mark220, template284, [
       (EN.Certificate.SharedKeys.v10198, maskMove71)]⟩] (by checked_rfl)

end Representatives6432

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6464


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 221), mark60, mark221, template284, [
      (EN.Certificate.SharedKeys.v10100, maskMove70)]⟩,
     ⟨(blockIndex 60), (blockIndex 222), mark60, mark222, template284, [
       (EN.Certificate.SharedKeys.v10179, maskMove71)]⟩,
     ⟨(blockIndex 60), (blockIndex 223), mark60, mark223, template284, [
       (EN.Certificate.SharedKeys.v10186, maskMove71)]⟩,
     ⟨(blockIndex 60), (blockIndex 224), mark60, mark224, template284, [
       (EN.Certificate.SharedKeys.v10085, maskMove71)]⟩,
     ⟨(blockIndex 60), (blockIndex 225), mark60, mark225, template284, [
       (EN.Certificate.SharedKeys.v10125, maskMove71)]⟩,
     ⟨(blockIndex 60), (blockIndex 226), mark60, mark226, template284, [
       (EN.Certificate.SharedKeys.v10166, maskMove70)]⟩,
     ⟨(blockIndex 60), (blockIndex 227), mark60, mark227, template284, [
       (EN.Certificate.SharedKeys.v10151, maskMove71)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), mark61, mark61, template285, [
       (EN.Certificate.SharedKeys.v16259, maskMove202), (EN.Certificate.SharedKeys.v22043,
       maskMove769)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), mark61, mark62, template286, [
       (EN.Certificate.SharedKeys.v04967, maskMove19)]⟩,
     ⟨(blockIndex 61), (blockIndex 63), mark61, mark63, template285, [
       (EN.Certificate.SharedKeys.v16248, maskMove202), (EN.Certificate.SharedKeys.v22040,
       maskMove769)]⟩,
     ⟨(blockIndex 61), (blockIndex 64), mark61, mark64, template285, [
       (EN.Certificate.SharedKeys.v16253, maskMove203), (EN.Certificate.SharedKeys.v22044,
       maskMove770)]⟩,
     ⟨(blockIndex 61), (blockIndex 65), mark61, mark65, template287, [
       (EN.Certificate.SharedKeys.v16902, maskMove204), (EN.Certificate.SharedKeys.v22156,
       maskMove771)]⟩,
     ⟨(blockIndex 61), (blockIndex 66), mark61, mark66, template287, [
       (EN.Certificate.SharedKeys.v16910, maskMove204), (EN.Certificate.SharedKeys.v22162,
       maskMove771)]⟩,
     ⟨(blockIndex 61), (blockIndex 67), mark61, mark67, template287, [
       (EN.Certificate.SharedKeys.v16907, maskMove204), (EN.Certificate.SharedKeys.v22149,
       maskMove771)]⟩,
     ⟨(blockIndex 61), (blockIndex 68), mark61, mark68, template287, [
       (EN.Certificate.SharedKeys.v16911, maskMove204), (EN.Certificate.SharedKeys.v22171,
       maskMove771)]⟩,
     ⟨(blockIndex 61), (blockIndex 69), mark61, mark69, template287, [
       (EN.Certificate.SharedKeys.v16902, maskMove205), (EN.Certificate.SharedKeys.v22167,
       maskMove771)]⟩,
     ⟨(blockIndex 61), (blockIndex 70), mark61, mark70, template287, [
       (EN.Certificate.SharedKeys.v16907, maskMove205), (EN.Certificate.SharedKeys.v22172,
       maskMove771)]⟩,
     ⟨(blockIndex 61), (blockIndex 71), mark61, mark71, template288, [
       (EN.Certificate.SharedKeys.v18011, maskMove208), (EN.Certificate.SharedKeys.v22657,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 72), mark61, mark72, template288, [
       (EN.Certificate.SharedKeys.v18014, maskMove208), (EN.Certificate.SharedKeys.v22662,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 73), mark61, mark73, template288, [
       (EN.Certificate.SharedKeys.v18016, maskMove208), (EN.Certificate.SharedKeys.v22671,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 74), mark61, mark74, template288, [
       (EN.Certificate.SharedKeys.v17996, maskMove208), (EN.Certificate.SharedKeys.v22667,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 75), mark61, mark75, template288, [
       (EN.Certificate.SharedKeys.v18017, maskMove208), (EN.Certificate.SharedKeys.v22667,
       maskMove775)]⟩,
     ⟨(blockIndex 61), (blockIndex 76), mark61, mark76, template288, [
       (EN.Certificate.SharedKeys.v18002, maskMove208), (EN.Certificate.SharedKeys.v22672,
       maskMove774)]⟩,
     ⟨(blockIndex 61), (blockIndex 77), mark61, mark77, template289, [
       (EN.Certificate.SharedKeys.v18445, maskMove211), (EN.Certificate.SharedKeys.v22722,
       maskMove778)]⟩,
     ⟨(blockIndex 61), (blockIndex 78), mark61, mark78, template289, [
       (EN.Certificate.SharedKeys.v18451, maskMove211), (EN.Certificate.SharedKeys.v22729,
       maskMove778)]⟩,
     ⟨(blockIndex 61), (blockIndex 79), mark61, mark79, template289, [
       (EN.Certificate.SharedKeys.v18438, maskMove211), (EN.Certificate.SharedKeys.v22714,
       maskMove778)]⟩,
     ⟨(blockIndex 61), (blockIndex 80), mark61, mark80, template289, [
       (EN.Certificate.SharedKeys.v18466, maskMove211), (EN.Certificate.SharedKeys.v22744,
       maskMove778)]⟩,
     ⟨(blockIndex 61), (blockIndex 81), mark61, mark81, template289, [
       (EN.Certificate.SharedKeys.v18456, maskMove211), (EN.Certificate.SharedKeys.v22740,
       maskMove778)]⟩,
     ⟨(blockIndex 61), (blockIndex 82), mark61, mark82, template289, [
       (EN.Certificate.SharedKeys.v18465, maskMove211), (EN.Certificate.SharedKeys.v22735,
       maskMove778)]⟩,
     ⟨(blockIndex 61), (blockIndex 83), mark61, mark83, template289, [
       (EN.Certificate.SharedKeys.v18460, maskMove211), (EN.Certificate.SharedKeys.v22745,
       maskMove778)]⟩,
     ⟨(blockIndex 61), (blockIndex 84), mark61, mark84, template290, [
       (EN.Certificate.SharedKeys.v17026, maskMove219), (EN.Certificate.SharedKeys.v24698,
       maskMove789)]⟩,
     ⟨(blockIndex 61), (blockIndex 85), mark61, mark85, template290, [
       (EN.Certificate.SharedKeys.v17030, maskMove219), (EN.Certificate.SharedKeys.v24706,
       maskMove789)]⟩] (by checked_rfl)

end Representatives6464

namespace Representatives6496


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 86), mark61, mark86, template290, [
      (EN.Certificate.SharedKeys.v17028, maskMove219), (EN.Certificate.SharedKeys.v24705,
      maskMove789)]⟩,
     ⟨(blockIndex 61), (blockIndex 87), mark61, mark87, template290, [
       (EN.Certificate.SharedKeys.v17018, maskMove219), (EN.Certificate.SharedKeys.v24693,
       maskMove789)]⟩,
     ⟨(blockIndex 61), (blockIndex 88), mark61, mark88, template290, [
       (EN.Certificate.SharedKeys.v17029, maskMove219), (EN.Certificate.SharedKeys.v24702,
       maskMove789)]⟩,
     ⟨(blockIndex 61), (blockIndex 89), mark61, mark89, template290, [
       (EN.Certificate.SharedKeys.v17019, maskMove220), (EN.Certificate.SharedKeys.v24680,
       maskMove789)]⟩,
     ⟨(blockIndex 61), (blockIndex 90), mark61, mark90, template291, [
       (EN.Certificate.SharedKeys.v18456, maskMove223), (EN.Certificate.SharedKeys.v25754,
       maskMove791)]⟩,
     ⟨(blockIndex 61), (blockIndex 91), mark61, mark91, template291, [
       (EN.Certificate.SharedKeys.v18463, maskMove223), (EN.Certificate.SharedKeys.v25761,
       maskMove791)]⟩,
     ⟨(blockIndex 61), (blockIndex 92), mark61, mark92, template291, [
       (EN.Certificate.SharedKeys.v18460, maskMove223), (EN.Certificate.SharedKeys.v25746,
       maskMove791)]⟩,
     ⟨(blockIndex 61), (blockIndex 93), mark61, mark93, template291, [
       (EN.Certificate.SharedKeys.v18466, maskMove223), (EN.Certificate.SharedKeys.v25782,
       maskMove791)]⟩,
     ⟨(blockIndex 61), (blockIndex 94), mark61, mark94, template291, [
       (EN.Certificate.SharedKeys.v18445, maskMove223), (EN.Certificate.SharedKeys.v25772,
       maskMove791)]⟩,
     ⟨(blockIndex 61), (blockIndex 95), mark61, mark95, template291, [
       (EN.Certificate.SharedKeys.v18465, maskMove223), (EN.Certificate.SharedKeys.v25779,
       maskMove791)]⟩,
     ⟨(blockIndex 61), (blockIndex 96), mark61, mark96, template291, [
       (EN.Certificate.SharedKeys.v18438, maskMove223), (EN.Certificate.SharedKeys.v25767,
       maskMove791)]⟩,
     ⟨(blockIndex 61), (blockIndex 97), mark61, mark97, template292, [
       (EN.Certificate.SharedKeys.v21918, maskMove231), (EN.Certificate.SharedKeys.v26505,
       maskMove801)]⟩,
     ⟨(blockIndex 61), (blockIndex 98), mark61, mark98, template292, [
       (EN.Certificate.SharedKeys.v21921, maskMove231), (EN.Certificate.SharedKeys.v26513,
       maskMove801)]⟩,
     ⟨(blockIndex 61), (blockIndex 99), mark61, mark99, template292, [
       (EN.Certificate.SharedKeys.v21923, maskMove231), (EN.Certificate.SharedKeys.v26541,
       maskMove801)]⟩,
     ⟨(blockIndex 61), (blockIndex 100), mark61, mark100, template292, [
       (EN.Certificate.SharedKeys.v21908, maskMove231), (EN.Certificate.SharedKeys.v26538,
       maskMove801)]⟩,
     ⟨(blockIndex 61), (blockIndex 101), mark61, mark101, template292, [
       (EN.Certificate.SharedKeys.v21925, maskMove231), (EN.Certificate.SharedKeys.v26526,
       maskMove801)]⟩,
     ⟨(blockIndex 61), (blockIndex 102), mark61, mark102, template292, [
       (EN.Certificate.SharedKeys.v21924, maskMove231), (EN.Certificate.SharedKeys.v26531,
       maskMove801)]⟩,
     ⟨(blockIndex 61), (blockIndex 103), mark61, mark103, template292, [
       (EN.Certificate.SharedKeys.v21909, maskMove232), (EN.Certificate.SharedKeys.v26520,
       maskMove801)]⟩,
     ⟨(blockIndex 61), (blockIndex 104), mark61, mark104, template293, [
       (EN.Certificate.SharedKeys.v22537, maskMove235), (EN.Certificate.SharedKeys.v26560,
       maskMove804)]⟩,
     ⟨(blockIndex 61), (blockIndex 105), mark61, mark105, template293, [
       (EN.Certificate.SharedKeys.v22542, maskMove235), (EN.Certificate.SharedKeys.v26568,
       maskMove804)]⟩,
     ⟨(blockIndex 61), (blockIndex 106), mark61, mark106, template293, [
       (EN.Certificate.SharedKeys.v22530, maskMove235), (EN.Certificate.SharedKeys.v26551,
       maskMove804)]⟩,
     ⟨(blockIndex 61), (blockIndex 107), mark61, mark107, template293, [
       (EN.Certificate.SharedKeys.v22546, maskMove235), (EN.Certificate.SharedKeys.v26596,
       maskMove804)]⟩,
     ⟨(blockIndex 61), (blockIndex 108), mark61, mark108, template293, [
       (EN.Certificate.SharedKeys.v22537, maskMove236), (EN.Certificate.SharedKeys.v26593,
       maskMove804)]⟩,
     ⟨(blockIndex 61), (blockIndex 109), mark61, mark109, template293, [
       (EN.Certificate.SharedKeys.v22545, maskMove235), (EN.Certificate.SharedKeys.v26581,
       maskMove804)]⟩,
     ⟨(blockIndex 61), (blockIndex 110), mark61, mark110, template293, [
       (EN.Certificate.SharedKeys.v22545, maskMove236), (EN.Certificate.SharedKeys.v26586,
       maskMove804)]⟩,
     ⟨(blockIndex 61), (blockIndex 111), mark61, mark111, template293, [
       (EN.Certificate.SharedKeys.v22530, maskMove236), (EN.Certificate.SharedKeys.v26575,
       maskMove804)]⟩,
     ⟨(blockIndex 61), (blockIndex 113), mark61, mark113, template295, [
       (EN.Certificate.SharedKeys.v17974, maskMove327), (EN.Certificate.SharedKeys.v27395,
       maskMove914)]⟩,
     ⟨(blockIndex 61), (blockIndex 114), mark61, mark114, template294, [
       (EN.Certificate.SharedKeys.v04980, maskMove18)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), mark61, mark115, template295, [
       (EN.Certificate.SharedKeys.v17967, maskMove328), (EN.Certificate.SharedKeys.v27397,
       maskMove914)]⟩,
     ⟨(blockIndex 61), (blockIndex 120), mark61, mark120, template295, [
       (EN.Certificate.SharedKeys.v17971, maskMove328), (EN.Certificate.SharedKeys.v27396,
       maskMove913)]⟩,
     ⟨(blockIndex 61), (blockIndex 121), mark61, mark121, template296, [
       (EN.Certificate.SharedKeys.v22040, maskMove329), (EN.Certificate.SharedKeys.v27408,
       maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), mark61, mark122, template296, [
       (EN.Certificate.SharedKeys.v22044, maskMove329), (EN.Certificate.SharedKeys.v27413,
       maskMove915)]⟩] (by checked_rfl)

end Representatives6496

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6528


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 123), mark61, mark123, template296, [
      (EN.Certificate.SharedKeys.v22044, maskMove330), (EN.Certificate.SharedKeys.v27402,
      maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 124), mark61, mark124, template296, [
       (EN.Certificate.SharedKeys.v22043, maskMove329), (EN.Certificate.SharedKeys.v27417,
       maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), mark61, mark125, template296, [
       (EN.Certificate.SharedKeys.v22031, maskMove329), (EN.Certificate.SharedKeys.v27416,
       maskMove915)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), mark61, mark126, template296, [
       (EN.Certificate.SharedKeys.v22045, maskMove329), (EN.Certificate.SharedKeys.v27414,
       maskMove916)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), mark61, mark127, template297, [
       (EN.Certificate.SharedKeys.v24471, maskMove341), (EN.Certificate.SharedKeys.v27458,
       maskMove920)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), mark61, mark128, template297, [
       (EN.Certificate.SharedKeys.v24469, maskMove341), (EN.Certificate.SharedKeys.v27457,
       maskMove920)]⟩,
     ⟨(blockIndex 61), (blockIndex 129), mark61, mark129, template297, [
       (EN.Certificate.SharedKeys.v24467, maskMove341), (EN.Certificate.SharedKeys.v27456,
       maskMove920)]⟩,
     ⟨(blockIndex 61), (blockIndex 130), mark61, mark130, template297, [
       (EN.Certificate.SharedKeys.v24463, maskMove341), (EN.Certificate.SharedKeys.v27450,
       maskMove920)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), mark61, mark131, template297, [
       (EN.Certificate.SharedKeys.v24468, maskMove340), (EN.Certificate.SharedKeys.v27446,
       maskMove920)]⟩,
     ⟨(blockIndex 61), (blockIndex 132), mark61, mark132, template297, [
       (EN.Certificate.SharedKeys.v24470, maskMove341), (EN.Certificate.SharedKeys.v27460,
       maskMove921)]⟩,
     ⟨(blockIndex 61), (blockIndex 133), mark61, mark133, template298, [
       (EN.Certificate.SharedKeys.v24693, maskMove346), (EN.Certificate.SharedKeys.v27499,
       maskMove924)]⟩,
     ⟨(blockIndex 61), (blockIndex 134), mark61, mark134, template298, [
       (EN.Certificate.SharedKeys.v24687, maskMove346), (EN.Certificate.SharedKeys.v27503,
       maskMove924)]⟩,
     ⟨(blockIndex 61), (blockIndex 135), mark61, mark135, template298, [
       (EN.Certificate.SharedKeys.v24680, maskMove346), (EN.Certificate.SharedKeys.v27473,
       maskMove924)]⟩,
     ⟨(blockIndex 61), (blockIndex 136), mark61, mark136, template298, [
       (EN.Certificate.SharedKeys.v24705, maskMove346), (EN.Certificate.SharedKeys.v27509,
       maskMove924)]⟩,
     ⟨(blockIndex 61), (blockIndex 137), mark61, mark137, template298, [
       (EN.Certificate.SharedKeys.v24698, maskMove346), (EN.Certificate.SharedKeys.v27506,
       maskMove924)]⟩,
     ⟨(blockIndex 61), (blockIndex 138), mark61, mark138, template298, [
       (EN.Certificate.SharedKeys.v24702, maskMove346), (EN.Certificate.SharedKeys.v27481,
       maskMove924)]⟩,
     ⟨(blockIndex 61), (blockIndex 139), mark61, mark139, template298, [
       (EN.Certificate.SharedKeys.v24707, maskMove346), (EN.Certificate.SharedKeys.v27494,
       maskMove924)]⟩,
     ⟨(blockIndex 61), (blockIndex 140), mark61, mark140, template299, [
       (EN.Certificate.SharedKeys.v18931, maskMove352), (EN.Certificate.SharedKeys.v27450,
       maskMove930)]⟩,
     ⟨(blockIndex 61), (blockIndex 141), mark61, mark141, template299, [
       (EN.Certificate.SharedKeys.v18935, maskMove352), (EN.Certificate.SharedKeys.v27459,
       maskMove930)]⟩,
     ⟨(blockIndex 61), (blockIndex 142), mark61, mark142, template299, [
       (EN.Certificate.SharedKeys.v18934, maskMove352), (EN.Certificate.SharedKeys.v27456,
       maskMove930)]⟩,
     ⟨(blockIndex 61), (blockIndex 143), mark61, mark143, template299, [
       (EN.Certificate.SharedKeys.v18923, maskMove352), (EN.Certificate.SharedKeys.v27458,
       maskMove930)]⟩,
     ⟨(blockIndex 61), (blockIndex 144), mark61, mark144, template299, [
       (EN.Certificate.SharedKeys.v18931, maskMove353), (EN.Certificate.SharedKeys.v27446,
       maskMove930)]⟩,
     ⟨(blockIndex 61), (blockIndex 145), mark61, mark145, template299, [
       (EN.Certificate.SharedKeys.v18935, maskMove353), (EN.Certificate.SharedKeys.v27455,
       maskMove929)]⟩,
     ⟨(blockIndex 61), (blockIndex 146), mark61, mark146, template300, [
       (EN.Certificate.SharedKeys.v22667, maskMove356), (EN.Certificate.SharedKeys.v27551,
       maskMove935)]⟩,
     ⟨(blockIndex 61), (blockIndex 147), mark61, mark147, template300, [
       (EN.Certificate.SharedKeys.v22673, maskMove356), (EN.Certificate.SharedKeys.v27553,
       maskMove935)]⟩,
     ⟨(blockIndex 61), (blockIndex 148), mark61, mark148, template300, [
       (EN.Certificate.SharedKeys.v22672, maskMove356), (EN.Certificate.SharedKeys.v27518,
       maskMove935)]⟩,
     ⟨(blockIndex 61), (blockIndex 149), mark61, mark149, template300, [
       (EN.Certificate.SharedKeys.v22671, maskMove356), (EN.Certificate.SharedKeys.v27554,
       maskMove935)]⟩,
     ⟨(blockIndex 61), (blockIndex 150), mark61, mark150, template300, [
       (EN.Certificate.SharedKeys.v22657, maskMove356), (EN.Certificate.SharedKeys.v27544,
       maskMove935)]⟩,
     ⟨(blockIndex 61), (blockIndex 151), mark61, mark151, template300, [
       (EN.Certificate.SharedKeys.v22667, maskMove357), (EN.Certificate.SharedKeys.v27526,
       maskMove935)]⟩,
     ⟨(blockIndex 61), (blockIndex 152), mark61, mark152, template300, [
       (EN.Certificate.SharedKeys.v22673, maskMove357), (EN.Certificate.SharedKeys.v27533,
       maskMove935)]⟩,
     ⟨(blockIndex 61), (blockIndex 153), mark61, mark153, template301, [
       (EN.Certificate.SharedKeys.v25974, maskMove371), (EN.Certificate.SharedKeys.v27630,
       maskMove947)]⟩,
     ⟨(blockIndex 61), (blockIndex 154), mark61, mark154, template301, [
       (EN.Certificate.SharedKeys.v25980, maskMove371), (EN.Certificate.SharedKeys.v27633,
       maskMove947)]⟩] (by checked_rfl)

end Representatives6528

namespace Representatives6560


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 155), mark61, mark155, template301, [
      (EN.Certificate.SharedKeys.v25978, maskMove371), (EN.Certificate.SharedKeys.v27634,
      maskMove947)]⟩,
     ⟨(blockIndex 61), (blockIndex 156), mark61, mark156, template301, [
       (EN.Certificate.SharedKeys.v25962, maskMove371), (EN.Certificate.SharedKeys.v27630,
       maskMove948)]⟩,
     ⟨(blockIndex 61), (blockIndex 157), mark61, mark157, template301, [
       (EN.Certificate.SharedKeys.v25979, maskMove371), (EN.Certificate.SharedKeys.v27618,
       maskMove947)]⟩,
     ⟨(blockIndex 61), (blockIndex 158), mark61, mark158, template301, [
       (EN.Certificate.SharedKeys.v25971, maskMove371), (EN.Certificate.SharedKeys.v27618,
       maskMove948)]⟩,
     ⟨(blockIndex 61), (blockIndex 159), mark61, mark159, template301, [
       (EN.Certificate.SharedKeys.v25976, maskMove370), (EN.Certificate.SharedKeys.v27625,
       maskMove948)]⟩,
     ⟨(blockIndex 61), (blockIndex 160), mark61, mark160, template302, [
       (EN.Certificate.SharedKeys.v26538, maskMove373), (EN.Certificate.SharedKeys.v27679,
       maskMove950)]⟩,
     ⟨(blockIndex 61), (blockIndex 161), mark61, mark161, template302, [
       (EN.Certificate.SharedKeys.v26540, maskMove373), (EN.Certificate.SharedKeys.v27683,
       maskMove950)]⟩,
     ⟨(blockIndex 61), (blockIndex 162), mark61, mark162, template302, [
       (EN.Certificate.SharedKeys.v26520, maskMove373), (EN.Certificate.SharedKeys.v27644,
       maskMove950)]⟩,
     ⟨(blockIndex 61), (blockIndex 163), mark61, mark163, template302, [
       (EN.Certificate.SharedKeys.v26541, maskMove373), (EN.Certificate.SharedKeys.v27689,
       maskMove950)]⟩,
     ⟨(blockIndex 61), (blockIndex 164), mark61, mark164, template302, [
       (EN.Certificate.SharedKeys.v26505, maskMove373), (EN.Certificate.SharedKeys.v27686,
       maskMove950)]⟩,
     ⟨(blockIndex 61), (blockIndex 165), mark61, mark165, template302, [
       (EN.Certificate.SharedKeys.v26531, maskMove373), (EN.Certificate.SharedKeys.v27653,
       maskMove950)]⟩,
     ⟨(blockIndex 61), (blockIndex 166), mark61, mark166, template302, [
       (EN.Certificate.SharedKeys.v26526, maskMove373), (EN.Certificate.SharedKeys.v27661,
       maskMove950)]⟩,
     ⟨(blockIndex 61), (blockIndex 167), mark61, mark167, template302, [
       (EN.Certificate.SharedKeys.v26535, maskMove373), (EN.Certificate.SharedKeys.v27674,
       maskMove950)]⟩,
     ⟨(blockIndex 61), (blockIndex 168), mark61, mark168, template303, [
       (EN.Certificate.SharedKeys.v18211, maskMove490), (EN.Certificate.SharedKeys.v27416,
       maskMove1063)]⟩,
     ⟨(blockIndex 61), (blockIndex 169), mark61, mark169, template303, [
       (EN.Certificate.SharedKeys.v18213, maskMove489), (EN.Certificate.SharedKeys.v27418,
       maskMove1063)]⟩,
     ⟨(blockIndex 61), (blockIndex 170), mark61, mark170, template303, [
       (EN.Certificate.SharedKeys.v18214, maskMove490), (EN.Certificate.SharedKeys.v27417,
       maskMove1063)]⟩,
     ⟨(blockIndex 61), (blockIndex 171), mark61, mark171, template303, [
       (EN.Certificate.SharedKeys.v18206, maskMove489), (EN.Certificate.SharedKeys.v27408,
       maskMove1063)]⟩,
     ⟨(blockIndex 61), (blockIndex 172), mark61, mark172, template303, [
       (EN.Certificate.SharedKeys.v18204, maskMove490), (EN.Certificate.SharedKeys.v27402,
       maskMove1063)]⟩,
     ⟨(blockIndex 61), (blockIndex 173), mark61, mark173, template303, [
       (EN.Certificate.SharedKeys.v18215, maskMove490), (EN.Certificate.SharedKeys.v27409,
       maskMove1062)]⟩,
     ⟨(blockIndex 61), (blockIndex 174), mark61, mark174, template304, [
       (EN.Certificate.SharedKeys.v22167, maskMove495), (EN.Certificate.SharedKeys.v27439,
       maskMove1065)]⟩,
     ⟨(blockIndex 61), (blockIndex 175), mark61, mark175, template304, [
       (EN.Certificate.SharedKeys.v22173, maskMove495), (EN.Certificate.SharedKeys.v27442,
       maskMove1065)]⟩,
     ⟨(blockIndex 61), (blockIndex 176), mark61, mark176, template304, [
       (EN.Certificate.SharedKeys.v22172, maskMove495), (EN.Certificate.SharedKeys.v27427,
       maskMove1065)]⟩,
     ⟨(blockIndex 61), (blockIndex 177), mark61, mark177, template304, [
       (EN.Certificate.SharedKeys.v22171, maskMove495), (EN.Certificate.SharedKeys.v27443,
       maskMove1065)]⟩,
     ⟨(blockIndex 61), (blockIndex 178), mark61, mark178, template304, [
       (EN.Certificate.SharedKeys.v22156, maskMove495), (EN.Certificate.SharedKeys.v27439,
       maskMove1066)]⟩,
     ⟨(blockIndex 61), (blockIndex 179), mark61, mark179, template304, [
       (EN.Certificate.SharedKeys.v22149, maskMove495), (EN.Certificate.SharedKeys.v27427,
       maskMove1066)]⟩,
     ⟨(blockIndex 61), (blockIndex 180), mark61, mark180, template304, [
       (EN.Certificate.SharedKeys.v22174, maskMove495), (EN.Certificate.SharedKeys.v27434,
       maskMove1066)]⟩,
     ⟨(blockIndex 61), (blockIndex 181), mark61, mark181, template305, [
       (EN.Certificate.SharedKeys.v25636, maskMove504), (EN.Certificate.SharedKeys.v27544,
       maskMove1077)]⟩,
     ⟨(blockIndex 61), (blockIndex 182), mark61, mark182, template305, [
       (EN.Certificate.SharedKeys.v25635, maskMove503), (EN.Certificate.SharedKeys.v27548,
       maskMove1077)]⟩,
     ⟨(blockIndex 61), (blockIndex 183), mark61, mark183, template305, [
       (EN.Certificate.SharedKeys.v25639, maskMove503), (EN.Certificate.SharedKeys.v27554,
       maskMove1077)]⟩,
     ⟨(blockIndex 61), (blockIndex 184), mark61, mark184, template305, [
       (EN.Certificate.SharedKeys.v25626, maskMove503), (EN.Certificate.SharedKeys.v27551,
       maskMove1077)]⟩,
     ⟨(blockIndex 61), (blockIndex 185), mark61, mark185, template305, [
       (EN.Certificate.SharedKeys.v25638, maskMove503), (EN.Certificate.SharedKeys.v27526,
       maskMove1077)]⟩,
     ⟨(blockIndex 61), (blockIndex 186), mark61, mark186, template305, [
       (EN.Certificate.SharedKeys.v25627, maskMove504), (EN.Certificate.SharedKeys.v27518,
       maskMove1077)]⟩] (by checked_rfl)

end Representatives6560

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6592


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 187), mark61, mark187, template305, [
      (EN.Certificate.SharedKeys.v25640, maskMove503), (EN.Certificate.SharedKeys.v27539,
      maskMove1077)]⟩,
     ⟨(blockIndex 61), (blockIndex 188), mark61, mark188, template306, [
       (EN.Certificate.SharedKeys.v25772, maskMove511), (EN.Certificate.SharedKeys.v27599,
       maskMove1079)]⟩,
     ⟨(blockIndex 61), (blockIndex 189), mark61, mark189, template306, [
       (EN.Certificate.SharedKeys.v25776, maskMove511), (EN.Certificate.SharedKeys.v27603,
       maskMove1079)]⟩,
     ⟨(blockIndex 61), (blockIndex 190), mark61, mark190, template306, [
       (EN.Certificate.SharedKeys.v25767, maskMove511), (EN.Certificate.SharedKeys.v27564,
       maskMove1079)]⟩,
     ⟨(blockIndex 61), (blockIndex 191), mark61, mark191, template306, [
       (EN.Certificate.SharedKeys.v25782, maskMove511), (EN.Certificate.SharedKeys.v27609,
       maskMove1079)]⟩,
     ⟨(blockIndex 61), (blockIndex 192), mark61, mark192, template306, [
       (EN.Certificate.SharedKeys.v25754, maskMove511), (EN.Certificate.SharedKeys.v27606,
       maskMove1079)]⟩,
     ⟨(blockIndex 61), (blockIndex 193), mark61, mark193, template306, [
       (EN.Certificate.SharedKeys.v25779, maskMove511), (EN.Certificate.SharedKeys.v27581,
       maskMove1079)]⟩,
     ⟨(blockIndex 61), (blockIndex 194), mark61, mark194, template306, [
       (EN.Certificate.SharedKeys.v25746, maskMove511), (EN.Certificate.SharedKeys.v27573,
       maskMove1079)]⟩,
     ⟨(blockIndex 61), (blockIndex 195), mark61, mark195, template306, [
       (EN.Certificate.SharedKeys.v25781, maskMove511), (EN.Certificate.SharedKeys.v27594,
       maskMove1079)]⟩,
     ⟨(blockIndex 61), (blockIndex 196), mark61, mark196, template307, [
       (EN.Certificate.SharedKeys.v19044, maskMove556), (EN.Certificate.SharedKeys.v27506,
       maskMove1117)]⟩,
     ⟨(blockIndex 61), (blockIndex 197), mark61, mark197, template307, [
       (EN.Certificate.SharedKeys.v19049, maskMove556), (EN.Certificate.SharedKeys.v27508,
       maskMove1117)]⟩,
     ⟨(blockIndex 61), (blockIndex 198), mark61, mark198, template307, [
       (EN.Certificate.SharedKeys.v19047, maskMove556), (EN.Certificate.SharedKeys.v27509,
       maskMove1117)]⟩,
     ⟨(blockIndex 61), (blockIndex 199), mark61, mark199, template307, [
       (EN.Certificate.SharedKeys.v19029, maskMove556), (EN.Certificate.SharedKeys.v27499,
       maskMove1117)]⟩,
     ⟨(blockIndex 61), (blockIndex 200), mark61, mark200, template307, [
       (EN.Certificate.SharedKeys.v19040, maskMove556), (EN.Certificate.SharedKeys.v27481,
       maskMove1117)]⟩,
     ⟨(blockIndex 61), (blockIndex 201), mark61, mark201, template307, [
       (EN.Certificate.SharedKeys.v19022, maskMove556), (EN.Certificate.SharedKeys.v27473,
       maskMove1117)]⟩,
     ⟨(blockIndex 61), (blockIndex 202), mark61, mark202, template307, [
       (EN.Certificate.SharedKeys.v19048, maskMove556), (EN.Certificate.SharedKeys.v27488,
       maskMove1117)]⟩,
     ⟨(blockIndex 61), (blockIndex 203), mark61, mark203, template308, [
       (EN.Certificate.SharedKeys.v22740, maskMove559), (EN.Certificate.SharedKeys.v27606,
       maskMove1119)]⟩,
     ⟨(blockIndex 61), (blockIndex 204), mark61, mark204, template308, [
       (EN.Certificate.SharedKeys.v22747, maskMove559), (EN.Certificate.SharedKeys.v27608,
       maskMove1119)]⟩,
     ⟨(blockIndex 61), (blockIndex 205), mark61, mark205, template308, [
       (EN.Certificate.SharedKeys.v22745, maskMove559), (EN.Certificate.SharedKeys.v27573,
       maskMove1119)]⟩,
     ⟨(blockIndex 61), (blockIndex 206), mark61, mark206, template308, [
       (EN.Certificate.SharedKeys.v22744, maskMove559), (EN.Certificate.SharedKeys.v27609,
       maskMove1119)]⟩,
     ⟨(blockIndex 61), (blockIndex 207), mark61, mark207, template308, [
       (EN.Certificate.SharedKeys.v22722, maskMove559), (EN.Certificate.SharedKeys.v27599,
       maskMove1119)]⟩,
     ⟨(blockIndex 61), (blockIndex 208), mark61, mark208, template308, [
       (EN.Certificate.SharedKeys.v22735, maskMove559), (EN.Certificate.SharedKeys.v27581,
       maskMove1119)]⟩,
     ⟨(blockIndex 61), (blockIndex 209), mark61, mark209, template308, [
       (EN.Certificate.SharedKeys.v22714, maskMove559), (EN.Certificate.SharedKeys.v27564,
       maskMove1119)]⟩,
     ⟨(blockIndex 61), (blockIndex 210), mark61, mark210, template308, [
       (EN.Certificate.SharedKeys.v22746, maskMove559), (EN.Certificate.SharedKeys.v27588,
       maskMove1119)]⟩,
     ⟨(blockIndex 61), (blockIndex 211), mark61, mark211, template309, [
       (EN.Certificate.SharedKeys.v26022, maskMove568), (EN.Certificate.SharedKeys.v27686,
       maskMove1127)]⟩,
     ⟨(blockIndex 61), (blockIndex 212), mark61, mark212, template309, [
       (EN.Certificate.SharedKeys.v26025, maskMove568), (EN.Certificate.SharedKeys.v27688,
       maskMove1127)]⟩,
     ⟨(blockIndex 61), (blockIndex 213), mark61, mark213, template309, [
       (EN.Certificate.SharedKeys.v26024, maskMove568), (EN.Certificate.SharedKeys.v27689,
       maskMove1127)]⟩,
     ⟨(blockIndex 61), (blockIndex 214), mark61, mark214, template309, [
       (EN.Certificate.SharedKeys.v25997, maskMove568), (EN.Certificate.SharedKeys.v27679,
       maskMove1127)]⟩,
     ⟨(blockIndex 61), (blockIndex 215), mark61, mark215, template309, [
       (EN.Certificate.SharedKeys.v26019, maskMove568), (EN.Certificate.SharedKeys.v27661,
       maskMove1127)]⟩,
     ⟨(blockIndex 61), (blockIndex 216), mark61, mark216, template309, [
       (EN.Certificate.SharedKeys.v26010, maskMove568), (EN.Certificate.SharedKeys.v27653,
       maskMove1127)]⟩,
     ⟨(blockIndex 61), (blockIndex 217), mark61, mark217, template309, [
       (EN.Certificate.SharedKeys.v25989, maskMove568), (EN.Certificate.SharedKeys.v27644,
       maskMove1127)]⟩,
     ⟨(blockIndex 61), (blockIndex 218), mark61, mark218, template309, [
       (EN.Certificate.SharedKeys.v26015, maskMove568), (EN.Certificate.SharedKeys.v27668,
       maskMove1127)]⟩] (by checked_rfl)

end Representatives6592

namespace Representatives6624


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 219), mark61, mark219, template310, [
      (EN.Certificate.SharedKeys.v26593, maskMove570), (EN.Certificate.SharedKeys.v27721,
      maskMove1130)]⟩,
     ⟨(blockIndex 61), (blockIndex 220), mark61, mark220, template310, [
       (EN.Certificate.SharedKeys.v26595, maskMove570), (EN.Certificate.SharedKeys.v27724,
       maskMove1130)]⟩,
     ⟨(blockIndex 61), (blockIndex 221), mark61, mark221, template310, [
       (EN.Certificate.SharedKeys.v26575, maskMove570), (EN.Certificate.SharedKeys.v27700,
       maskMove1130)]⟩,
     ⟨(blockIndex 61), (blockIndex 222), mark61, mark222, template310, [
       (EN.Certificate.SharedKeys.v26596, maskMove570), (EN.Certificate.SharedKeys.v27725,
       maskMove1130)]⟩,
     ⟨(blockIndex 61), (blockIndex 223), mark61, mark223, template310, [
       (EN.Certificate.SharedKeys.v26560, maskMove570), (EN.Certificate.SharedKeys.v27721,
       maskMove1131)]⟩,
     ⟨(blockIndex 61), (blockIndex 224), mark61, mark224, template310, [
       (EN.Certificate.SharedKeys.v26586, maskMove570), (EN.Certificate.SharedKeys.v27709,
       maskMove1130)]⟩,
     ⟨(blockIndex 61), (blockIndex 225), mark61, mark225, template310, [
       (EN.Certificate.SharedKeys.v26581, maskMove570), (EN.Certificate.SharedKeys.v27709,
       maskMove1131)]⟩,
     ⟨(blockIndex 61), (blockIndex 226), mark61, mark226, template310, [
       (EN.Certificate.SharedKeys.v26551, maskMove570), (EN.Certificate.SharedKeys.v27700,
       maskMove1131)]⟩,
     ⟨(blockIndex 61), (blockIndex 227), mark61, mark227, template310, [
       (EN.Certificate.SharedKeys.v26590, maskMove570), (EN.Certificate.SharedKeys.v27716,
       maskMove1131)]⟩,
     ⟨(blockIndex 62), (blockIndex 62), mark62, mark62, template259, [
       (EN.Certificate.SharedKeys.v01075, maskMove1)]⟩,
     ⟨(blockIndex 62), (blockIndex 63), mark62, mark63, template260, [
       (EN.Certificate.SharedKeys.v04942, maskMove19)]⟩,
     ⟨(blockIndex 62), (blockIndex 64), mark62, mark64, template260, [
       (EN.Certificate.SharedKeys.v04949, maskMove19)]⟩,
     ⟨(blockIndex 62), (blockIndex 65), mark62, mark65, template261, [
       (EN.Certificate.SharedKeys.v05433, maskMove21)]⟩,
     ⟨(blockIndex 62), (blockIndex 66), mark62, mark66, template261, [
       (EN.Certificate.SharedKeys.v05457, maskMove20)]⟩,
     ⟨(blockIndex 62), (blockIndex 67), mark62, mark67, template261, [
       (EN.Certificate.SharedKeys.v05432, maskMove20)]⟩,
     ⟨(blockIndex 62), (blockIndex 68), mark62, mark68, template261, [
       (EN.Certificate.SharedKeys.v05475, maskMove20)]⟩,
     ⟨(blockIndex 62), (blockIndex 69), mark62, mark69, template261, [
       (EN.Certificate.SharedKeys.v05469, maskMove20)]⟩,
     ⟨(blockIndex 62), (blockIndex 70), mark62, mark70, template261, [
       (EN.Certificate.SharedKeys.v05476, maskMove21)]⟩,
     ⟨(blockIndex 62), (blockIndex 71), mark62, mark71, template262, [
       (EN.Certificate.SharedKeys.v05984, maskMove22)]⟩,
     ⟨(blockIndex 62), (blockIndex 72), mark62, mark72, template262, [
       (EN.Certificate.SharedKeys.v06009, maskMove22)]⟩,
     ⟨(blockIndex 62), (blockIndex 73), mark62, mark73, template262, [
       (EN.Certificate.SharedKeys.v06041, maskMove22)]⟩,
     ⟨(blockIndex 62), (blockIndex 74), mark62, mark74, template262, [
       (EN.Certificate.SharedKeys.v06028, maskMove22)]⟩,
     ⟨(blockIndex 62), (blockIndex 75), mark62, mark75, template262, [
       (EN.Certificate.SharedKeys.v06034, maskMove23)]⟩,
     ⟨(blockIndex 62), (blockIndex 76), mark62, mark76, template262, [
       (EN.Certificate.SharedKeys.v06048, maskMove22)]⟩,
     ⟨(blockIndex 62), (blockIndex 77), mark62, mark77, template263, [
       (EN.Certificate.SharedKeys.v06280, maskMove24)]⟩,
     ⟨(blockIndex 62), (blockIndex 78), mark62, mark78, template263, [
       (EN.Certificate.SharedKeys.v06315, maskMove24)]⟩,
     ⟨(blockIndex 62), (blockIndex 79), mark62, mark79, template263, [
       (EN.Certificate.SharedKeys.v06238, maskMove24)]⟩,
     ⟨(blockIndex 62), (blockIndex 80), mark62, mark80, template263, [
       (EN.Certificate.SharedKeys.v06371, maskMove24)]⟩,
     ⟨(blockIndex 62), (blockIndex 81), mark62, mark81, template263, [
       (EN.Certificate.SharedKeys.v06364, maskMove24)]⟩,
     ⟨(blockIndex 62), (blockIndex 82), mark62, mark82, template263, [
       (EN.Certificate.SharedKeys.v06343, maskMove24)]⟩,
     ⟨(blockIndex 62), (blockIndex 83), mark62, mark83, template263, [
       (EN.Certificate.SharedKeys.v06378, maskMove24)]⟩,
     ⟨(blockIndex 62), (blockIndex 84), mark62, mark84, template264, [
       (EN.Certificate.SharedKeys.v07029, maskMove25)]⟩] (by checked_rfl)

end Representatives6624

end EN.Certificate.ReplayFlagActions.Block325
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6656


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 85), mark62, mark85, template264, [
      (EN.Certificate.SharedKeys.v07089, maskMove25)]⟩,
     ⟨(blockIndex 62), (blockIndex 86), mark62, mark86, template264, [
       (EN.Certificate.SharedKeys.v07055, maskMove25)]⟩,
     ⟨(blockIndex 62), (blockIndex 87), mark62, mark87, template264, [
       (EN.Certificate.SharedKeys.v07076, maskMove25)]⟩,
     ⟨(blockIndex 62), (blockIndex 88), mark62, mark88, template264, [
       (EN.Certificate.SharedKeys.v07062, maskMove26)]⟩,
     ⟨(blockIndex 62), (blockIndex 89), mark62, mark89, template264, [
       (EN.Certificate.SharedKeys.v07082, maskMove25)]⟩,
     ⟨(blockIndex 62), (blockIndex 90), mark62, mark90, template265, [
       (EN.Certificate.SharedKeys.v08271, maskMove28)]⟩,
     ⟨(blockIndex 62), (blockIndex 91), mark62, mark91, template265, [
       (EN.Certificate.SharedKeys.v08293, maskMove27)]⟩,
     ⟨(blockIndex 62), (blockIndex 92), mark62, mark92, template265, [
       (EN.Certificate.SharedKeys.v08269, maskMove27)]⟩,
     ⟨(blockIndex 62), (blockIndex 93), mark62, mark93, template265, [
       (EN.Certificate.SharedKeys.v08329, maskMove28)]⟩,
     ⟨(blockIndex 62), (blockIndex 94), mark62, mark94, template265, [
       (EN.Certificate.SharedKeys.v08334, maskMove27)]⟩,
     ⟨(blockIndex 62), (blockIndex 95), mark62, mark95, template265, [
       (EN.Certificate.SharedKeys.v08310, maskMove27)]⟩,
     ⟨(blockIndex 62), (blockIndex 96), mark62, mark96, template265, [
       (EN.Certificate.SharedKeys.v08327, maskMove27)]⟩,
     ⟨(blockIndex 62), (blockIndex 97), mark62, mark97, template266, [
       (EN.Certificate.SharedKeys.v08565, maskMove29)]⟩,
     ⟨(blockIndex 62), (blockIndex 98), mark62, mark98, template266, [
       (EN.Certificate.SharedKeys.v08591, maskMove29)]⟩,
     ⟨(blockIndex 62), (blockIndex 99), mark62, mark99, template266, [
       (EN.Certificate.SharedKeys.v08625, maskMove29)]⟩,
     ⟨(blockIndex 62), (blockIndex 100), mark62, mark100, template266, [
       (EN.Certificate.SharedKeys.v08645, maskMove29)]⟩,
     ⟨(blockIndex 62), (blockIndex 101), mark62, mark101, template266, [
       (EN.Certificate.SharedKeys.v08611, maskMove29)]⟩,
     ⟨(blockIndex 62), (blockIndex 102), mark62, mark102, template266, [
       (EN.Certificate.SharedKeys.v08638, maskMove30)]⟩,
     ⟨(blockIndex 62), (blockIndex 103), mark62, mark103, template266, [
       (EN.Certificate.SharedKeys.v08652, maskMove29)]⟩,
     ⟨(blockIndex 62), (blockIndex 104), mark62, mark104, template267, [
       (EN.Certificate.SharedKeys.v08756, maskMove31)]⟩,
     ⟨(blockIndex 62), (blockIndex 105), mark62, mark105, template267, [
       (EN.Certificate.SharedKeys.v08798, maskMove31)]⟩,
     ⟨(blockIndex 62), (blockIndex 106), mark62, mark106, template267, [
       (EN.Certificate.SharedKeys.v08707, maskMove31)]⟩,
     ⟨(blockIndex 62), (blockIndex 107), mark62, mark107, template267, [
       (EN.Certificate.SharedKeys.v08896, maskMove31)]⟩,
     ⟨(blockIndex 62), (blockIndex 108), mark62, mark108, template267, [
       (EN.Certificate.SharedKeys.v08903, maskMove31)]⟩,
     ⟨(blockIndex 62), (blockIndex 109), mark62, mark109, template267, [
       (EN.Certificate.SharedKeys.v08833, maskMove31)]⟩,
     ⟨(blockIndex 62), (blockIndex 110), mark62, mark110, template267, [
       (EN.Certificate.SharedKeys.v08861, maskMove31)]⟩,
     ⟨(blockIndex 62), (blockIndex 111), mark62, mark111, template267, [
       (EN.Certificate.SharedKeys.v08882, maskMove31)]⟩,
     ⟨(blockIndex 62), (blockIndex 114), mark62, mark114, template268, [
       (EN.Certificate.SharedKeys.v01097, maskMove1)]⟩,
     ⟨(blockIndex 62), (blockIndex 115), mark62, mark115, template269, [
       (EN.Certificate.SharedKeys.v04956, maskMove33)]⟩,
     ⟨(blockIndex 62), (blockIndex 120), mark62, mark120, template269, [
       (EN.Certificate.SharedKeys.v04976, maskMove32)]⟩,
     ⟨(blockIndex 62), (blockIndex 121), mark62, mark121, template270, [
       (EN.Certificate.SharedKeys.v06013, maskMove34)]⟩,
     ⟨(blockIndex 62), (blockIndex 122), mark62, mark122, template270, [
       (EN.Certificate.SharedKeys.v06006, maskMove34)]⟩] (by checked_rfl)

end Representatives6656

namespace Representatives6688


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 123), mark62, mark123, template270, [
      (EN.Certificate.SharedKeys.v06006, maskMove35)]⟩,
     ⟨(blockIndex 62), (blockIndex 124), mark62, mark124, template270, [
       (EN.Certificate.SharedKeys.v05975, maskMove34)]⟩,
     ⟨(blockIndex 62), (blockIndex 125), mark62, mark125, template270, [
       (EN.Certificate.SharedKeys.v06000, maskMove34)]⟩,
     ⟨(blockIndex 62), (blockIndex 126), mark62, mark126, template270, [
       (EN.Certificate.SharedKeys.v06019, maskMove34)]⟩,
     ⟨(blockIndex 62), (blockIndex 127), mark62, mark127, template271, [
       (EN.Certificate.SharedKeys.v05460, maskMove36)]⟩,
     ⟨(blockIndex 62), (blockIndex 128), mark62, mark128, template271, [
       (EN.Certificate.SharedKeys.v05455, maskMove36)]⟩,
     ⟨(blockIndex 62), (blockIndex 129), mark62, mark129, template271, [
       (EN.Certificate.SharedKeys.v05422, maskMove37)]⟩,
     ⟨(blockIndex 62), (blockIndex 130), mark62, mark130, template271, [
       (EN.Certificate.SharedKeys.v05450, maskMove36)]⟩,
     ⟨(blockIndex 62), (blockIndex 131), mark62, mark131, template271, [
       (EN.Certificate.SharedKeys.v05422, maskMove36)]⟩,
     ⟨(blockIndex 62), (blockIndex 132), mark62, mark132, template271, [
       (EN.Certificate.SharedKeys.v05460, maskMove37)]⟩,
     ⟨(blockIndex 62), (blockIndex 133), mark62, mark133, template272, [
       (EN.Certificate.SharedKeys.v06320, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 134), mark62, mark134, template272, [
       (EN.Certificate.SharedKeys.v06313, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 135), mark62, mark135, template272, [
       (EN.Certificate.SharedKeys.v06306, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 136), mark62, mark136, template272, [
       (EN.Certificate.SharedKeys.v06264, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 137), mark62, mark137, template272, [
       (EN.Certificate.SharedKeys.v06299, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 138), mark62, mark138, template272, [
       (EN.Certificate.SharedKeys.v06222, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 139), mark62, mark139, template272, [
       (EN.Certificate.SharedKeys.v06327, maskMove38)]⟩,
     ⟨(blockIndex 62), (blockIndex 140), mark62, mark140, template273, [
       (EN.Certificate.SharedKeys.v07067, maskMove39)]⟩,
     ⟨(blockIndex 62), (blockIndex 141), mark62, mark141, template273, [
       (EN.Certificate.SharedKeys.v07087, maskMove39)]⟩,
     ⟨(blockIndex 62), (blockIndex 142), mark62, mark142, template273, [
       (EN.Certificate.SharedKeys.v07033, maskMove39)]⟩,
     ⟨(blockIndex 62), (blockIndex 143), mark62, mark143, template273, [
       (EN.Certificate.SharedKeys.v07093, maskMove39)]⟩,
     ⟨(blockIndex 62), (blockIndex 144), mark62, mark144, template273, [
       (EN.Certificate.SharedKeys.v07067, maskMove40)]⟩,
     ⟨(blockIndex 62), (blockIndex 145), mark62, mark145, template273, [
       (EN.Certificate.SharedKeys.v07087, maskMove40)]⟩,
     ⟨(blockIndex 62), (blockIndex 146), mark62, mark146, template274, [
       (EN.Certificate.SharedKeys.v08583, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 147), mark62, mark147, template274, [
       (EN.Certificate.SharedKeys.v08590, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 148), mark62, mark148, template274, [
       (EN.Certificate.SharedKeys.v08577, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 149), mark62, mark149, template274, [
       (EN.Certificate.SharedKeys.v08545, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 150), mark62, mark150, template274, [
       (EN.Certificate.SharedKeys.v08571, maskMove41)]⟩,
     ⟨(blockIndex 62), (blockIndex 151), mark62, mark151, template274, [
       (EN.Certificate.SharedKeys.v08583, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 152), mark62, mark152, template274, [
       (EN.Certificate.SharedKeys.v08590, maskMove42)]⟩,
     ⟨(blockIndex 62), (blockIndex 153), mark62, mark153, template275, [
       (EN.Certificate.SharedKeys.v08285, maskMove44)]⟩,
     ⟨(blockIndex 62), (blockIndex 154), mark62, mark154, template275, [
       (EN.Certificate.SharedKeys.v08292, maskMove44)]⟩] (by checked_rfl)

end Representatives6688

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6720


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 155), mark62, mark155, template275, [
      (EN.Certificate.SharedKeys.v08240, maskMove44)]⟩,
     ⟨(blockIndex 62), (blockIndex 156), mark62, mark156, template275, [
       (EN.Certificate.SharedKeys.v08275, maskMove44)]⟩,
     ⟨(blockIndex 62), (blockIndex 157), mark62, mark157, template275, [
       (EN.Certificate.SharedKeys.v08240, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 158), mark62, mark158, template275, [
       (EN.Certificate.SharedKeys.v08280, maskMove44)]⟩,
     ⟨(blockIndex 62), (blockIndex 159), mark62, mark159, template275, [
       (EN.Certificate.SharedKeys.v08285, maskMove43)]⟩,
     ⟨(blockIndex 62), (blockIndex 160), mark62, mark160, template276, [
       (EN.Certificate.SharedKeys.v08790, maskMove45)]⟩,
     ⟨(blockIndex 62), (blockIndex 161), mark62, mark161, template276, [
       (EN.Certificate.SharedKeys.v08797, maskMove45)]⟩,
     ⟨(blockIndex 62), (blockIndex 162), mark62, mark162, template276, [
       (EN.Certificate.SharedKeys.v08769, maskMove45)]⟩,
     ⟨(blockIndex 62), (blockIndex 163), mark62, mark163, template276, [
       (EN.Certificate.SharedKeys.v08720, maskMove45)]⟩,
     ⟨(blockIndex 62), (blockIndex 164), mark62, mark164, template276, [
       (EN.Certificate.SharedKeys.v08762, maskMove45)]⟩,
     ⟨(blockIndex 62), (blockIndex 165), mark62, mark165, template276, [
       (EN.Certificate.SharedKeys.v08671, maskMove45)]⟩,
     ⟨(blockIndex 62), (blockIndex 166), mark62, mark166, template276, [
       (EN.Certificate.SharedKeys.v08776, maskMove45)]⟩,
     ⟨(blockIndex 62), (blockIndex 167), mark62, mark167, template276, [
       (EN.Certificate.SharedKeys.v08783, maskMove45)]⟩,
     ⟨(blockIndex 62), (blockIndex 168), mark62, mark168, template277, [
       (EN.Certificate.SharedKeys.v09506, maskMove48)]⟩,
     ⟨(blockIndex 62), (blockIndex 169), mark62, mark169, template277, [
       (EN.Certificate.SharedKeys.v09503, maskMove48)]⟩,
     ⟨(blockIndex 62), (blockIndex 170), mark62, mark170, template277, [
       (EN.Certificate.SharedKeys.v09497, maskMove50)]⟩,
     ⟨(blockIndex 62), (blockIndex 171), mark62, mark171, template277, [
       (EN.Certificate.SharedKeys.v09494, maskMove48)]⟩,
     ⟨(blockIndex 62), (blockIndex 172), mark62, mark172, template277, [
       (EN.Certificate.SharedKeys.v09500, maskMove52)]⟩,
     ⟨(blockIndex 62), (blockIndex 173), mark62, mark173, template277, [
       (EN.Certificate.SharedKeys.v09505, maskMove51)]⟩,
     ⟨(blockIndex 62), (blockIndex 174), mark62, mark174, template278, [
       (EN.Certificate.SharedKeys.v09563, maskMove58)]⟩,
     ⟨(blockIndex 62), (blockIndex 175), mark62, mark175, template278, [
       (EN.Certificate.SharedKeys.v09589, maskMove58)]⟩,
     ⟨(blockIndex 62), (blockIndex 176), mark62, mark176, template278, [
       (EN.Certificate.SharedKeys.v09530, maskMove58)]⟩,
     ⟨(blockIndex 62), (blockIndex 177), mark62, mark177, template278, [
       (EN.Certificate.SharedKeys.v09609, maskMove59)]⟩,
     ⟨(blockIndex 62), (blockIndex 178), mark62, mark178, template278, [
       (EN.Certificate.SharedKeys.v09603, maskMove58)]⟩,
     ⟨(blockIndex 62), (blockIndex 179), mark62, mark179, template278, [
       (EN.Certificate.SharedKeys.v09569, maskMove59)]⟩,
     ⟨(blockIndex 62), (blockIndex 180), mark62, mark180, template278, [
       (EN.Certificate.SharedKeys.v09595, maskMove59)]⟩,
     ⟨(blockIndex 62), (blockIndex 181), mark62, mark181, template279, [
       (EN.Certificate.SharedKeys.v09594, maskMove60)]⟩,
     ⟨(blockIndex 62), (blockIndex 182), mark62, mark182, template279, [
       (EN.Certificate.SharedKeys.v09587, maskMove60)]⟩,
     ⟨(blockIndex 62), (blockIndex 183), mark62, mark183, template279, [
       (EN.Certificate.SharedKeys.v09542, maskMove60)]⟩,
     ⟨(blockIndex 62), (blockIndex 184), mark62, mark184, template279, [
       (EN.Certificate.SharedKeys.v09575, maskMove60)]⟩,
     ⟨(blockIndex 62), (blockIndex 185), mark62, mark185, template279, [
       (EN.Certificate.SharedKeys.v09521, maskMove60)]⟩,
     ⟨(blockIndex 62), (blockIndex 186), mark62, mark186, template279, [
       (EN.Certificate.SharedKeys.v09582, maskMove60)]⟩] (by checked_rfl)

end Representatives6720

namespace Representatives6752


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 187), mark62, mark187, template279, [
      (EN.Certificate.SharedKeys.v09554, maskMove61)]⟩,
     ⟨(blockIndex 62), (blockIndex 188), mark62, mark188, template280, [
       (EN.Certificate.SharedKeys.v09727, maskMove62)]⟩,
     ⟨(blockIndex 62), (blockIndex 189), mark62, mark189, template280, [
       (EN.Certificate.SharedKeys.v09740, maskMove63)]⟩,
     ⟨(blockIndex 62), (blockIndex 190), mark62, mark190, template280, [
       (EN.Certificate.SharedKeys.v09661, maskMove62)]⟩,
     ⟨(blockIndex 62), (blockIndex 191), mark62, mark191, template280, [
       (EN.Certificate.SharedKeys.v09714, maskMove63)]⟩,
     ⟨(blockIndex 62), (blockIndex 192), mark62, mark192, template280, [
       (EN.Certificate.SharedKeys.v09733, maskMove63)]⟩,
     ⟨(blockIndex 62), (blockIndex 193), mark62, mark193, template280, [
       (EN.Certificate.SharedKeys.v09646, maskMove63)]⟩,
     ⟨(blockIndex 62), (blockIndex 194), mark62, mark194, template280, [
       (EN.Certificate.SharedKeys.v09701, maskMove62)]⟩,
     ⟨(blockIndex 62), (blockIndex 195), mark62, mark195, template280, [
       (EN.Certificate.SharedKeys.v09686, maskMove63)]⟩,
     ⟨(blockIndex 62), (blockIndex 196), mark62, mark196, template281, [
       (EN.Certificate.SharedKeys.v09779, maskMove66)]⟩,
     ⟨(blockIndex 62), (blockIndex 197), mark62, mark197, template281, [
       (EN.Certificate.SharedKeys.v09797, maskMove65)]⟩,
     ⟨(blockIndex 62), (blockIndex 198), mark62, mark198, template281, [
       (EN.Certificate.SharedKeys.v09789, maskMove67)]⟩,
     ⟨(blockIndex 62), (blockIndex 199), mark62, mark199, template281, [
       (EN.Certificate.SharedKeys.v09793, maskMove65)]⟩,
     ⟨(blockIndex 62), (blockIndex 200), mark62, mark200, template281, [
       (EN.Certificate.SharedKeys.v09755, maskMove65)]⟩,
     ⟨(blockIndex 62), (blockIndex 201), mark62, mark201, template281, [
       (EN.Certificate.SharedKeys.v09787, maskMove64)]⟩,
     ⟨(blockIndex 62), (blockIndex 202), mark62, mark202, template281, [
       (EN.Certificate.SharedKeys.v09775, maskMove65)]⟩,
     ⟨(blockIndex 62), (blockIndex 203), mark62, mark203, template282, [
       (EN.Certificate.SharedKeys.v10004, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 204), mark62, mark204, template282, [
       (EN.Certificate.SharedKeys.v10025, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 205), mark62, mark205, template282, [
       (EN.Certificate.SharedKeys.v09850, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 206), mark62, mark206, template282, [
       (EN.Certificate.SharedKeys.v10039, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 207), mark62, mark207, template282, [
       (EN.Certificate.SharedKeys.v10046, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 208), mark62, mark208, template282, [
       (EN.Certificate.SharedKeys.v09899, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 209), mark62, mark209, template282, [
       (EN.Certificate.SharedKeys.v09941, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 210), mark62, mark210, template282, [
       (EN.Certificate.SharedKeys.v09976, maskMove68)]⟩,
     ⟨(blockIndex 62), (blockIndex 211), mark62, mark211, template283, [
       (EN.Certificate.SharedKeys.v10017, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 212), mark62, mark212, template283, [
       (EN.Certificate.SharedKeys.v10024, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 213), mark62, mark213, template283, [
       (EN.Certificate.SharedKeys.v09989, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 214), mark62, mark214, template283, [
       (EN.Certificate.SharedKeys.v10010, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 215), mark62, mark215, template283, [
       (EN.Certificate.SharedKeys.v09835, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 216), mark62, mark216, template283, [
       (EN.Certificate.SharedKeys.v09884, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 217), mark62, mark217, template283, [
       (EN.Certificate.SharedKeys.v09961, maskMove69)]⟩,
     ⟨(blockIndex 62), (blockIndex 218), mark62, mark218, template283, [
       (EN.Certificate.SharedKeys.v09926, maskMove69)]⟩] (by checked_rfl)

end Representatives6752

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6784


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 62), (blockIndex 219), mark62, mark219, template284, [
      (EN.Certificate.SharedKeys.v10199, maskMove70)]⟩,
     ⟨(blockIndex 62), (blockIndex 220), mark62, mark220, template284, [
       (EN.Certificate.SharedKeys.v10212, maskMove71)]⟩,
     ⟨(blockIndex 62), (blockIndex 221), mark62, mark221, template284, [
       (EN.Certificate.SharedKeys.v10107, maskMove70)]⟩,
     ⟨(blockIndex 62), (blockIndex 222), mark62, mark222, template284, [
       (EN.Certificate.SharedKeys.v10186, maskMove71)]⟩,
     ⟨(blockIndex 62), (blockIndex 223), mark62, mark223, template284, [
       (EN.Certificate.SharedKeys.v10205, maskMove71)]⟩,
     ⟨(blockIndex 62), (blockIndex 224), mark62, mark224, template284, [
       (EN.Certificate.SharedKeys.v10092, maskMove71)]⟩,
     ⟨(blockIndex 62), (blockIndex 225), mark62, mark225, template284, [
       (EN.Certificate.SharedKeys.v10132, maskMove71)]⟩,
     ⟨(blockIndex 62), (blockIndex 226), mark62, mark226, template284, [
       (EN.Certificate.SharedKeys.v10173, maskMove70)]⟩,
     ⟨(blockIndex 62), (blockIndex 227), mark62, mark227, template284, [
       (EN.Certificate.SharedKeys.v10158, maskMove71)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), mark63, mark63, template285, [
       (EN.Certificate.SharedKeys.v16244, maskMove202), (EN.Certificate.SharedKeys.v22039,
       maskMove769)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), mark63, mark64, template285, [
       (EN.Certificate.SharedKeys.v16245, maskMove203), (EN.Certificate.SharedKeys.v22041,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), mark63, mark65, template287, [
       (EN.Certificate.SharedKeys.v16899, maskMove204), (EN.Certificate.SharedKeys.v22155,
       maskMove771)]⟩,
     ⟨(blockIndex 63), (blockIndex 66), mark63, mark66, template287, [
       (EN.Certificate.SharedKeys.v16901, maskMove205), (EN.Certificate.SharedKeys.v22161,
       maskMove771)]⟩,
     ⟨(blockIndex 63), (blockIndex 67), mark63, mark67, template287, [
       (EN.Certificate.SharedKeys.v16900, maskMove205), (EN.Certificate.SharedKeys.v22148,
       maskMove771)]⟩,
     ⟨(blockIndex 63), (blockIndex 68), mark63, mark68, template287, [
       (EN.Certificate.SharedKeys.v16902, maskMove205), (EN.Certificate.SharedKeys.v22167,
       maskMove771)]⟩,
     ⟨(blockIndex 63), (blockIndex 69), mark63, mark69, template287, [
       (EN.Certificate.SharedKeys.v16896, maskMove205), (EN.Certificate.SharedKeys.v22166,
       maskMove771)]⟩,
     ⟨(blockIndex 63), (blockIndex 70), mark63, mark70, template287, [
       (EN.Certificate.SharedKeys.v16897, maskMove205), (EN.Certificate.SharedKeys.v22168,
       maskMove771)]⟩,
     ⟨(blockIndex 63), (blockIndex 71), mark63, mark71, template288, [
       (EN.Certificate.SharedKeys.v17994, maskMove208), (EN.Certificate.SharedKeys.v22656,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 72), mark63, mark72, template288, [
       (EN.Certificate.SharedKeys.v17995, maskMove208), (EN.Certificate.SharedKeys.v22661,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 73), mark63, mark73, template288, [
       (EN.Certificate.SharedKeys.v17996, maskMove208), (EN.Certificate.SharedKeys.v22667,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 74), mark63, mark74, template288, [
       (EN.Certificate.SharedKeys.v17991, maskMove208), (EN.Certificate.SharedKeys.v22665,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 75), mark63, mark75, template288, [
       (EN.Certificate.SharedKeys.v17997, maskMove208), (EN.Certificate.SharedKeys.v22666,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 76), mark63, mark76, template288, [
       (EN.Certificate.SharedKeys.v17992, maskMove208), (EN.Certificate.SharedKeys.v22668,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 77), mark63, mark77, template289, [
       (EN.Certificate.SharedKeys.v18441, maskMove211), (EN.Certificate.SharedKeys.v22721,
       maskMove778)]⟩,
     ⟨(blockIndex 63), (blockIndex 78), mark63, mark78, template289, [
       (EN.Certificate.SharedKeys.v18447, maskMove211), (EN.Certificate.SharedKeys.v22728,
       maskMove778)]⟩,
     ⟨(blockIndex 63), (blockIndex 79), mark63, mark79, template289, [
       (EN.Certificate.SharedKeys.v18434, maskMove211), (EN.Certificate.SharedKeys.v22713,
       maskMove778)]⟩,
     ⟨(blockIndex 63), (blockIndex 80), mark63, mark80, template289, [
       (EN.Certificate.SharedKeys.v18456, maskMove211), (EN.Certificate.SharedKeys.v22740,
       maskMove778)]⟩,
     ⟨(blockIndex 63), (blockIndex 81), mark63, mark81, template289, [
       (EN.Certificate.SharedKeys.v18452, maskMove211), (EN.Certificate.SharedKeys.v22739,
       maskMove778)]⟩,
     ⟨(blockIndex 63), (blockIndex 82), mark63, mark82, template289, [
       (EN.Certificate.SharedKeys.v18455, maskMove211), (EN.Certificate.SharedKeys.v22734,
       maskMove778)]⟩,
     ⟨(blockIndex 63), (blockIndex 83), mark63, mark83, template289, [
       (EN.Certificate.SharedKeys.v18453, maskMove211), (EN.Certificate.SharedKeys.v22741,
       maskMove778)]⟩,
     ⟨(blockIndex 63), (blockIndex 84), mark63, mark84, template290, [
       (EN.Certificate.SharedKeys.v17017, maskMove219), (EN.Certificate.SharedKeys.v24691,
       maskMove789)]⟩,
     ⟨(blockIndex 63), (blockIndex 85), mark63, mark85, template290, [
       (EN.Certificate.SharedKeys.v17020, maskMove219), (EN.Certificate.SharedKeys.v24694,
       maskMove789)]⟩] (by checked_rfl)

end Representatives6784

namespace Representatives6816


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 86), mark63, mark86, template290, [
      (EN.Certificate.SharedKeys.v17018, maskMove219), (EN.Certificate.SharedKeys.v24693,
      maskMove789)]⟩,
     ⟨(blockIndex 63), (blockIndex 87), mark63, mark87, template290, [
       (EN.Certificate.SharedKeys.v17014, maskMove219), (EN.Certificate.SharedKeys.v24690,
       maskMove789)]⟩,
     ⟨(blockIndex 63), (blockIndex 88), mark63, mark88, template290, [
       (EN.Certificate.SharedKeys.v17019, maskMove219), (EN.Certificate.SharedKeys.v24692,
       maskMove789)]⟩,
     ⟨(blockIndex 63), (blockIndex 89), mark63, mark89, template290, [
       (EN.Certificate.SharedKeys.v17015, maskMove219), (EN.Certificate.SharedKeys.v24677,
       maskMove789)]⟩,
     ⟨(blockIndex 63), (blockIndex 90), mark63, mark90, template291, [
       (EN.Certificate.SharedKeys.v18441, maskMove223), (EN.Certificate.SharedKeys.v25750,
       maskMove791)]⟩,
     ⟨(blockIndex 63), (blockIndex 91), mark63, mark91, template291, [
       (EN.Certificate.SharedKeys.v18443, maskMove223), (EN.Certificate.SharedKeys.v25757,
       maskMove791)]⟩,
     ⟨(blockIndex 63), (blockIndex 92), mark63, mark92, template291, [
       (EN.Certificate.SharedKeys.v18442, maskMove223), (EN.Certificate.SharedKeys.v25742,
       maskMove791)]⟩,
     ⟨(blockIndex 63), (blockIndex 93), mark63, mark93, template291, [
       (EN.Certificate.SharedKeys.v18445, maskMove223), (EN.Certificate.SharedKeys.v25772,
       maskMove791)]⟩,
     ⟨(blockIndex 63), (blockIndex 94), mark63, mark94, template291, [
       (EN.Certificate.SharedKeys.v18439, maskMove223), (EN.Certificate.SharedKeys.v25768,
       maskMove791)]⟩,
     ⟨(blockIndex 63), (blockIndex 95), mark63, mark95, template291, [
       (EN.Certificate.SharedKeys.v18444, maskMove223), (EN.Certificate.SharedKeys.v25770,
       maskMove791)]⟩,
     ⟨(blockIndex 63), (blockIndex 96), mark63, mark96, template291, [
       (EN.Certificate.SharedKeys.v18432, maskMove223), (EN.Certificate.SharedKeys.v25763,
       maskMove791)]⟩,
     ⟨(blockIndex 63), (blockIndex 97), mark63, mark97, template292, [
       (EN.Certificate.SharedKeys.v21906, maskMove231), (EN.Certificate.SharedKeys.v26503,
       maskMove801)]⟩,
     ⟨(blockIndex 63), (blockIndex 98), mark63, mark98, template292, [
       (EN.Certificate.SharedKeys.v21907, maskMove231), (EN.Certificate.SharedKeys.v26511,
       maskMove801)]⟩,
     ⟨(blockIndex 63), (blockIndex 99), mark63, mark99, template292, [
       (EN.Certificate.SharedKeys.v21908, maskMove231), (EN.Certificate.SharedKeys.v26538,
       maskMove801)]⟩,
     ⟨(blockIndex 63), (blockIndex 100), mark63, mark100, template292, [
       (EN.Certificate.SharedKeys.v21903, maskMove231), (EN.Certificate.SharedKeys.v26536,
       maskMove801)]⟩,
     ⟨(blockIndex 63), (blockIndex 101), mark63, mark101, template292, [
       (EN.Certificate.SharedKeys.v21910, maskMove231), (EN.Certificate.SharedKeys.v26524,
       maskMove801)]⟩,
     ⟨(blockIndex 63), (blockIndex 102), mark63, mark102, template292, [
       (EN.Certificate.SharedKeys.v21909, maskMove231), (EN.Certificate.SharedKeys.v26529,
       maskMove801)]⟩,
     ⟨(blockIndex 63), (blockIndex 103), mark63, mark103, template292, [
       (EN.Certificate.SharedKeys.v21904, maskMove231), (EN.Certificate.SharedKeys.v26518,
       maskMove801)]⟩,
     ⟨(blockIndex 63), (blockIndex 104), mark63, mark104, template293, [
       (EN.Certificate.SharedKeys.v22533, maskMove235), (EN.Certificate.SharedKeys.v26558,
       maskMove804)]⟩,
     ⟨(blockIndex 63), (blockIndex 105), mark63, mark105, template293, [
       (EN.Certificate.SharedKeys.v22534, maskMove236), (EN.Certificate.SharedKeys.v26566,
       maskMove804)]⟩,
     ⟨(blockIndex 63), (blockIndex 106), mark63, mark106, template293, [
       (EN.Certificate.SharedKeys.v22526, maskMove235), (EN.Certificate.SharedKeys.v26549,
       maskMove804)]⟩,
     ⟨(blockIndex 63), (blockIndex 107), mark63, mark107, template293, [
       (EN.Certificate.SharedKeys.v22537, maskMove236), (EN.Certificate.SharedKeys.v26593,
       maskMove804)]⟩,
     ⟨(blockIndex 63), (blockIndex 108), mark63, mark108, template293, [
       (EN.Certificate.SharedKeys.v22531, maskMove236), (EN.Certificate.SharedKeys.v26591,
       maskMove804)]⟩,
     ⟨(blockIndex 63), (blockIndex 109), mark63, mark109, template293, [
       (EN.Certificate.SharedKeys.v22536, maskMove236), (EN.Certificate.SharedKeys.v26579,
       maskMove804)]⟩,
     ⟨(blockIndex 63), (blockIndex 110), mark63, mark110, template293, [
       (EN.Certificate.SharedKeys.v22535, maskMove236), (EN.Certificate.SharedKeys.v26584,
       maskMove804)]⟩,
     ⟨(blockIndex 63), (blockIndex 111), mark63, mark111, template293, [
       (EN.Certificate.SharedKeys.v22523, maskMove236), (EN.Certificate.SharedKeys.v26573,
       maskMove804)]⟩,
     ⟨(blockIndex 63), (blockIndex 115), mark63, mark115, template295, [
       (EN.Certificate.SharedKeys.v17965, maskMove327), (EN.Certificate.SharedKeys.v27396,
       maskMove908)]⟩,
     ⟨(blockIndex 63), (blockIndex 120), mark63, mark120, template295, [
       (EN.Certificate.SharedKeys.v17966, maskMove327), (EN.Certificate.SharedKeys.v27396,
       maskMove909)]⟩,
     ⟨(blockIndex 63), (blockIndex 121), mark63, mark121, template296, [
       (EN.Certificate.SharedKeys.v22030, maskMove329), (EN.Certificate.SharedKeys.v27407,
       maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 122), mark63, mark122, template296, [
       (EN.Certificate.SharedKeys.v22032, maskMove329), (EN.Certificate.SharedKeys.v27412,
       maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 123), mark63, mark123, template296, [
       (EN.Certificate.SharedKeys.v22032, maskMove330), (EN.Certificate.SharedKeys.v27401,
       maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 124), mark63, mark124, template296, [
       (EN.Certificate.SharedKeys.v22031, maskMove329), (EN.Certificate.SharedKeys.v27416,
       maskMove915)]⟩] (by checked_rfl)

end Representatives6816

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6848


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 125), mark63, mark125, template296, [
      (EN.Certificate.SharedKeys.v22028, maskMove329), (EN.Certificate.SharedKeys.v27415,
      maskMove915)]⟩,
     ⟨(blockIndex 63), (blockIndex 126), mark63, mark126, template296, [
       (EN.Certificate.SharedKeys.v22033, maskMove329), (EN.Certificate.SharedKeys.v27412,
       maskMove916)]⟩,
     ⟨(blockIndex 63), (blockIndex 127), mark63, mark127, template297, [
       (EN.Certificate.SharedKeys.v24465, maskMove340), (EN.Certificate.SharedKeys.v27452,
       maskMove920)]⟩,
     ⟨(blockIndex 63), (blockIndex 128), mark63, mark128, template297, [
       (EN.Certificate.SharedKeys.v24464, maskMove340), (EN.Certificate.SharedKeys.v27451,
       maskMove920)]⟩,
     ⟨(blockIndex 63), (blockIndex 129), mark63, mark129, template297, [
       (EN.Certificate.SharedKeys.v24463, maskMove341), (EN.Certificate.SharedKeys.v27450,
       maskMove920)]⟩,
     ⟨(blockIndex 63), (blockIndex 130), mark63, mark130, template297, [
       (EN.Certificate.SharedKeys.v24462, maskMove340), (EN.Certificate.SharedKeys.v27449,
       maskMove920)]⟩,
     ⟨(blockIndex 63), (blockIndex 131), mark63, mark131, template297, [
       (EN.Certificate.SharedKeys.v24463, maskMove340), (EN.Certificate.SharedKeys.v27445,
       maskMove920)]⟩,
     ⟨(blockIndex 63), (blockIndex 132), mark63, mark132, template297, [
       (EN.Certificate.SharedKeys.v24465, maskMove341), (EN.Certificate.SharedKeys.v27455,
       maskMove920)]⟩,
     ⟨(blockIndex 63), (blockIndex 133), mark63, mark133, template298, [
       (EN.Certificate.SharedKeys.v24691, maskMove346), (EN.Certificate.SharedKeys.v27497,
       maskMove924)]⟩,
     ⟨(blockIndex 63), (blockIndex 134), mark63, mark134, template298, [
       (EN.Certificate.SharedKeys.v24685, maskMove346), (EN.Certificate.SharedKeys.v27501,
       maskMove924)]⟩,
     ⟨(blockIndex 63), (blockIndex 135), mark63, mark135, template298, [
       (EN.Certificate.SharedKeys.v24678, maskMove346), (EN.Certificate.SharedKeys.v27471,
       maskMove924)]⟩,
     ⟨(blockIndex 63), (blockIndex 136), mark63, mark136, template298, [
       (EN.Certificate.SharedKeys.v24698, maskMove346), (EN.Certificate.SharedKeys.v27506,
       maskMove924)]⟩,
     ⟨(blockIndex 63), (blockIndex 137), mark63, mark137, template298, [
       (EN.Certificate.SharedKeys.v24696, maskMove346), (EN.Certificate.SharedKeys.v27504,
       maskMove924)]⟩,
     ⟨(blockIndex 63), (blockIndex 138), mark63, mark138, template298, [
       (EN.Certificate.SharedKeys.v24697, maskMove346), (EN.Certificate.SharedKeys.v27479,
       maskMove924)]⟩,
     ⟨(blockIndex 63), (blockIndex 139), mark63, mark139, template298, [
       (EN.Certificate.SharedKeys.v24700, maskMove346), (EN.Certificate.SharedKeys.v27492,
       maskMove924)]⟩,
     ⟨(blockIndex 63), (blockIndex 140), mark63, mark140, template299, [
       (EN.Certificate.SharedKeys.v18922, maskMove352), (EN.Certificate.SharedKeys.v27452,
       maskMove930)]⟩,
     ⟨(blockIndex 63), (blockIndex 141), mark63, mark141, template299, [
       (EN.Certificate.SharedKeys.v18924, maskMove352), (EN.Certificate.SharedKeys.v27463,
       maskMove929)]⟩,
     ⟨(blockIndex 63), (blockIndex 142), mark63, mark142, template299, [
       (EN.Certificate.SharedKeys.v18923, maskMove352), (EN.Certificate.SharedKeys.v27458,
       maskMove930)]⟩,
     ⟨(blockIndex 63), (blockIndex 143), mark63, mark143, template299, [
       (EN.Certificate.SharedKeys.v18920, maskMove352), (EN.Certificate.SharedKeys.v27461,
       maskMove929)]⟩,
     ⟨(blockIndex 63), (blockIndex 144), mark63, mark144, template299, [
       (EN.Certificate.SharedKeys.v18922, maskMove353), (EN.Certificate.SharedKeys.v27447,
       maskMove929)]⟩,
     ⟨(blockIndex 63), (blockIndex 145), mark63, mark145, template299, [
       (EN.Certificate.SharedKeys.v18924, maskMove353), (EN.Certificate.SharedKeys.v27451,
       maskMove929)]⟩,
     ⟨(blockIndex 63), (blockIndex 146), mark63, mark146, template300, [
       (EN.Certificate.SharedKeys.v22656, maskMove356), (EN.Certificate.SharedKeys.v27542,
       maskMove935)]⟩,
     ⟨(blockIndex 63), (blockIndex 147), mark63, mark147, template300, [
       (EN.Certificate.SharedKeys.v22659, maskMove356), (EN.Certificate.SharedKeys.v27543,
       maskMove935)]⟩,
     ⟨(blockIndex 63), (blockIndex 148), mark63, mark148, template300, [
       (EN.Certificate.SharedKeys.v22658, maskMove356), (EN.Certificate.SharedKeys.v27514,
       maskMove935)]⟩,
     ⟨(blockIndex 63), (blockIndex 149), mark63, mark149, template300, [
       (EN.Certificate.SharedKeys.v22657, maskMove356), (EN.Certificate.SharedKeys.v27544,
       maskMove935)]⟩,
     ⟨(blockIndex 63), (blockIndex 150), mark63, mark150, template300, [
       (EN.Certificate.SharedKeys.v22654, maskMove356), (EN.Certificate.SharedKeys.v27540,
       maskMove935)]⟩,
     ⟨(blockIndex 63), (blockIndex 151), mark63, mark151, template300, [
       (EN.Certificate.SharedKeys.v22656, maskMove357), (EN.Certificate.SharedKeys.v27522,
       maskMove935)]⟩,
     ⟨(blockIndex 63), (blockIndex 152), mark63, mark152, template300, [
       (EN.Certificate.SharedKeys.v22659, maskMove357), (EN.Certificate.SharedKeys.v27529,
       maskMove935)]⟩,
     ⟨(blockIndex 63), (blockIndex 153), mark63, mark153, template301, [
       (EN.Certificate.SharedKeys.v25961, maskMove371), (EN.Certificate.SharedKeys.v27628,
       maskMove947)]⟩,
     ⟨(blockIndex 63), (blockIndex 154), mark63, mark154, template301, [
       (EN.Certificate.SharedKeys.v25963, maskMove371), (EN.Certificate.SharedKeys.v27629,
       maskMove948)]⟩,
     ⟨(blockIndex 63), (blockIndex 155), mark63, mark155, template301, [
       (EN.Certificate.SharedKeys.v25962, maskMove371), (EN.Certificate.SharedKeys.v27630,
       maskMove948)]⟩,
     ⟨(blockIndex 63), (blockIndex 156), mark63, mark156, template301, [
       (EN.Certificate.SharedKeys.v25958, maskMove371), (EN.Certificate.SharedKeys.v27626,
       maskMove948)]⟩] (by checked_rfl)

end Representatives6848

namespace Representatives6880


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 157), mark63, mark157, template301, [
      (EN.Certificate.SharedKeys.v25962, maskMove370), (EN.Certificate.SharedKeys.v27616,
      maskMove947)]⟩,
     ⟨(blockIndex 63), (blockIndex 158), mark63, mark158, template301, [
       (EN.Certificate.SharedKeys.v25960, maskMove371), (EN.Certificate.SharedKeys.v27614,
       maskMove948)]⟩,
     ⟨(blockIndex 63), (blockIndex 159), mark63, mark159, template301, [
       (EN.Certificate.SharedKeys.v25961, maskMove370), (EN.Certificate.SharedKeys.v27621,
       maskMove948)]⟩,
     ⟨(blockIndex 63), (blockIndex 160), mark63, mark160, template302, [
       (EN.Certificate.SharedKeys.v26503, maskMove373), (EN.Certificate.SharedKeys.v27677,
       maskMove950)]⟩,
     ⟨(blockIndex 63), (blockIndex 161), mark63, mark161, template302, [
       (EN.Certificate.SharedKeys.v26504, maskMove373), (EN.Certificate.SharedKeys.v27681,
       maskMove950)]⟩,
     ⟨(blockIndex 63), (blockIndex 162), mark63, mark162, template302, [
       (EN.Certificate.SharedKeys.v26499, maskMove373), (EN.Certificate.SharedKeys.v27642,
       maskMove950)]⟩,
     ⟨(blockIndex 63), (blockIndex 163), mark63, mark163, template302, [
       (EN.Certificate.SharedKeys.v26505, maskMove373), (EN.Certificate.SharedKeys.v27686,
       maskMove950)]⟩,
     ⟨(blockIndex 63), (blockIndex 164), mark63, mark164, template302, [
       (EN.Certificate.SharedKeys.v26497, maskMove373), (EN.Certificate.SharedKeys.v27684,
       maskMove950)]⟩,
     ⟨(blockIndex 63), (blockIndex 165), mark63, mark165, template302, [
       (EN.Certificate.SharedKeys.v26501, maskMove373), (EN.Certificate.SharedKeys.v27651,
       maskMove950)]⟩,
     ⟨(blockIndex 63), (blockIndex 166), mark63, mark166, template302, [
       (EN.Certificate.SharedKeys.v26500, maskMove373), (EN.Certificate.SharedKeys.v27659,
       maskMove950)]⟩,
     ⟨(blockIndex 63), (blockIndex 167), mark63, mark167, template302, [
       (EN.Certificate.SharedKeys.v26502, maskMove373), (EN.Certificate.SharedKeys.v27672,
       maskMove950)]⟩,
     ⟨(blockIndex 63), (blockIndex 168), mark63, mark168, template303, [
       (EN.Certificate.SharedKeys.v18205, maskMove489), (EN.Certificate.SharedKeys.v27407,
       maskMove1063)]⟩,
     ⟨(blockIndex 63), (blockIndex 169), mark63, mark169, template303, [
       (EN.Certificate.SharedKeys.v18203, maskMove489), (EN.Certificate.SharedKeys.v27409,
       maskMove1063)]⟩,
     ⟨(blockIndex 63), (blockIndex 170), mark63, mark170, template303, [
       (EN.Certificate.SharedKeys.v18206, maskMove489), (EN.Certificate.SharedKeys.v27408,
       maskMove1063)]⟩,
     ⟨(blockIndex 63), (blockIndex 171), mark63, mark171, template303, [
       (EN.Certificate.SharedKeys.v18200, maskMove489), (EN.Certificate.SharedKeys.v27403,
       maskMove1063)]⟩,
     ⟨(blockIndex 63), (blockIndex 172), mark63, mark172, template303, [
       (EN.Certificate.SharedKeys.v18201, maskMove490), (EN.Certificate.SharedKeys.v27399,
       maskMove1063)]⟩,
     ⟨(blockIndex 63), (blockIndex 173), mark63, mark173, template303, [
       (EN.Certificate.SharedKeys.v18204, maskMove489), (EN.Certificate.SharedKeys.v27405,
       maskMove1063)]⟩,
     ⟨(blockIndex 63), (blockIndex 174), mark63, mark174, template304, [
       (EN.Certificate.SharedKeys.v22155, maskMove495), (EN.Certificate.SharedKeys.v27437,
       maskMove1065)]⟩,
     ⟨(blockIndex 63), (blockIndex 175), mark63, mark175, template304, [
       (EN.Certificate.SharedKeys.v22158, maskMove495), (EN.Certificate.SharedKeys.v27438,
       maskMove1066)]⟩,
     ⟨(blockIndex 63), (blockIndex 176), mark63, mark176, template304, [
       (EN.Certificate.SharedKeys.v22157, maskMove495), (EN.Certificate.SharedKeys.v27425,
       maskMove1065)]⟩,
     ⟨(blockIndex 63), (blockIndex 177), mark63, mark177, template304, [
       (EN.Certificate.SharedKeys.v22156, maskMove495), (EN.Certificate.SharedKeys.v27439,
       maskMove1066)]⟩,
     ⟨(blockIndex 63), (blockIndex 178), mark63, mark178, template304, [
       (EN.Certificate.SharedKeys.v22153, maskMove495), (EN.Certificate.SharedKeys.v27435,
       maskMove1066)]⟩,
     ⟨(blockIndex 63), (blockIndex 179), mark63, mark179, template304, [
       (EN.Certificate.SharedKeys.v22146, maskMove495), (EN.Certificate.SharedKeys.v27423,
       maskMove1066)]⟩,
     ⟨(blockIndex 63), (blockIndex 180), mark63, mark180, template304, [
       (EN.Certificate.SharedKeys.v22159, maskMove495), (EN.Certificate.SharedKeys.v27430,
       maskMove1066)]⟩,
     ⟨(blockIndex 63), (blockIndex 181), mark63, mark181, template305, [
       (EN.Certificate.SharedKeys.v25624, maskMove503), (EN.Certificate.SharedKeys.v27542,
       maskMove1077)]⟩,
     ⟨(blockIndex 63), (blockIndex 182), mark63, mark182, template305, [
       (EN.Certificate.SharedKeys.v25623, maskMove503), (EN.Certificate.SharedKeys.v27546,
       maskMove1077)]⟩,
     ⟨(blockIndex 63), (blockIndex 183), mark63, mark183, template305, [
       (EN.Certificate.SharedKeys.v25626, maskMove503), (EN.Certificate.SharedKeys.v27551,
       maskMove1077)]⟩,
     ⟨(blockIndex 63), (blockIndex 184), mark63, mark184, template305, [
       (EN.Certificate.SharedKeys.v25620, maskMove503), (EN.Certificate.SharedKeys.v27549,
       maskMove1077)]⟩,
     ⟨(blockIndex 63), (blockIndex 185), mark63, mark185, template305, [
       (EN.Certificate.SharedKeys.v25625, maskMove503), (EN.Certificate.SharedKeys.v27524,
       maskMove1077)]⟩,
     ⟨(blockIndex 63), (blockIndex 186), mark63, mark186, template305, [
       (EN.Certificate.SharedKeys.v25621, maskMove503), (EN.Certificate.SharedKeys.v27516,
       maskMove1077)]⟩,
     ⟨(blockIndex 63), (blockIndex 187), mark63, mark187, template305, [
       (EN.Certificate.SharedKeys.v25627, maskMove503), (EN.Certificate.SharedKeys.v27537,
       maskMove1077)]⟩,
     ⟨(blockIndex 63), (blockIndex 188), mark63, mark188, template306, [
       (EN.Certificate.SharedKeys.v25750, maskMove511), (EN.Certificate.SharedKeys.v27597,
       maskMove1079)]⟩] (by checked_rfl)

end Representatives6880

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6912


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 189), mark63, mark189, template306, [
      (EN.Certificate.SharedKeys.v25751, maskMove511), (EN.Certificate.SharedKeys.v27601,
      maskMove1079)]⟩,
     ⟨(blockIndex 63), (blockIndex 190), mark63, mark190, template306, [
       (EN.Certificate.SharedKeys.v25749, maskMove511), (EN.Certificate.SharedKeys.v27562,
       maskMove1079)]⟩,
     ⟨(blockIndex 63), (blockIndex 191), mark63, mark191, template306, [
       (EN.Certificate.SharedKeys.v25754, maskMove511), (EN.Certificate.SharedKeys.v27606,
       maskMove1079)]⟩,
     ⟨(blockIndex 63), (blockIndex 192), mark63, mark192, template306, [
       (EN.Certificate.SharedKeys.v25747, maskMove511), (EN.Certificate.SharedKeys.v27604,
       maskMove1079)]⟩,
     ⟨(blockIndex 63), (blockIndex 193), mark63, mark193, template306, [
       (EN.Certificate.SharedKeys.v25752, maskMove511), (EN.Certificate.SharedKeys.v27579,
       maskMove1079)]⟩,
     ⟨(blockIndex 63), (blockIndex 194), mark63, mark194, template306, [
       (EN.Certificate.SharedKeys.v25739, maskMove511), (EN.Certificate.SharedKeys.v27571,
       maskMove1079)]⟩,
     ⟨(blockIndex 63), (blockIndex 195), mark63, mark195, template306, [
       (EN.Certificate.SharedKeys.v25753, maskMove511), (EN.Certificate.SharedKeys.v27592,
       maskMove1079)]⟩,
     ⟨(blockIndex 63), (blockIndex 196), mark63, mark196, template307, [
       (EN.Certificate.SharedKeys.v19028, maskMove556), (EN.Certificate.SharedKeys.v27497,
       maskMove1117)]⟩,
     ⟨(blockIndex 63), (blockIndex 197), mark63, mark197, template307, [
       (EN.Certificate.SharedKeys.v19031, maskMove556), (EN.Certificate.SharedKeys.v27498,
       maskMove1117)]⟩,
     ⟨(blockIndex 63), (blockIndex 198), mark63, mark198, template307, [
       (EN.Certificate.SharedKeys.v19029, maskMove556), (EN.Certificate.SharedKeys.v27499,
       maskMove1117)]⟩,
     ⟨(blockIndex 63), (blockIndex 199), mark63, mark199, template307, [
       (EN.Certificate.SharedKeys.v19025, maskMove556), (EN.Certificate.SharedKeys.v27495,
       maskMove1117)]⟩,
     ⟨(blockIndex 63), (blockIndex 200), mark63, mark200, template307, [
       (EN.Certificate.SharedKeys.v19027, maskMove556), (EN.Certificate.SharedKeys.v27477,
       maskMove1117)]⟩,
     ⟨(blockIndex 63), (blockIndex 201), mark63, mark201, template307, [
       (EN.Certificate.SharedKeys.v19018, maskMove556), (EN.Certificate.SharedKeys.v27469,
       maskMove1117)]⟩,
     ⟨(blockIndex 63), (blockIndex 202), mark63, mark202, template307, [
       (EN.Certificate.SharedKeys.v19030, maskMove556), (EN.Certificate.SharedKeys.v27484,
       maskMove1117)]⟩,
     ⟨(blockIndex 63), (blockIndex 203), mark63, mark203, template308, [
       (EN.Certificate.SharedKeys.v22721, maskMove559), (EN.Certificate.SharedKeys.v27597,
       maskMove1119)]⟩,
     ⟨(blockIndex 63), (blockIndex 204), mark63, mark204, template308, [
       (EN.Certificate.SharedKeys.v22725, maskMove559), (EN.Certificate.SharedKeys.v27598,
       maskMove1119)]⟩,
     ⟨(blockIndex 63), (blockIndex 205), mark63, mark205, template308, [
       (EN.Certificate.SharedKeys.v22723, maskMove559), (EN.Certificate.SharedKeys.v27569,
       maskMove1119)]⟩,
     ⟨(blockIndex 63), (blockIndex 206), mark63, mark206, template308, [
       (EN.Certificate.SharedKeys.v22722, maskMove559), (EN.Certificate.SharedKeys.v27599,
       maskMove1119)]⟩,
     ⟨(blockIndex 63), (blockIndex 207), mark63, mark207, template308, [
       (EN.Certificate.SharedKeys.v22718, maskMove559), (EN.Certificate.SharedKeys.v27595,
       maskMove1119)]⟩,
     ⟨(blockIndex 63), (blockIndex 208), mark63, mark208, template308, [
       (EN.Certificate.SharedKeys.v22720, maskMove559), (EN.Certificate.SharedKeys.v27577,
       maskMove1119)]⟩,
     ⟨(blockIndex 63), (blockIndex 209), mark63, mark209, template308, [
       (EN.Certificate.SharedKeys.v22710, maskMove559), (EN.Certificate.SharedKeys.v27560,
       maskMove1119)]⟩,
     ⟨(blockIndex 63), (blockIndex 210), mark63, mark210, template308, [
       (EN.Certificate.SharedKeys.v22724, maskMove559), (EN.Certificate.SharedKeys.v27584,
       maskMove1119)]⟩,
     ⟨(blockIndex 63), (blockIndex 211), mark63, mark211, template309, [
       (EN.Certificate.SharedKeys.v25996, maskMove568), (EN.Certificate.SharedKeys.v27677,
       maskMove1127)]⟩,
     ⟨(blockIndex 63), (blockIndex 212), mark63, mark212, template309, [
       (EN.Certificate.SharedKeys.v25998, maskMove568), (EN.Certificate.SharedKeys.v27678,
       maskMove1127)]⟩,
     ⟨(blockIndex 63), (blockIndex 213), mark63, mark213, template309, [
       (EN.Certificate.SharedKeys.v25997, maskMove568), (EN.Certificate.SharedKeys.v27679,
       maskMove1127)]⟩,
     ⟨(blockIndex 63), (blockIndex 214), mark63, mark214, template309, [
       (EN.Certificate.SharedKeys.v25991, maskMove568), (EN.Certificate.SharedKeys.v27675,
       maskMove1127)]⟩,
     ⟨(blockIndex 63), (blockIndex 215), mark63, mark215, template309, [
       (EN.Certificate.SharedKeys.v25995, maskMove568), (EN.Certificate.SharedKeys.v27657,
       maskMove1127)]⟩,
     ⟨(blockIndex 63), (blockIndex 216), mark63, mark216, template309, [
       (EN.Certificate.SharedKeys.v25993, maskMove568), (EN.Certificate.SharedKeys.v27649,
       maskMove1127)]⟩,
     ⟨(blockIndex 63), (blockIndex 217), mark63, mark217, template309, [
       (EN.Certificate.SharedKeys.v25983, maskMove568), (EN.Certificate.SharedKeys.v27640,
       maskMove1127)]⟩,
     ⟨(blockIndex 63), (blockIndex 218), mark63, mark218, template309, [
       (EN.Certificate.SharedKeys.v25994, maskMove568), (EN.Certificate.SharedKeys.v27664,
       maskMove1127)]⟩,
     ⟨(blockIndex 63), (blockIndex 219), mark63, mark219, template310, [
       (EN.Certificate.SharedKeys.v26558, maskMove570), (EN.Certificate.SharedKeys.v27719,
       maskMove1130)]⟩,
     ⟨(blockIndex 63), (blockIndex 220), mark63, mark220, template310, [
       (EN.Certificate.SharedKeys.v26559, maskMove570), (EN.Certificate.SharedKeys.v27720,
       maskMove1131)]⟩] (by checked_rfl)

end Representatives6912

namespace Representatives6944


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 221), mark63, mark221, template310, [
      (EN.Certificate.SharedKeys.v26554, maskMove570), (EN.Certificate.SharedKeys.v27698,
      maskMove1130)]⟩,
     ⟨(blockIndex 63), (blockIndex 222), mark63, mark222, template310, [
       (EN.Certificate.SharedKeys.v26560, maskMove570), (EN.Certificate.SharedKeys.v27721,
       maskMove1131)]⟩,
     ⟨(blockIndex 63), (blockIndex 223), mark63, mark223, template310, [
       (EN.Certificate.SharedKeys.v26552, maskMove570), (EN.Certificate.SharedKeys.v27717,
       maskMove1131)]⟩,
     ⟨(blockIndex 63), (blockIndex 224), mark63, mark224, template310, [
       (EN.Certificate.SharedKeys.v26556, maskMove570), (EN.Certificate.SharedKeys.v27707,
       maskMove1130)]⟩,
     ⟨(blockIndex 63), (blockIndex 225), mark63, mark225, template310, [
       (EN.Certificate.SharedKeys.v26555, maskMove570), (EN.Certificate.SharedKeys.v27705,
       maskMove1131)]⟩,
     ⟨(blockIndex 63), (blockIndex 226), mark63, mark226, template310, [
       (EN.Certificate.SharedKeys.v26543, maskMove570), (EN.Certificate.SharedKeys.v27696,
       maskMove1131)]⟩,
     ⟨(blockIndex 63), (blockIndex 227), mark63, mark227, template310, [
       (EN.Certificate.SharedKeys.v26557, maskMove570), (EN.Certificate.SharedKeys.v27712,
       maskMove1131)]⟩,
     ⟨(blockIndex 64), (blockIndex 64), mark64, mark64, template285, [
       (EN.Certificate.SharedKeys.v16250, maskMove202), (EN.Certificate.SharedKeys.v22047,
       maskMove769)]⟩,
     ⟨(blockIndex 64), (blockIndex 65), mark64, mark65, template287, [
       (EN.Certificate.SharedKeys.v16901, maskMove204), (EN.Certificate.SharedKeys.v22158,
       maskMove771)]⟩,
     ⟨(blockIndex 64), (blockIndex 66), mark64, mark66, template287, [
       (EN.Certificate.SharedKeys.v16909, maskMove204), (EN.Certificate.SharedKeys.v22164,
       maskMove771)]⟩,
     ⟨(blockIndex 64), (blockIndex 67), mark64, mark67, template287, [
       (EN.Certificate.SharedKeys.v16906, maskMove204), (EN.Certificate.SharedKeys.v22151,
       maskMove771)]⟩,
     ⟨(blockIndex 64), (blockIndex 68), mark64, mark68, template287, [
       (EN.Certificate.SharedKeys.v16910, maskMove205), (EN.Certificate.SharedKeys.v22173,
       maskMove771)]⟩,
     ⟨(blockIndex 64), (blockIndex 69), mark64, mark69, template287, [
       (EN.Certificate.SharedKeys.v16898, maskMove205), (EN.Certificate.SharedKeys.v22169,
       maskMove771)]⟩,
     ⟨(blockIndex 64), (blockIndex 70), mark64, mark70, template287, [
       (EN.Certificate.SharedKeys.v16904, maskMove205), (EN.Certificate.SharedKeys.v22176,
       maskMove771)]⟩,
     ⟨(blockIndex 64), (blockIndex 71), mark64, mark71, template288, [
       (EN.Certificate.SharedKeys.v18005, maskMove208), (EN.Certificate.SharedKeys.v22659,
       maskMove774)]⟩,
     ⟨(blockIndex 64), (blockIndex 72), mark64, mark72, template288, [
       (EN.Certificate.SharedKeys.v18006, maskMove208), (EN.Certificate.SharedKeys.v22664,
       maskMove774)]⟩,
     ⟨(blockIndex 64), (blockIndex 73), mark64, mark73, template288, [
       (EN.Certificate.SharedKeys.v18007, maskMove208), (EN.Certificate.SharedKeys.v22673,
       maskMove774)]⟩,
     ⟨(blockIndex 64), (blockIndex 74), mark64, mark74, template288, [
       (EN.Certificate.SharedKeys.v17993, maskMove208), (EN.Certificate.SharedKeys.v22669,
       maskMove774)]⟩,
     ⟨(blockIndex 64), (blockIndex 75), mark64, mark75, template288, [
       (EN.Certificate.SharedKeys.v18008, maskMove208), (EN.Certificate.SharedKeys.v22670,
       maskMove775)]⟩,
     ⟨(blockIndex 64), (blockIndex 76), mark64, mark76, template288, [
       (EN.Certificate.SharedKeys.v17999, maskMove208), (EN.Certificate.SharedKeys.v22675,
       maskMove774)]⟩,
     ⟨(blockIndex 64), (blockIndex 77), mark64, mark77, template289, [
       (EN.Certificate.SharedKeys.v18443, maskMove211), (EN.Certificate.SharedKeys.v22725,
       maskMove778)]⟩,
     ⟨(blockIndex 64), (blockIndex 78), mark64, mark78, template289, [
       (EN.Certificate.SharedKeys.v18449, maskMove211), (EN.Certificate.SharedKeys.v22732,
       maskMove778)]⟩,
     ⟨(blockIndex 64), (blockIndex 79), mark64, mark79, template289, [
       (EN.Certificate.SharedKeys.v18436, maskMove211), (EN.Certificate.SharedKeys.v22717,
       maskMove778)]⟩,
     ⟨(blockIndex 64), (blockIndex 80), mark64, mark80, template289, [
       (EN.Certificate.SharedKeys.v18463, maskMove211), (EN.Certificate.SharedKeys.v22747,
       maskMove778)]⟩,
     ⟨(blockIndex 64), (blockIndex 81), mark64, mark81, template289, [
       (EN.Certificate.SharedKeys.v18454, maskMove211), (EN.Certificate.SharedKeys.v22743,
       maskMove778)]⟩,
     ⟨(blockIndex 64), (blockIndex 82), mark64, mark82, template289, [
       (EN.Certificate.SharedKeys.v18462, maskMove211), (EN.Certificate.SharedKeys.v22738,
       maskMove778)]⟩,
     ⟨(blockIndex 64), (blockIndex 83), mark64, mark83, template289, [
       (EN.Certificate.SharedKeys.v18458, maskMove211), (EN.Certificate.SharedKeys.v22750,
       maskMove778)]⟩,
     ⟨(blockIndex 64), (blockIndex 84), mark64, mark84, template290, [
       (EN.Certificate.SharedKeys.v17022, maskMove219), (EN.Certificate.SharedKeys.v24685,
       maskMove789)]⟩,
     ⟨(blockIndex 64), (blockIndex 85), mark64, mark85, template290, [
       (EN.Certificate.SharedKeys.v17024, maskMove219), (EN.Certificate.SharedKeys.v24688,
       maskMove789)]⟩,
     ⟨(blockIndex 64), (blockIndex 86), mark64, mark86, template290, [
       (EN.Certificate.SharedKeys.v17023, maskMove219), (EN.Certificate.SharedKeys.v24687,
       maskMove789)]⟩,
     ⟨(blockIndex 64), (blockIndex 87), mark64, mark87, template290, [
       (EN.Certificate.SharedKeys.v17016, maskMove219), (EN.Certificate.SharedKeys.v24684,
       maskMove789)]⟩,
     ⟨(blockIndex 64), (blockIndex 88), mark64, mark88, template290, [
       (EN.Certificate.SharedKeys.v17023, maskMove220), (EN.Certificate.SharedKeys.v24686,
       maskMove789)]⟩] (by checked_rfl)

end Representatives6944

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives6976


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 89), mark64, mark89, template290, [
      (EN.Certificate.SharedKeys.v17016, maskMove220), (EN.Certificate.SharedKeys.v24676,
      maskMove789)]⟩,
     ⟨(blockIndex 64), (blockIndex 90), mark64, mark90, template291, [
       (EN.Certificate.SharedKeys.v18447, maskMove223), (EN.Certificate.SharedKeys.v25751,
       maskMove791)]⟩,
     ⟨(blockIndex 64), (blockIndex 91), mark64, mark91, template291, [
       (EN.Certificate.SharedKeys.v18449, maskMove223), (EN.Certificate.SharedKeys.v25758,
       maskMove791)]⟩,
     ⟨(blockIndex 64), (blockIndex 92), mark64, mark92, template291, [
       (EN.Certificate.SharedKeys.v18448, maskMove223), (EN.Certificate.SharedKeys.v25743,
       maskMove791)]⟩,
     ⟨(blockIndex 64), (blockIndex 93), mark64, mark93, template291, [
       (EN.Certificate.SharedKeys.v18451, maskMove223), (EN.Certificate.SharedKeys.v25776,
       maskMove791)]⟩,
     ⟨(blockIndex 64), (blockIndex 94), mark64, mark94, template291, [
       (EN.Certificate.SharedKeys.v18440, maskMove223), (EN.Certificate.SharedKeys.v25769,
       maskMove791)]⟩,
     ⟨(blockIndex 64), (blockIndex 95), mark64, mark95, template291, [
       (EN.Certificate.SharedKeys.v18450, maskMove223), (EN.Certificate.SharedKeys.v25774,
       maskMove791)]⟩,
     ⟨(blockIndex 64), (blockIndex 96), mark64, mark96, template291, [
       (EN.Certificate.SharedKeys.v18433, maskMove223), (EN.Certificate.SharedKeys.v25764,
       maskMove791)]⟩,
     ⟨(blockIndex 64), (blockIndex 97), mark64, mark97, template292, [
       (EN.Certificate.SharedKeys.v21912, maskMove231), (EN.Certificate.SharedKeys.v26504,
       maskMove801)]⟩,
     ⟨(blockIndex 64), (blockIndex 98), mark64, mark98, template292, [
       (EN.Certificate.SharedKeys.v21913, maskMove231), (EN.Certificate.SharedKeys.v26512,
       maskMove801)]⟩,
     ⟨(blockIndex 64), (blockIndex 99), mark64, mark99, template292, [
       (EN.Certificate.SharedKeys.v21914, maskMove231), (EN.Certificate.SharedKeys.v26540,
       maskMove801)]⟩,
     ⟨(blockIndex 64), (blockIndex 100), mark64, mark100, template292, [
       (EN.Certificate.SharedKeys.v21905, maskMove231), (EN.Certificate.SharedKeys.v26537,
       maskMove801)]⟩,
     ⟨(blockIndex 64), (blockIndex 101), mark64, mark101, template292, [
       (EN.Certificate.SharedKeys.v21915, maskMove231), (EN.Certificate.SharedKeys.v26525,
       maskMove801)]⟩,
     ⟨(blockIndex 64), (blockIndex 102), mark64, mark102, template292, [
       (EN.Certificate.SharedKeys.v21914, maskMove232), (EN.Certificate.SharedKeys.v26530,
       maskMove801)]⟩,
     ⟨(blockIndex 64), (blockIndex 103), mark64, mark103, template292, [
       (EN.Certificate.SharedKeys.v21905, maskMove232), (EN.Certificate.SharedKeys.v26519,
       maskMove801)]⟩,
     ⟨(blockIndex 64), (blockIndex 104), mark64, mark104, template293, [
       (EN.Certificate.SharedKeys.v22534, maskMove235), (EN.Certificate.SharedKeys.v26559,
       maskMove804)]⟩,
     ⟨(blockIndex 64), (blockIndex 105), mark64, mark105, template293, [
       (EN.Certificate.SharedKeys.v22539, maskMove235), (EN.Certificate.SharedKeys.v26567,
       maskMove804)]⟩,
     ⟨(blockIndex 64), (blockIndex 106), mark64, mark106, template293, [
       (EN.Certificate.SharedKeys.v22527, maskMove235), (EN.Certificate.SharedKeys.v26550,
       maskMove804)]⟩,
     ⟨(blockIndex 64), (blockIndex 107), mark64, mark107, template293, [
       (EN.Certificate.SharedKeys.v22542, maskMove236), (EN.Certificate.SharedKeys.v26595,
       maskMove804)]⟩,
     ⟨(blockIndex 64), (blockIndex 108), mark64, mark108, template293, [
       (EN.Certificate.SharedKeys.v22532, maskMove236), (EN.Certificate.SharedKeys.v26592,
       maskMove804)]⟩,
     ⟨(blockIndex 64), (blockIndex 109), mark64, mark109, template293, [
       (EN.Certificate.SharedKeys.v22541, maskMove236), (EN.Certificate.SharedKeys.v26580,
       maskMove804)]⟩,
     ⟨(blockIndex 64), (blockIndex 110), mark64, mark110, template293, [
       (EN.Certificate.SharedKeys.v22540, maskMove236), (EN.Certificate.SharedKeys.v26585,
       maskMove804)]⟩,
     ⟨(blockIndex 64), (blockIndex 111), mark64, mark111, template293, [
       (EN.Certificate.SharedKeys.v22524, maskMove236), (EN.Certificate.SharedKeys.v26574,
       maskMove804)]⟩,
     ⟨(blockIndex 64), (blockIndex 120), mark64, mark120, template295, [
       (EN.Certificate.SharedKeys.v17970, maskMove327), (EN.Certificate.SharedKeys.v27397,
       maskMove910)]⟩,
     ⟨(blockIndex 64), (blockIndex 121), mark64, mark121, template296, [
       (EN.Certificate.SharedKeys.v22035, maskMove329), (EN.Certificate.SharedKeys.v27409,
       maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 122), mark64, mark122, template296, [
       (EN.Certificate.SharedKeys.v22037, maskMove329), (EN.Certificate.SharedKeys.v27414,
       maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 123), mark64, mark123, template296, [
       (EN.Certificate.SharedKeys.v22037, maskMove330), (EN.Certificate.SharedKeys.v27402,
       maskMove916)]⟩,
     ⟨(blockIndex 64), (blockIndex 124), mark64, mark124, template296, [
       (EN.Certificate.SharedKeys.v22036, maskMove329), (EN.Certificate.SharedKeys.v27418,
       maskMove915)]⟩,
     ⟨(blockIndex 64), (blockIndex 125), mark64, mark125, template296, [
       (EN.Certificate.SharedKeys.v22029, maskMove329), (EN.Certificate.SharedKeys.v27416,
       maskMove916)]⟩,
     ⟨(blockIndex 64), (blockIndex 126), mark64, mark126, template296, [
       (EN.Certificate.SharedKeys.v22038, maskMove329), (EN.Certificate.SharedKeys.v27413,
       maskMove916)]⟩,
     ⟨(blockIndex 64), (blockIndex 127), mark64, mark127, template297, [
       (EN.Certificate.SharedKeys.v24478, maskMove340), (EN.Certificate.SharedKeys.v27463,
       maskMove921)]⟩,
     ⟨(blockIndex 64), (blockIndex 128), mark64, mark128, template297, [
       (EN.Certificate.SharedKeys.v24475, maskMove340), (EN.Certificate.SharedKeys.v27463,
       maskMove920)]⟩] (by checked_rfl)

end Representatives6976

namespace Representatives7008


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 129), mark64, mark129, template297, [
      (EN.Certificate.SharedKeys.v24472, maskMove341), (EN.Certificate.SharedKeys.v27459,
      maskMove920)]⟩,
     ⟨(blockIndex 64), (blockIndex 130), mark64, mark130, template297, [
       (EN.Certificate.SharedKeys.v24466, maskMove340), (EN.Certificate.SharedKeys.v27454,
       maskMove920)]⟩,
     ⟨(blockIndex 64), (blockIndex 131), mark64, mark131, template297, [
       (EN.Certificate.SharedKeys.v24472, maskMove340), (EN.Certificate.SharedKeys.v27448,
       maskMove921)]⟩,
     ⟨(blockIndex 64), (blockIndex 132), mark64, mark132, template297, [
       (EN.Certificate.SharedKeys.v24478, maskMove341), (EN.Certificate.SharedKeys.v27459,
       maskMove921)]⟩,
     ⟨(blockIndex 64), (blockIndex 133), mark64, mark133, template298, [
       (EN.Certificate.SharedKeys.v24694, maskMove346), (EN.Certificate.SharedKeys.v27498,
       maskMove924)]⟩,
     ⟨(blockIndex 64), (blockIndex 134), mark64, mark134, template298, [
       (EN.Certificate.SharedKeys.v24688, maskMove346), (EN.Certificate.SharedKeys.v27502,
       maskMove924)]⟩,
     ⟨(blockIndex 64), (blockIndex 135), mark64, mark135, template298, [
       (EN.Certificate.SharedKeys.v24681, maskMove346), (EN.Certificate.SharedKeys.v27472,
       maskMove924)]⟩,
     ⟨(blockIndex 64), (blockIndex 136), mark64, mark136, template298, [
       (EN.Certificate.SharedKeys.v24706, maskMove346), (EN.Certificate.SharedKeys.v27508,
       maskMove924)]⟩,
     ⟨(blockIndex 64), (blockIndex 137), mark64, mark137, template298, [
       (EN.Certificate.SharedKeys.v24699, maskMove346), (EN.Certificate.SharedKeys.v27505,
       maskMove924)]⟩,
     ⟨(blockIndex 64), (blockIndex 138), mark64, mark138, template298, [
       (EN.Certificate.SharedKeys.v24703, maskMove346), (EN.Certificate.SharedKeys.v27480,
       maskMove924)]⟩,
     ⟨(blockIndex 64), (blockIndex 139), mark64, mark139, template298, [
       (EN.Certificate.SharedKeys.v24709, maskMove346), (EN.Certificate.SharedKeys.v27493,
       maskMove924)]⟩,
     ⟨(blockIndex 64), (blockIndex 140), mark64, mark140, template299, [
       (EN.Certificate.SharedKeys.v18926, maskMove352), (EN.Certificate.SharedKeys.v27451,
       maskMove930)]⟩,
     ⟨(blockIndex 64), (blockIndex 141), mark64, mark141, template299, [
       (EN.Certificate.SharedKeys.v18928, maskMove352), (EN.Certificate.SharedKeys.v27463,
       maskMove930)]⟩,
     ⟨(blockIndex 64), (blockIndex 142), mark64, mark142, template299, [
       (EN.Certificate.SharedKeys.v18927, maskMove352), (EN.Certificate.SharedKeys.v27457,
       maskMove930)]⟩,
     ⟨(blockIndex 64), (blockIndex 143), mark64, mark143, template299, [
       (EN.Certificate.SharedKeys.v18921, maskMove352), (EN.Certificate.SharedKeys.v27462,
       maskMove929)]⟩,
     ⟨(blockIndex 64), (blockIndex 144), mark64, mark144, template299, [
       (EN.Certificate.SharedKeys.v18926, maskMove353), (EN.Certificate.SharedKeys.v27447,
       maskMove930)]⟩,
     ⟨(blockIndex 64), (blockIndex 145), mark64, mark145, template299, [
       (EN.Certificate.SharedKeys.v18928, maskMove353), (EN.Certificate.SharedKeys.v27452,
       maskMove929)]⟩,
     ⟨(blockIndex 64), (blockIndex 146), mark64, mark146, template300, [
       (EN.Certificate.SharedKeys.v22661, maskMove356), (EN.Certificate.SharedKeys.v27546,
       maskMove935)]⟩,
     ⟨(blockIndex 64), (blockIndex 147), mark64, mark147, template300, [
       (EN.Certificate.SharedKeys.v22664, maskMove356), (EN.Certificate.SharedKeys.v27547,
       maskMove935)]⟩,
     ⟨(blockIndex 64), (blockIndex 148), mark64, mark148, template300, [
       (EN.Certificate.SharedKeys.v22663, maskMove356), (EN.Certificate.SharedKeys.v27515,
       maskMove935)]⟩,
     ⟨(blockIndex 64), (blockIndex 149), mark64, mark149, template300, [
       (EN.Certificate.SharedKeys.v22662, maskMove356), (EN.Certificate.SharedKeys.v27548,
       maskMove935)]⟩,
     ⟨(blockIndex 64), (blockIndex 150), mark64, mark150, template300, [
       (EN.Certificate.SharedKeys.v22655, maskMove356), (EN.Certificate.SharedKeys.v27541,
       maskMove935)]⟩,
     ⟨(blockIndex 64), (blockIndex 151), mark64, mark151, template300, [
       (EN.Certificate.SharedKeys.v22661, maskMove357), (EN.Certificate.SharedKeys.v27523,
       maskMove935)]⟩,
     ⟨(blockIndex 64), (blockIndex 152), mark64, mark152, template300, [
       (EN.Certificate.SharedKeys.v22664, maskMove357), (EN.Certificate.SharedKeys.v27530,
       maskMove935)]⟩,
     ⟨(blockIndex 64), (blockIndex 153), mark64, mark153, template301, [
       (EN.Certificate.SharedKeys.v25966, maskMove371), (EN.Certificate.SharedKeys.v27629,
       maskMove947)]⟩,
     ⟨(blockIndex 64), (blockIndex 154), mark64, mark154, template301, [
       (EN.Certificate.SharedKeys.v25968, maskMove371), (EN.Certificate.SharedKeys.v27632,
       maskMove947)]⟩,
     ⟨(blockIndex 64), (blockIndex 155), mark64, mark155, template301, [
       (EN.Certificate.SharedKeys.v25967, maskMove371), (EN.Certificate.SharedKeys.v27633,
       maskMove948)]⟩,
     ⟨(blockIndex 64), (blockIndex 156), mark64, mark156, template301, [
       (EN.Certificate.SharedKeys.v25959, maskMove371), (EN.Certificate.SharedKeys.v27627,
       maskMove948)]⟩,
     ⟨(blockIndex 64), (blockIndex 157), mark64, mark157, template301, [
       (EN.Certificate.SharedKeys.v25967, maskMove370), (EN.Certificate.SharedKeys.v27617,
       maskMove947)]⟩,
     ⟨(blockIndex 64), (blockIndex 158), mark64, mark158, template301, [
       (EN.Certificate.SharedKeys.v25965, maskMove371), (EN.Certificate.SharedKeys.v27615,
       maskMove948)]⟩,
     ⟨(blockIndex 64), (blockIndex 159), mark64, mark159, template301, [
       (EN.Certificate.SharedKeys.v25966, maskMove370), (EN.Certificate.SharedKeys.v27622,
       maskMove948)]⟩,
     ⟨(blockIndex 64), (blockIndex 160), mark64, mark160, template302, [
       (EN.Certificate.SharedKeys.v26511, maskMove373), (EN.Certificate.SharedKeys.v27678,
       maskMove950)]⟩] (by checked_rfl)

end Representatives7008

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7040


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 161), mark64, mark161, template302, [
      (EN.Certificate.SharedKeys.v26512, maskMove373), (EN.Certificate.SharedKeys.v27682,
      maskMove950)]⟩,
     ⟨(blockIndex 64), (blockIndex 162), mark64, mark162, template302, [
       (EN.Certificate.SharedKeys.v26507, maskMove373), (EN.Certificate.SharedKeys.v27643,
       maskMove950)]⟩,
     ⟨(blockIndex 64), (blockIndex 163), mark64, mark163, template302, [
       (EN.Certificate.SharedKeys.v26513, maskMove373), (EN.Certificate.SharedKeys.v27688,
       maskMove950)]⟩,
     ⟨(blockIndex 64), (blockIndex 164), mark64, mark164, template302, [
       (EN.Certificate.SharedKeys.v26498, maskMove373), (EN.Certificate.SharedKeys.v27685,
       maskMove950)]⟩,
     ⟨(blockIndex 64), (blockIndex 165), mark64, mark165, template302, [
       (EN.Certificate.SharedKeys.v26509, maskMove373), (EN.Certificate.SharedKeys.v27652,
       maskMove950)]⟩,
     ⟨(blockIndex 64), (blockIndex 166), mark64, mark166, template302, [
       (EN.Certificate.SharedKeys.v26508, maskMove373), (EN.Certificate.SharedKeys.v27660,
       maskMove950)]⟩,
     ⟨(blockIndex 64), (blockIndex 167), mark64, mark167, template302, [
       (EN.Certificate.SharedKeys.v26510, maskMove373), (EN.Certificate.SharedKeys.v27673,
       maskMove950)]⟩,
     ⟨(blockIndex 64), (blockIndex 168), mark64, mark168, template303, [
       (EN.Certificate.SharedKeys.v18208, maskMove490), (EN.Certificate.SharedKeys.v27412,
       maskMove1063)]⟩,
     ⟨(blockIndex 64), (blockIndex 169), mark64, mark169, template303, [
       (EN.Certificate.SharedKeys.v18208, maskMove489), (EN.Certificate.SharedKeys.v27414,
       maskMove1063)]⟩,
     ⟨(blockIndex 64), (blockIndex 170), mark64, mark170, template303, [
       (EN.Certificate.SharedKeys.v18209, maskMove490), (EN.Certificate.SharedKeys.v27413,
       maskMove1063)]⟩,
     ⟨(blockIndex 64), (blockIndex 171), mark64, mark171, template303, [
       (EN.Certificate.SharedKeys.v18202, maskMove489), (EN.Certificate.SharedKeys.v27404,
       maskMove1063)]⟩,
     ⟨(blockIndex 64), (blockIndex 172), mark64, mark172, template303, [
       (EN.Certificate.SharedKeys.v18202, maskMove490), (EN.Certificate.SharedKeys.v27400,
       maskMove1063)]⟩,
     ⟨(blockIndex 64), (blockIndex 173), mark64, mark173, template303, [
       (EN.Certificate.SharedKeys.v18209, maskMove489), (EN.Certificate.SharedKeys.v27406,
       maskMove1062)]⟩,
     ⟨(blockIndex 64), (blockIndex 174), mark64, mark174, template304, [
       (EN.Certificate.SharedKeys.v22161, maskMove495), (EN.Certificate.SharedKeys.v27438,
       maskMove1065)]⟩,
     ⟨(blockIndex 64), (blockIndex 175), mark64, mark175, template304, [
       (EN.Certificate.SharedKeys.v22164, maskMove495), (EN.Certificate.SharedKeys.v27441,
       maskMove1065)]⟩,
     ⟨(blockIndex 64), (blockIndex 176), mark64, mark176, template304, [
       (EN.Certificate.SharedKeys.v22163, maskMove495), (EN.Certificate.SharedKeys.v27426,
       maskMove1065)]⟩,
     ⟨(blockIndex 64), (blockIndex 177), mark64, mark177, template304, [
       (EN.Certificate.SharedKeys.v22162, maskMove495), (EN.Certificate.SharedKeys.v27442,
       maskMove1066)]⟩,
     ⟨(blockIndex 64), (blockIndex 178), mark64, mark178, template304, [
       (EN.Certificate.SharedKeys.v22154, maskMove495), (EN.Certificate.SharedKeys.v27436,
       maskMove1066)]⟩,
     ⟨(blockIndex 64), (blockIndex 179), mark64, mark179, template304, [
       (EN.Certificate.SharedKeys.v22147, maskMove495), (EN.Certificate.SharedKeys.v27424,
       maskMove1066)]⟩,
     ⟨(blockIndex 64), (blockIndex 180), mark64, mark180, template304, [
       (EN.Certificate.SharedKeys.v22165, maskMove495), (EN.Certificate.SharedKeys.v27431,
       maskMove1066)]⟩,
     ⟨(blockIndex 64), (blockIndex 181), mark64, mark181, template305, [
       (EN.Certificate.SharedKeys.v25629, maskMove504), (EN.Certificate.SharedKeys.v27543,
       maskMove1077)]⟩,
     ⟨(blockIndex 64), (blockIndex 182), mark64, mark182, template305, [
       (EN.Certificate.SharedKeys.v25629, maskMove503), (EN.Certificate.SharedKeys.v27547,
       maskMove1077)]⟩,
     ⟨(blockIndex 64), (blockIndex 183), mark64, mark183, template305, [
       (EN.Certificate.SharedKeys.v25631, maskMove503), (EN.Certificate.SharedKeys.v27553,
       maskMove1077)]⟩,
     ⟨(blockIndex 64), (blockIndex 184), mark64, mark184, template305, [
       (EN.Certificate.SharedKeys.v25622, maskMove503), (EN.Certificate.SharedKeys.v27550,
       maskMove1077)]⟩,
     ⟨(blockIndex 64), (blockIndex 185), mark64, mark185, template305, [
       (EN.Certificate.SharedKeys.v25630, maskMove503), (EN.Certificate.SharedKeys.v27525,
       maskMove1077)]⟩,
     ⟨(blockIndex 64), (blockIndex 186), mark64, mark186, template305, [
       (EN.Certificate.SharedKeys.v25622, maskMove504), (EN.Certificate.SharedKeys.v27517,
       maskMove1077)]⟩,
     ⟨(blockIndex 64), (blockIndex 187), mark64, mark187, template305, [
       (EN.Certificate.SharedKeys.v25631, maskMove504), (EN.Certificate.SharedKeys.v27538,
       maskMove1077)]⟩,
     ⟨(blockIndex 64), (blockIndex 188), mark64, mark188, template306, [
       (EN.Certificate.SharedKeys.v25757, maskMove511), (EN.Certificate.SharedKeys.v27598,
       maskMove1079)]⟩,
     ⟨(blockIndex 64), (blockIndex 189), mark64, mark189, template306, [
       (EN.Certificate.SharedKeys.v25758, maskMove511), (EN.Certificate.SharedKeys.v27602,
       maskMove1079)]⟩,
     ⟨(blockIndex 64), (blockIndex 190), mark64, mark190, template306, [
       (EN.Certificate.SharedKeys.v25756, maskMove511), (EN.Certificate.SharedKeys.v27563,
       maskMove1079)]⟩,
     ⟨(blockIndex 64), (blockIndex 191), mark64, mark191, template306, [
       (EN.Certificate.SharedKeys.v25761, maskMove511), (EN.Certificate.SharedKeys.v27608,
       maskMove1079)]⟩,
     ⟨(blockIndex 64), (blockIndex 192), mark64, mark192, template306, [
       (EN.Certificate.SharedKeys.v25748, maskMove511), (EN.Certificate.SharedKeys.v27605,
       maskMove1079)]⟩] (by checked_rfl)

end Representatives7040

namespace Representatives7072


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 193), mark64, mark193, template306, [
      (EN.Certificate.SharedKeys.v25759, maskMove511), (EN.Certificate.SharedKeys.v27580,
      maskMove1079)]⟩,
     ⟨(blockIndex 64), (blockIndex 194), mark64, mark194, template306, [
       (EN.Certificate.SharedKeys.v25740, maskMove511), (EN.Certificate.SharedKeys.v27572,
       maskMove1079)]⟩,
     ⟨(blockIndex 64), (blockIndex 195), mark64, mark195, template306, [
       (EN.Certificate.SharedKeys.v25760, maskMove511), (EN.Certificate.SharedKeys.v27593,
       maskMove1079)]⟩,
     ⟨(blockIndex 64), (blockIndex 196), mark64, mark196, template307, [
       (EN.Certificate.SharedKeys.v19034, maskMove556), (EN.Certificate.SharedKeys.v27501,
       maskMove1117)]⟩,
     ⟨(blockIndex 64), (blockIndex 197), mark64, mark197, template307, [
       (EN.Certificate.SharedKeys.v19037, maskMove556), (EN.Certificate.SharedKeys.v27502,
       maskMove1117)]⟩,
     ⟨(blockIndex 64), (blockIndex 198), mark64, mark198, template307, [
       (EN.Certificate.SharedKeys.v19035, maskMove556), (EN.Certificate.SharedKeys.v27503,
       maskMove1117)]⟩,
     ⟨(blockIndex 64), (blockIndex 199), mark64, mark199, template307, [
       (EN.Certificate.SharedKeys.v19026, maskMove556), (EN.Certificate.SharedKeys.v27496,
       maskMove1117)]⟩,
     ⟨(blockIndex 64), (blockIndex 200), mark64, mark200, template307, [
       (EN.Certificate.SharedKeys.v19033, maskMove556), (EN.Certificate.SharedKeys.v27478,
       maskMove1117)]⟩,
     ⟨(blockIndex 64), (blockIndex 201), mark64, mark201, template307, [
       (EN.Certificate.SharedKeys.v19019, maskMove556), (EN.Certificate.SharedKeys.v27470,
       maskMove1117)]⟩,
     ⟨(blockIndex 64), (blockIndex 202), mark64, mark202, template307, [
       (EN.Certificate.SharedKeys.v19036, maskMove556), (EN.Certificate.SharedKeys.v27485,
       maskMove1117)]⟩,
     ⟨(blockIndex 64), (blockIndex 203), mark64, mark203, template308, [
       (EN.Certificate.SharedKeys.v22728, maskMove559), (EN.Certificate.SharedKeys.v27601,
       maskMove1119)]⟩,
     ⟨(blockIndex 64), (blockIndex 204), mark64, mark204, template308, [
       (EN.Certificate.SharedKeys.v22732, maskMove559), (EN.Certificate.SharedKeys.v27602,
       maskMove1119)]⟩,
     ⟨(blockIndex 64), (blockIndex 205), mark64, mark205, template308, [
       (EN.Certificate.SharedKeys.v22730, maskMove559), (EN.Certificate.SharedKeys.v27570,
       maskMove1119)]⟩,
     ⟨(blockIndex 64), (blockIndex 206), mark64, mark206, template308, [
       (EN.Certificate.SharedKeys.v22729, maskMove559), (EN.Certificate.SharedKeys.v27603,
       maskMove1119)]⟩,
     ⟨(blockIndex 64), (blockIndex 207), mark64, mark207, template308, [
       (EN.Certificate.SharedKeys.v22719, maskMove559), (EN.Certificate.SharedKeys.v27596,
       maskMove1119)]⟩,
     ⟨(blockIndex 64), (blockIndex 208), mark64, mark208, template308, [
       (EN.Certificate.SharedKeys.v22727, maskMove559), (EN.Certificate.SharedKeys.v27578,
       maskMove1119)]⟩,
     ⟨(blockIndex 64), (blockIndex 209), mark64, mark209, template308, [
       (EN.Certificate.SharedKeys.v22711, maskMove559), (EN.Certificate.SharedKeys.v27561,
       maskMove1119)]⟩,
     ⟨(blockIndex 64), (blockIndex 210), mark64, mark210, template308, [
       (EN.Certificate.SharedKeys.v22731, maskMove559), (EN.Certificate.SharedKeys.v27585,
       maskMove1119)]⟩,
     ⟨(blockIndex 64), (blockIndex 211), mark64, mark211, template309, [
       (EN.Certificate.SharedKeys.v26003, maskMove568), (EN.Certificate.SharedKeys.v27681,
       maskMove1127)]⟩,
     ⟨(blockIndex 64), (blockIndex 212), mark64, mark212, template309, [
       (EN.Certificate.SharedKeys.v26005, maskMove568), (EN.Certificate.SharedKeys.v27682,
       maskMove1127)]⟩,
     ⟨(blockIndex 64), (blockIndex 213), mark64, mark213, template309, [
       (EN.Certificate.SharedKeys.v26004, maskMove568), (EN.Certificate.SharedKeys.v27683,
       maskMove1127)]⟩,
     ⟨(blockIndex 64), (blockIndex 214), mark64, mark214, template309, [
       (EN.Certificate.SharedKeys.v25992, maskMove568), (EN.Certificate.SharedKeys.v27676,
       maskMove1127)]⟩,
     ⟨(blockIndex 64), (blockIndex 215), mark64, mark215, template309, [
       (EN.Certificate.SharedKeys.v26002, maskMove568), (EN.Certificate.SharedKeys.v27658,
       maskMove1127)]⟩,
     ⟨(blockIndex 64), (blockIndex 216), mark64, mark216, template309, [
       (EN.Certificate.SharedKeys.v26000, maskMove568), (EN.Certificate.SharedKeys.v27650,
       maskMove1127)]⟩,
     ⟨(blockIndex 64), (blockIndex 217), mark64, mark217, template309, [
       (EN.Certificate.SharedKeys.v25984, maskMove568), (EN.Certificate.SharedKeys.v27641,
       maskMove1127)]⟩,
     ⟨(blockIndex 64), (blockIndex 218), mark64, mark218, template309, [
       (EN.Certificate.SharedKeys.v26001, maskMove568), (EN.Certificate.SharedKeys.v27665,
       maskMove1127)]⟩,
     ⟨(blockIndex 64), (blockIndex 219), mark64, mark219, template310, [
       (EN.Certificate.SharedKeys.v26566, maskMove570), (EN.Certificate.SharedKeys.v27720,
       maskMove1130)]⟩,
     ⟨(blockIndex 64), (blockIndex 220), mark64, mark220, template310, [
       (EN.Certificate.SharedKeys.v26567, maskMove570), (EN.Certificate.SharedKeys.v27723,
       maskMove1130)]⟩,
     ⟨(blockIndex 64), (blockIndex 221), mark64, mark221, template310, [
       (EN.Certificate.SharedKeys.v26562, maskMove570), (EN.Certificate.SharedKeys.v27699,
       maskMove1130)]⟩,
     ⟨(blockIndex 64), (blockIndex 222), mark64, mark222, template310, [
       (EN.Certificate.SharedKeys.v26568, maskMove570), (EN.Certificate.SharedKeys.v27724,
       maskMove1131)]⟩,
     ⟨(blockIndex 64), (blockIndex 223), mark64, mark223, template310, [
       (EN.Certificate.SharedKeys.v26553, maskMove570), (EN.Certificate.SharedKeys.v27718,
       maskMove1131)]⟩,
     ⟨(blockIndex 64), (blockIndex 224), mark64, mark224, template310, [
       (EN.Certificate.SharedKeys.v26564, maskMove570), (EN.Certificate.SharedKeys.v27708,
       maskMove1130)]⟩] (by checked_rfl)

end Representatives7072

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7104


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 64), (blockIndex 225), mark64, mark225, template310, [
      (EN.Certificate.SharedKeys.v26563, maskMove570), (EN.Certificate.SharedKeys.v27706,
      maskMove1131)]⟩,
     ⟨(blockIndex 64), (blockIndex 226), mark64, mark226, template310, [
       (EN.Certificate.SharedKeys.v26544, maskMove570), (EN.Certificate.SharedKeys.v27697,
       maskMove1131)]⟩,
     ⟨(blockIndex 64), (blockIndex 227), mark64, mark227, template310, [
       (EN.Certificate.SharedKeys.v26565, maskMove570), (EN.Certificate.SharedKeys.v27713,
       maskMove1131)]⟩,
     ⟨(blockIndex 65), (blockIndex 65), mark65, mark65, template311, [
       (EN.Certificate.SharedKeys.v17111, maskMove206), (EN.Certificate.SharedKeys.v22335,
       maskMove772)]⟩,
     ⟨(blockIndex 65), (blockIndex 66), mark65, mark66, template311, [
       (EN.Certificate.SharedKeys.v17113, maskMove206), (EN.Certificate.SharedKeys.v22336,
       maskMove772)]⟩,
     ⟨(blockIndex 65), (blockIndex 67), mark65, mark67, template311, [
       (EN.Certificate.SharedKeys.v17112, maskMove207), (EN.Certificate.SharedKeys.v22328,
       maskMove773)]⟩,
     ⟨(blockIndex 65), (blockIndex 68), mark65, mark68, template311, [
       (EN.Certificate.SharedKeys.v17116, maskMove206), (EN.Certificate.SharedKeys.v22338,
       maskMove772)]⟩,
     ⟨(blockIndex 65), (blockIndex 69), mark65, mark69, template311, [
       (EN.Certificate.SharedKeys.v17114, maskMove206), (EN.Certificate.SharedKeys.v22337,
       maskMove772)]⟩,
     ⟨(blockIndex 65), (blockIndex 70), mark65, mark70, template311, [
       (EN.Certificate.SharedKeys.v17115, maskMove207), (EN.Certificate.SharedKeys.v22339,
       maskMove773)]⟩,
     ⟨(blockIndex 65), (blockIndex 71), mark65, mark71, template312, [
       (EN.Certificate.SharedKeys.v18612, maskMove210), (EN.Certificate.SharedKeys.v22892,
       maskMove776)]⟩,
     ⟨(blockIndex 65), (blockIndex 72), mark65, mark72, template312, [
       (EN.Certificate.SharedKeys.v18614, maskMove210), (EN.Certificate.SharedKeys.v22893,
       maskMove776)]⟩,
     ⟨(blockIndex 65), (blockIndex 73), mark65, mark73, template312, [
       (EN.Certificate.SharedKeys.v18619, maskMove210), (EN.Certificate.SharedKeys.v22895,
       maskMove776)]⟩,
     ⟨(blockIndex 65), (blockIndex 74), mark65, mark74, template312, [
       (EN.Certificate.SharedKeys.v18615, maskMove210), (EN.Certificate.SharedKeys.v22894,
       maskMove776)]⟩,
     ⟨(blockIndex 65), (blockIndex 75), mark65, mark75, template312, [
       (EN.Certificate.SharedKeys.v18618, maskMove210), (EN.Certificate.SharedKeys.v22894,
       maskMove777)]⟩,
     ⟨(blockIndex 65), (blockIndex 76), mark65, mark76, template312, [
       (EN.Certificate.SharedKeys.v18616, maskMove210), (EN.Certificate.SharedKeys.v22896,
       maskMove776)]⟩,
     ⟨(blockIndex 65), (blockIndex 77), mark65, mark77, template313, [
       (EN.Certificate.SharedKeys.v18715, maskMove213), (EN.Certificate.SharedKeys.v22974,
       maskMove779)]⟩,
     ⟨(blockIndex 65), (blockIndex 78), mark65, mark78, template313, [
       (EN.Certificate.SharedKeys.v18717, maskMove213), (EN.Certificate.SharedKeys.v22975,
       maskMove779)]⟩,
     ⟨(blockIndex 65), (blockIndex 79), mark65, mark79, template313, [
       (EN.Certificate.SharedKeys.v18710, maskMove213), (EN.Certificate.SharedKeys.v22957,
       maskMove779)]⟩,
     ⟨(blockIndex 65), (blockIndex 80), mark65, mark80, template313, [
       (EN.Certificate.SharedKeys.v18722, maskMove213), (EN.Certificate.SharedKeys.v22978,
       maskMove779)]⟩,
     ⟨(blockIndex 65), (blockIndex 81), mark65, mark81, template313, [
       (EN.Certificate.SharedKeys.v18718, maskMove213), (EN.Certificate.SharedKeys.v22977,
       maskMove779)]⟩,
     ⟨(blockIndex 65), (blockIndex 82), mark65, mark82, template313, [
       (EN.Certificate.SharedKeys.v18721, maskMove213), (EN.Certificate.SharedKeys.v22976,
       maskMove779)]⟩,
     ⟨(blockIndex 65), (blockIndex 83), mark65, mark83, template313, [
       (EN.Certificate.SharedKeys.v18719, maskMove213), (EN.Certificate.SharedKeys.v22979,
       maskMove779)]⟩,
     ⟨(blockIndex 65), (blockIndex 84), mark65, mark84, template314, [
       (EN.Certificate.SharedKeys.v18962, maskMove221), (EN.Certificate.SharedKeys.v26061,
       maskMove790)]⟩,
     ⟨(blockIndex 65), (blockIndex 85), mark65, mark85, template314, [
       (EN.Certificate.SharedKeys.v18964, maskMove221), (EN.Certificate.SharedKeys.v26063,
       maskMove790)]⟩,
     ⟨(blockIndex 65), (blockIndex 86), mark65, mark86, template314, [
       (EN.Certificate.SharedKeys.v18967, maskMove221), (EN.Certificate.SharedKeys.v26069,
       maskMove790)]⟩,
     ⟨(blockIndex 65), (blockIndex 87), mark65, mark87, template314, [
       (EN.Certificate.SharedKeys.v18965, maskMove221), (EN.Certificate.SharedKeys.v26065,
       maskMove790)]⟩,
     ⟨(blockIndex 65), (blockIndex 88), mark65, mark88, template314, [
       (EN.Certificate.SharedKeys.v18967, maskMove222), (EN.Certificate.SharedKeys.v26067,
       maskMove790)]⟩,
     ⟨(blockIndex 65), (blockIndex 89), mark65, mark89, template314, [
       (EN.Certificate.SharedKeys.v18965, maskMove222), (EN.Certificate.SharedKeys.v26064,
       maskMove790)]⟩,
     ⟨(blockIndex 65), (blockIndex 90), mark65, mark90, template315, [
       (EN.Certificate.SharedKeys.v19098, maskMove224), (EN.Certificate.SharedKeys.v26171,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 91), mark65, mark91, template315, [
       (EN.Certificate.SharedKeys.v19101, maskMove224), (EN.Certificate.SharedKeys.v26173,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 92), mark65, mark92, template315, [
       (EN.Certificate.SharedKeys.v19099, maskMove224), (EN.Certificate.SharedKeys.v26162,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 93), mark65, mark93, template315, [
       (EN.Certificate.SharedKeys.v19106, maskMove224), (EN.Certificate.SharedKeys.v26179,
       maskMove792)]⟩] (by checked_rfl)

end Representatives7104

namespace Representatives7136


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 94), mark65, mark94, template315, [
      (EN.Certificate.SharedKeys.v19103, maskMove224), (EN.Certificate.SharedKeys.v26175,
      maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 95), mark65, mark95, template315, [
       (EN.Certificate.SharedKeys.v19105, maskMove224), (EN.Certificate.SharedKeys.v26177,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 96), mark65, mark96, template315, [
       (EN.Certificate.SharedKeys.v19102, maskMove224), (EN.Certificate.SharedKeys.v26174,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 97), mark65, mark97, template316, [
       (EN.Certificate.SharedKeys.v22885, maskMove233), (EN.Certificate.SharedKeys.v26983,
       maskMove803)]⟩,
     ⟨(blockIndex 65), (blockIndex 98), mark65, mark98, template316, [
       (EN.Certificate.SharedKeys.v22887, maskMove233), (EN.Certificate.SharedKeys.v26985,
       maskMove803)]⟩,
     ⟨(blockIndex 65), (blockIndex 99), mark65, mark99, template316, [
       (EN.Certificate.SharedKeys.v22891, maskMove233), (EN.Certificate.SharedKeys.v26992,
       maskMove803)]⟩,
     ⟨(blockIndex 65), (blockIndex 100), mark65, mark100, template316, [
       (EN.Certificate.SharedKeys.v22888, maskMove233), (EN.Certificate.SharedKeys.v26990,
       maskMove803)]⟩,
     ⟨(blockIndex 65), (blockIndex 101), mark65, mark101, template316, [
       (EN.Certificate.SharedKeys.v22890, maskMove233), (EN.Certificate.SharedKeys.v26987,
       maskMove803)]⟩,
     ⟨(blockIndex 65), (blockIndex 102), mark65, mark102, template316, [
       (EN.Certificate.SharedKeys.v22891, maskMove234), (EN.Certificate.SharedKeys.v26988,
       maskMove803)]⟩,
     ⟨(blockIndex 65), (blockIndex 103), mark65, mark103, template316, [
       (EN.Certificate.SharedKeys.v22888, maskMove234), (EN.Certificate.SharedKeys.v26986,
       maskMove803)]⟩,
     ⟨(blockIndex 65), (blockIndex 104), mark65, mark104, template317, [
       (EN.Certificate.SharedKeys.v22965, maskMove237), (EN.Certificate.SharedKeys.v27021,
       maskMove806)]⟩,
     ⟨(blockIndex 65), (blockIndex 105), mark65, mark105, template317, [
       (EN.Certificate.SharedKeys.v22967, maskMove237), (EN.Certificate.SharedKeys.v27023,
       maskMove806)]⟩,
     ⟨(blockIndex 65), (blockIndex 106), mark65, mark106, template317, [
       (EN.Certificate.SharedKeys.v22956, maskMove237), (EN.Certificate.SharedKeys.v27015,
       maskMove806)]⟩,
     ⟨(blockIndex 65), (blockIndex 107), mark65, mark107, template317, [
       (EN.Certificate.SharedKeys.v22973, maskMove237), (EN.Certificate.SharedKeys.v27030,
       maskMove806)]⟩,
     ⟨(blockIndex 65), (blockIndex 108), mark65, mark108, template317, [
       (EN.Certificate.SharedKeys.v22969, maskMove237), (EN.Certificate.SharedKeys.v27028,
       maskMove806)]⟩,
     ⟨(blockIndex 65), (blockIndex 109), mark65, mark109, template317, [
       (EN.Certificate.SharedKeys.v22971, maskMove237), (EN.Certificate.SharedKeys.v27025,
       maskMove806)]⟩,
     ⟨(blockIndex 65), (blockIndex 110), mark65, mark110, template317, [
       (EN.Certificate.SharedKeys.v22972, maskMove237), (EN.Certificate.SharedKeys.v27026,
       maskMove806)]⟩,
     ⟨(blockIndex 65), (blockIndex 111), mark65, mark111, template317, [
       (EN.Certificate.SharedKeys.v22968, maskMove237), (EN.Certificate.SharedKeys.v27024,
       maskMove806)]⟩,
     ⟨(blockIndex 65), (blockIndex 121), mark65, mark121, template318, [
       (EN.Certificate.SharedKeys.v24549, maskMove333), (EN.Certificate.SharedKeys.v27534,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 122), mark65, mark122, template318, [
       (EN.Certificate.SharedKeys.v24545, maskMove333), (EN.Certificate.SharedKeys.v27528,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 123), mark65, mark123, template318, [
       (EN.Certificate.SharedKeys.v24545, maskMove334), (EN.Certificate.SharedKeys.v27513,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 124), mark65, mark124, template318, [
       (EN.Certificate.SharedKeys.v24553, maskMove333), (EN.Certificate.SharedKeys.v27536,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 125), mark65, mark125, template318, [
       (EN.Certificate.SharedKeys.v24551, maskMove333), (EN.Certificate.SharedKeys.v27535,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 126), mark65, mark126, template318, [
       (EN.Certificate.SharedKeys.v24554, maskMove333), (EN.Certificate.SharedKeys.v27538,
       maskMove917)]⟩,
     ⟨(blockIndex 65), (blockIndex 127), mark65, mark127, template319, [
       (EN.Certificate.SharedKeys.v24864, maskMove342), (EN.Certificate.SharedKeys.v27773,
       maskMove922)]⟩,
     ⟨(blockIndex 65), (blockIndex 128), mark65, mark128, template319, [
       (EN.Certificate.SharedKeys.v24858, maskMove342), (EN.Certificate.SharedKeys.v27767,
       maskMove922)]⟩,
     ⟨(blockIndex 65), (blockIndex 129), mark65, mark129, template319, [
       (EN.Certificate.SharedKeys.v24865, maskMove342), (EN.Certificate.SharedKeys.v27774,
       maskMove922)]⟩,
     ⟨(blockIndex 65), (blockIndex 130), mark65, mark130, template319, [
       (EN.Certificate.SharedKeys.v24861, maskMove344), (EN.Certificate.SharedKeys.v27769,
       maskMove923)]⟩,
     ⟨(blockIndex 65), (blockIndex 131), mark65, mark131, template319, [
       (EN.Certificate.SharedKeys.v24861, maskMove345), (EN.Certificate.SharedKeys.v27762,
       maskMove923)]⟩,
     ⟨(blockIndex 65), (blockIndex 132), mark65, mark132, template319, [
       (EN.Certificate.SharedKeys.v24866, maskMove343), (EN.Certificate.SharedKeys.v27776,
       maskMove922)]⟩,
     ⟨(blockIndex 65), (blockIndex 133), mark65, mark133, template320, [
       (EN.Certificate.SharedKeys.v24910, maskMove347), (EN.Certificate.SharedKeys.v27840,
       maskMove925)]⟩,
     ⟨(blockIndex 65), (blockIndex 134), mark65, mark134, template320, [
       (EN.Certificate.SharedKeys.v24904, maskMove347), (EN.Certificate.SharedKeys.v27833,
       maskMove925)]⟩] (by checked_rfl)

end Representatives7136

end EN.Certificate.ReplayFlagActions.Block325
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock325.B0020 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7168


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 135), mark65, mark135, template320, [
      (EN.Certificate.SharedKeys.v24889, maskMove347), (EN.Certificate.SharedKeys.v27816,
      maskMove925)]⟩,
     ⟨(blockIndex 65), (blockIndex 136), mark65, mark136, template320, [
       (EN.Certificate.SharedKeys.v24913, maskMove347), (EN.Certificate.SharedKeys.v27843,
       maskMove925)]⟩,
     ⟨(blockIndex 65), (blockIndex 137), mark65, mark137, template320, [
       (EN.Certificate.SharedKeys.v24912, maskMove347), (EN.Certificate.SharedKeys.v27842,
       maskMove925)]⟩,
     ⟨(blockIndex 65), (blockIndex 138), mark65, mark138, template320, [
       (EN.Certificate.SharedKeys.v24911, maskMove347), (EN.Certificate.SharedKeys.v27841,
       maskMove925)]⟩,
     ⟨(blockIndex 65), (blockIndex 139), mark65, mark139, template320, [
       (EN.Certificate.SharedKeys.v24914, maskMove347), (EN.Certificate.SharedKeys.v27845,
       maskMove925)]⟩,
     ⟨(blockIndex 65), (blockIndex 140), mark65, mark140, template321, [
       (EN.Certificate.SharedKeys.v27444, maskMove355), (EN.Certificate.SharedKeys.v29660,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 141), mark65, mark141, template321, [
       (EN.Certificate.SharedKeys.v27445, maskMove354), (EN.Certificate.SharedKeys.v29662,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 142), mark65, mark142, template321, [
       (EN.Certificate.SharedKeys.v27446, maskMove355), (EN.Certificate.SharedKeys.v29668,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 143), mark65, mark143, template321, [
       (EN.Certificate.SharedKeys.v27447, maskMove354), (EN.Certificate.SharedKeys.v29666,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 144), mark65, mark144, template321, [
       (EN.Certificate.SharedKeys.v27445, maskMove355), (EN.Certificate.SharedKeys.v29663,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 145), mark65, mark145, template321, [
       (EN.Certificate.SharedKeys.v27448, maskMove355), (EN.Certificate.SharedKeys.v29665,
       maskMove932)]⟩,
     ⟨(blockIndex 65), (blockIndex 146), mark65, mark146, template322, [
       (EN.Certificate.SharedKeys.v27519, maskMove358), (EN.Certificate.SharedKeys.v29682,
       maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 147), mark65, mark147, template322, [
       (EN.Certificate.SharedKeys.v27520, maskMove358), (EN.Certificate.SharedKeys.v29684,
       maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 148), mark65, mark148, template322, [
       (EN.Certificate.SharedKeys.v27511, maskMove358), (EN.Certificate.SharedKeys.v29678,
       maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 149), mark65, mark149, template322, [
       (EN.Certificate.SharedKeys.v27526, maskMove358), (EN.Certificate.SharedKeys.v29690,
       maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 150), mark65, mark150, template322, [
       (EN.Certificate.SharedKeys.v27522, maskMove358), (EN.Certificate.SharedKeys.v29688,
       maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 151), mark65, mark151, template322, [
       (EN.Certificate.SharedKeys.v27524, maskMove358), (EN.Certificate.SharedKeys.v29685,
       maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 152), mark65, mark152, template322, [
       (EN.Certificate.SharedKeys.v27525, maskMove358), (EN.Certificate.SharedKeys.v29687,
       maskMove937)]⟩,
     ⟨(blockIndex 65), (blockIndex 153), mark65, mark153, template323, [
       (EN.Certificate.SharedKeys.v28433, maskMove372), (EN.Certificate.SharedKeys.v29739,
       maskMove949)]⟩,
     ⟨(blockIndex 65), (blockIndex 154), mark65, mark154, template323, [
       (EN.Certificate.SharedKeys.v28435, maskMove372), (EN.Certificate.SharedKeys.v29740,
       maskMove949)]⟩,
     ⟨(blockIndex 65), (blockIndex 155), mark65, mark155, template323, [
       (EN.Certificate.SharedKeys.v28441, maskMove372), (EN.Certificate.SharedKeys.v29742,
       maskMove949)]⟩,
     ⟨(blockIndex 65), (blockIndex 156), mark65, mark156, template323, [
       (EN.Certificate.SharedKeys.v28439, maskMove372), (EN.Certificate.SharedKeys.v29741,
       maskMove949)]⟩,
     ⟨(blockIndex 65), (blockIndex 157), mark65, mark157, template323, [
       (EN.Certificate.SharedKeys.v28436, maskMove372), (EN.Certificate.SharedKeys.v29704,
       maskMove949)]⟩,
     ⟨(blockIndex 65), (blockIndex 158), mark65, mark158, template323, [
       (EN.Certificate.SharedKeys.v28437, maskMove372), (EN.Certificate.SharedKeys.v29721,
       maskMove949)]⟩,
     ⟨(blockIndex 65), (blockIndex 159), mark65, mark159, template323, [
       (EN.Certificate.SharedKeys.v28438, maskMove372), (EN.Certificate.SharedKeys.v29728,
       maskMove949)]⟩,
     ⟨(blockIndex 65), (blockIndex 160), mark65, mark160, template324, [
       (EN.Certificate.SharedKeys.v28488, maskMove374), (EN.Certificate.SharedKeys.v29805,
       maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 161), mark65, mark161, template324, [
       (EN.Certificate.SharedKeys.v28490, maskMove374), (EN.Certificate.SharedKeys.v29806,
       maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 162), mark65, mark162, template324, [
       (EN.Certificate.SharedKeys.v28479, maskMove374), (EN.Certificate.SharedKeys.v29760,
       maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 163), mark65, mark163, template324, [
       (EN.Certificate.SharedKeys.v28496, maskMove374), (EN.Certificate.SharedKeys.v29808,
       maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 164), mark65, mark164, template324, [
       (EN.Certificate.SharedKeys.v28494, maskMove374), (EN.Certificate.SharedKeys.v29807,
       maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 165), mark65, mark165, template324, [
       (EN.Certificate.SharedKeys.v28491, maskMove374), (EN.Certificate.SharedKeys.v29770,
       maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 166), mark65, mark166, template324, [
       (EN.Certificate.SharedKeys.v28492, maskMove374), (EN.Certificate.SharedKeys.v29787,
       maskMove951)]⟩] (by checked_rfl)

end Representatives7168

namespace Representatives7200


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 167), mark65, mark167, template324, [
      (EN.Certificate.SharedKeys.v28493, maskMove374), (EN.Certificate.SharedKeys.v29794,
      maskMove951)]⟩,
     ⟨(blockIndex 65), (blockIndex 168), mark65, mark168, template325, [
       (EN.Certificate.SharedKeys.v24856, maskMove492), (EN.Certificate.SharedKeys.v28442,
       maskMove1064)]⟩,
     ⟨(blockIndex 65), (blockIndex 169), mark65, mark169, template325, [
       (EN.Certificate.SharedKeys.v24857, maskMove491), (EN.Certificate.SharedKeys.v28443,
       maskMove1064)]⟩,
     ⟨(blockIndex 65), (blockIndex 170), mark65, mark170, template325, [
       (EN.Certificate.SharedKeys.v24863, maskMove492), (EN.Certificate.SharedKeys.v28448,
       maskMove1064)]⟩,
     ⟨(blockIndex 65), (blockIndex 171), mark65, mark171, template325, [
       (EN.Certificate.SharedKeys.v24860, maskMove492), (EN.Certificate.SharedKeys.v28447,
       maskMove1064)]⟩,
     ⟨(blockIndex 65), (blockIndex 172), mark65, mark172, template325, [
       (EN.Certificate.SharedKeys.v24859, maskMove492), (EN.Certificate.SharedKeys.v28444,
       maskMove1064)]⟩,
     ⟨(blockIndex 65), (blockIndex 173), mark65, mark173, template325, [
       (EN.Certificate.SharedKeys.v24862, maskMove492), (EN.Certificate.SharedKeys.v28446,
       maskMove1064)]⟩,
     ⟨(blockIndex 65), (blockIndex 174), mark65, mark174, template326, [
       (EN.Certificate.SharedKeys.v24895, maskMove496), (EN.Certificate.SharedKeys.v28497,
       maskMove1067)]⟩,
     ⟨(blockIndex 65), (blockIndex 175), mark65, mark175, template326, [
       (EN.Certificate.SharedKeys.v24896, maskMove496), (EN.Certificate.SharedKeys.v28498,
       maskMove1067)]⟩,
     ⟨(blockIndex 65), (blockIndex 176), mark65, mark176, template326, [
       (EN.Certificate.SharedKeys.v24887, maskMove496), (EN.Certificate.SharedKeys.v28480,
       maskMove1067)]⟩,
     ⟨(blockIndex 65), (blockIndex 177), mark65, mark177, template326, [
       (EN.Certificate.SharedKeys.v24902, maskMove496), (EN.Certificate.SharedKeys.v28503,
       maskMove1067)]⟩,
     ⟨(blockIndex 65), (blockIndex 178), mark65, mark178, template326, [
       (EN.Certificate.SharedKeys.v24899, maskMove496), (EN.Certificate.SharedKeys.v28502,
       maskMove1067)]⟩,
     ⟨(blockIndex 65), (blockIndex 179), mark65, mark179, template326, [
       (EN.Certificate.SharedKeys.v24898, maskMove496), (EN.Certificate.SharedKeys.v28499,
       maskMove1067)]⟩,
     ⟨(blockIndex 65), (blockIndex 180), mark65, mark180, template326, [
       (EN.Certificate.SharedKeys.v24901, maskMove496), (EN.Certificate.SharedKeys.v28501,
       maskMove1067)]⟩,
     ⟨(blockIndex 65), (blockIndex 181), mark65, mark181, template327, [
       (EN.Certificate.SharedKeys.v27290, maskMove510), (EN.Certificate.SharedKeys.v29092,
       maskMove1078)]⟩,
     ⟨(blockIndex 65), (blockIndex 182), mark65, mark182, template327, [
       (EN.Certificate.SharedKeys.v27291, maskMove507), (EN.Certificate.SharedKeys.v29093,
       maskMove1078)]⟩,
     ⟨(blockIndex 65), (blockIndex 183), mark65, mark183, template327, [
       (EN.Certificate.SharedKeys.v27295, maskMove510), (EN.Certificate.SharedKeys.v29099,
       maskMove1078)]⟩,
     ⟨(blockIndex 65), (blockIndex 184), mark65, mark184, template327, [
       (EN.Certificate.SharedKeys.v27293, maskMove509), (EN.Certificate.SharedKeys.v29098,
       maskMove1078)]⟩,
     ⟨(blockIndex 65), (blockIndex 185), mark65, mark185, template327, [
       (EN.Certificate.SharedKeys.v27293, maskMove510), (EN.Certificate.SharedKeys.v29094,
       maskMove1078)]⟩,
     ⟨(blockIndex 65), (blockIndex 186), mark65, mark186, template327, [
       (EN.Certificate.SharedKeys.v27292, maskMove510), (EN.Certificate.SharedKeys.v29095,
       maskMove1078)]⟩,
     ⟨(blockIndex 65), (blockIndex 187), mark65, mark187, template327, [
       (EN.Certificate.SharedKeys.v27294, maskMove510), (EN.Certificate.SharedKeys.v29097,
       maskMove1078)]⟩,
     ⟨(blockIndex 65), (blockIndex 188), mark65, mark188, template328, [
       (EN.Certificate.SharedKeys.v27309, maskMove513), (EN.Certificate.SharedKeys.v29158,
       maskMove1080)]⟩,
     ⟨(blockIndex 65), (blockIndex 189), mark65, mark189, template328, [
       (EN.Certificate.SharedKeys.v27311, maskMove513), (EN.Certificate.SharedKeys.v29159,
       maskMove1080)]⟩,
     ⟨(blockIndex 65), (blockIndex 190), mark65, mark190, template328, [
       (EN.Certificate.SharedKeys.v27303, maskMove513), (EN.Certificate.SharedKeys.v29139,
       maskMove1080)]⟩,
     ⟨(blockIndex 65), (blockIndex 191), mark65, mark191, template328, [
       (EN.Certificate.SharedKeys.v27317, maskMove513), (EN.Certificate.SharedKeys.v29165,
       maskMove1080)]⟩,
     ⟨(blockIndex 65), (blockIndex 192), mark65, mark192, template328, [
       (EN.Certificate.SharedKeys.v27315, maskMove513), (EN.Certificate.SharedKeys.v29164,
       maskMove1080)]⟩,
     ⟨(blockIndex 65), (blockIndex 193), mark65, mark193, template328, [
       (EN.Certificate.SharedKeys.v27313, maskMove513), (EN.Certificate.SharedKeys.v29160,
       maskMove1080)]⟩,
     ⟨(blockIndex 65), (blockIndex 194), mark65, mark194, template328, [
       (EN.Certificate.SharedKeys.v27312, maskMove513), (EN.Certificate.SharedKeys.v29161,
       maskMove1080)]⟩,
     ⟨(blockIndex 65), (blockIndex 195), mark65, mark195, template328, [
       (EN.Certificate.SharedKeys.v27314, maskMove513), (EN.Certificate.SharedKeys.v29163,
       maskMove1080)]⟩,
     ⟨(blockIndex 65), (blockIndex 196), mark65, mark196, template329, [
       (EN.Certificate.SharedKeys.v27757, maskMove557), (EN.Certificate.SharedKeys.v29733,
       maskMove1118)]⟩,
     ⟨(blockIndex 65), (blockIndex 197), mark65, mark197, template329, [
       (EN.Certificate.SharedKeys.v27758, maskMove557), (EN.Certificate.SharedKeys.v29735,
       maskMove1118)]⟩,
     ⟨(blockIndex 65), (blockIndex 198), mark65, mark198, template329, [
       (EN.Certificate.SharedKeys.v27765, maskMove557), (EN.Certificate.SharedKeys.v29738,
       maskMove1118)]⟩] (by checked_rfl)

end Representatives7200

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7232


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 199), mark65, mark199, template329, [
      (EN.Certificate.SharedKeys.v27761, maskMove557), (EN.Certificate.SharedKeys.v29736,
      maskMove1118)]⟩,
     ⟨(blockIndex 65), (blockIndex 200), mark65, mark200, template329, [
       (EN.Certificate.SharedKeys.v27763, maskMove557), (EN.Certificate.SharedKeys.v29712,
       maskMove1118)]⟩,
     ⟨(blockIndex 65), (blockIndex 201), mark65, mark201, template329, [
       (EN.Certificate.SharedKeys.v27760, maskMove557), (EN.Certificate.SharedKeys.v29703,
       maskMove1118)]⟩,
     ⟨(blockIndex 65), (blockIndex 202), mark65, mark202, template329, [
       (EN.Certificate.SharedKeys.v27764, maskMove557), (EN.Certificate.SharedKeys.v29727,
       maskMove1118)]⟩,
     ⟨(blockIndex 65), (blockIndex 203), mark65, mark203, template330, [
       (EN.Certificate.SharedKeys.v27823, maskMove560), (EN.Certificate.SharedKeys.v29799,
       maskMove1120)]⟩,
     ⟨(blockIndex 65), (blockIndex 204), mark65, mark204, template330, [
       (EN.Certificate.SharedKeys.v27824, maskMove560), (EN.Certificate.SharedKeys.v29801,
       maskMove1120)]⟩,
     ⟨(blockIndex 65), (blockIndex 205), mark65, mark205, template330, [
       (EN.Certificate.SharedKeys.v27814, maskMove560), (EN.Certificate.SharedKeys.v29759,
       maskMove1120)]⟩,
     ⟨(blockIndex 65), (blockIndex 206), mark65, mark206, template330, [
       (EN.Certificate.SharedKeys.v27831, maskMove560), (EN.Certificate.SharedKeys.v29804,
       maskMove1120)]⟩,
     ⟨(blockIndex 65), (blockIndex 207), mark65, mark207, template330, [
       (EN.Certificate.SharedKeys.v27827, maskMove560), (EN.Certificate.SharedKeys.v29802,
       maskMove1120)]⟩,
     ⟨(blockIndex 65), (blockIndex 208), mark65, mark208, template330, [
       (EN.Certificate.SharedKeys.v27829, maskMove560), (EN.Certificate.SharedKeys.v29778,
       maskMove1120)]⟩,
     ⟨(blockIndex 65), (blockIndex 209), mark65, mark209, template330, [
       (EN.Certificate.SharedKeys.v27826, maskMove560), (EN.Certificate.SharedKeys.v29769,
       maskMove1120)]⟩,
     ⟨(blockIndex 65), (blockIndex 210), mark65, mark210, template330, [
       (EN.Certificate.SharedKeys.v27830, maskMove560), (EN.Certificate.SharedKeys.v29793,
       maskMove1120)]⟩,
     ⟨(blockIndex 65), (blockIndex 211), mark65, mark211, template331, [
       (EN.Certificate.SharedKeys.v29082, maskMove569), (EN.Certificate.SharedKeys.v29845,
       maskMove1129)]⟩,
     ⟨(blockIndex 65), (blockIndex 212), mark65, mark212, template331, [
       (EN.Certificate.SharedKeys.v29084, maskMove569), (EN.Certificate.SharedKeys.v29847,
       maskMove1129)]⟩,
     ⟨(blockIndex 65), (blockIndex 213), mark65, mark213, template331, [
       (EN.Certificate.SharedKeys.v29091, maskMove569), (EN.Certificate.SharedKeys.v29850,
       maskMove1129)]⟩,
     ⟨(blockIndex 65), (blockIndex 214), mark65, mark214, template331, [
       (EN.Certificate.SharedKeys.v29089, maskMove569), (EN.Certificate.SharedKeys.v29848,
       maskMove1129)]⟩,
     ⟨(blockIndex 65), (blockIndex 215), mark65, mark215, template331, [
       (EN.Certificate.SharedKeys.v29086, maskMove569), (EN.Certificate.SharedKeys.v29826,
       maskMove1128)]⟩,
     ⟨(blockIndex 65), (blockIndex 216), mark65, mark216, template331, [
       (EN.Certificate.SharedKeys.v29087, maskMove569), (EN.Certificate.SharedKeys.v29834,
       maskMove1129)]⟩,
     ⟨(blockIndex 65), (blockIndex 217), mark65, mark217, template331, [
       (EN.Certificate.SharedKeys.v29085, maskMove569), (EN.Certificate.SharedKeys.v29825,
       maskMove1129)]⟩,
     ⟨(blockIndex 65), (blockIndex 218), mark65, mark218, template331, [
       (EN.Certificate.SharedKeys.v29088, maskMove569), (EN.Certificate.SharedKeys.v29841,
       maskMove1129)]⟩,
     ⟨(blockIndex 65), (blockIndex 219), mark65, mark219, template332, [
       (EN.Certificate.SharedKeys.v29148, maskMove571), (EN.Certificate.SharedKeys.v29891,
       maskMove1133)]⟩,
     ⟨(blockIndex 65), (blockIndex 220), mark65, mark220, template332, [
       (EN.Certificate.SharedKeys.v29150, maskMove571), (EN.Certificate.SharedKeys.v29893,
       maskMove1133)]⟩,
     ⟨(blockIndex 65), (blockIndex 221), mark65, mark221, template332, [
       (EN.Certificate.SharedKeys.v29138, maskMove571), (EN.Certificate.SharedKeys.v29862,
       maskMove1133)]⟩,
     ⟨(blockIndex 65), (blockIndex 222), mark65, mark222, template332, [
       (EN.Certificate.SharedKeys.v29157, maskMove571), (EN.Certificate.SharedKeys.v29896,
       maskMove1133)]⟩,
     ⟨(blockIndex 65), (blockIndex 223), mark65, mark223, template332, [
       (EN.Certificate.SharedKeys.v29155, maskMove571), (EN.Certificate.SharedKeys.v29894,
       maskMove1133)]⟩,
     ⟨(blockIndex 65), (blockIndex 224), mark65, mark224, template332, [
       (EN.Certificate.SharedKeys.v29152, maskMove571), (EN.Certificate.SharedKeys.v29872,
       maskMove1132)]⟩,
     ⟨(blockIndex 65), (blockIndex 225), mark65, mark225, template332, [
       (EN.Certificate.SharedKeys.v29153, maskMove571), (EN.Certificate.SharedKeys.v29880,
       maskMove1133)]⟩,
     ⟨(blockIndex 65), (blockIndex 226), mark65, mark226, template332, [
       (EN.Certificate.SharedKeys.v29151, maskMove571), (EN.Certificate.SharedKeys.v29871,
       maskMove1133)]⟩,
     ⟨(blockIndex 65), (blockIndex 227), mark65, mark227, template332, [
       (EN.Certificate.SharedKeys.v29154, maskMove571), (EN.Certificate.SharedKeys.v29887,
       maskMove1133)]⟩,
     ⟨(blockIndex 66), (blockIndex 66), mark66, mark66, template311, [
       (EN.Certificate.SharedKeys.v17124, maskMove206), (EN.Certificate.SharedKeys.v22341,
       maskMove772)]⟩,
     ⟨(blockIndex 66), (blockIndex 67), mark66, mark67, template311, [
       (EN.Certificate.SharedKeys.v17119, maskMove207), (EN.Certificate.SharedKeys.v22329,
       maskMove773)]⟩,
     ⟨(blockIndex 66), (blockIndex 68), mark66, mark68, template311, [
       (EN.Certificate.SharedKeys.v17127, maskMove206), (EN.Certificate.SharedKeys.v22343,
       maskMove772)]⟩] (by checked_rfl)

end Representatives7232

namespace Representatives7264


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 69), mark66, mark69, template311, [
      (EN.Certificate.SharedKeys.v17125, maskMove206), (EN.Certificate.SharedKeys.v22342,
      maskMove772)]⟩,
     ⟨(blockIndex 66), (blockIndex 70), mark66, mark70, template311, [
       (EN.Certificate.SharedKeys.v17126, maskMove207), (EN.Certificate.SharedKeys.v22344,
       maskMove773)]⟩,
     ⟨(blockIndex 66), (blockIndex 71), mark66, mark71, template312, [
       (EN.Certificate.SharedKeys.v18614, maskMove210), (EN.Certificate.SharedKeys.v22893,
       maskMove776)]⟩,
     ⟨(blockIndex 66), (blockIndex 72), mark66, mark72, template312, [
       (EN.Certificate.SharedKeys.v18620, maskMove209), (EN.Certificate.SharedKeys.v22898,
       maskMove776)]⟩,
     ⟨(blockIndex 66), (blockIndex 73), mark66, mark73, template312, [
       (EN.Certificate.SharedKeys.v18623, maskMove209), (EN.Certificate.SharedKeys.v22900,
       maskMove776)]⟩,
     ⟨(blockIndex 66), (blockIndex 74), mark66, mark74, template312, [
       (EN.Certificate.SharedKeys.v18621, maskMove209), (EN.Certificate.SharedKeys.v22899,
       maskMove776)]⟩,
     ⟨(blockIndex 66), (blockIndex 75), mark66, mark75, template312, [
       (EN.Certificate.SharedKeys.v18622, maskMove209), (EN.Certificate.SharedKeys.v22899,
       maskMove777)]⟩,
     ⟨(blockIndex 66), (blockIndex 76), mark66, mark76, template312, [
       (EN.Certificate.SharedKeys.v18622, maskMove210), (EN.Certificate.SharedKeys.v22901,
       maskMove776)]⟩,
     ⟨(blockIndex 66), (blockIndex 77), mark66, mark77, template313, [
       (EN.Certificate.SharedKeys.v18717, maskMove213), (EN.Certificate.SharedKeys.v22975,
       maskMove779)]⟩,
     ⟨(blockIndex 66), (blockIndex 78), mark66, mark78, template313, [
       (EN.Certificate.SharedKeys.v18723, maskMove212), (EN.Certificate.SharedKeys.v22982,
       maskMove779)]⟩,
     ⟨(blockIndex 66), (blockIndex 79), mark66, mark79, template313, [
       (EN.Certificate.SharedKeys.v18711, maskMove212), (EN.Certificate.SharedKeys.v22958,
       maskMove779)]⟩,
     ⟨(blockIndex 66), (blockIndex 80), mark66, mark80, template313, [
       (EN.Certificate.SharedKeys.v18726, maskMove212), (EN.Certificate.SharedKeys.v22985,
       maskMove779)]⟩,
     ⟨(blockIndex 66), (blockIndex 81), mark66, mark81, template313, [
       (EN.Certificate.SharedKeys.v18724, maskMove212), (EN.Certificate.SharedKeys.v22984,
       maskMove779)]⟩,
     ⟨(blockIndex 66), (blockIndex 82), mark66, mark82, template313, [
       (EN.Certificate.SharedKeys.v18725, maskMove212), (EN.Certificate.SharedKeys.v22983,
       maskMove779)]⟩,
     ⟨(blockIndex 66), (blockIndex 83), mark66, mark83, template313, [
       (EN.Certificate.SharedKeys.v18725, maskMove213), (EN.Certificate.SharedKeys.v22986,
       maskMove779)]⟩,
     ⟨(blockIndex 66), (blockIndex 84), mark66, mark84, template314, [
       (EN.Certificate.SharedKeys.v18964, maskMove221), (EN.Certificate.SharedKeys.v26063,
       maskMove790)]⟩,
     ⟨(blockIndex 66), (blockIndex 85), mark66, mark85, template314, [
       (EN.Certificate.SharedKeys.v18973, maskMove221), (EN.Certificate.SharedKeys.v26078,
       maskMove790)]⟩,
     ⟨(blockIndex 66), (blockIndex 86), mark66, mark86, template314, [
       (EN.Certificate.SharedKeys.v18976, maskMove221), (EN.Certificate.SharedKeys.v26084,
       maskMove790)]⟩,
     ⟨(blockIndex 66), (blockIndex 87), mark66, mark87, template314, [
       (EN.Certificate.SharedKeys.v18974, maskMove221), (EN.Certificate.SharedKeys.v26080,
       maskMove790)]⟩,
     ⟨(blockIndex 66), (blockIndex 88), mark66, mark88, template314, [
       (EN.Certificate.SharedKeys.v18976, maskMove222), (EN.Certificate.SharedKeys.v26082,
       maskMove790)]⟩,
     ⟨(blockIndex 66), (blockIndex 89), mark66, mark89, template314, [
       (EN.Certificate.SharedKeys.v18974, maskMove222), (EN.Certificate.SharedKeys.v26079,
       maskMove790)]⟩,
     ⟨(blockIndex 66), (blockIndex 90), mark66, mark90, template315, [
       (EN.Certificate.SharedKeys.v19101, maskMove224), (EN.Certificate.SharedKeys.v26173,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 91), mark66, mark91, template315, [
       (EN.Certificate.SharedKeys.v19122, maskMove224), (EN.Certificate.SharedKeys.v26188,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 92), mark66, mark92, template315, [
       (EN.Certificate.SharedKeys.v19109, maskMove224), (EN.Certificate.SharedKeys.v26164,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 93), mark66, mark93, template315, [
       (EN.Certificate.SharedKeys.v19127, maskMove224), (EN.Certificate.SharedKeys.v26194,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 94), mark66, mark94, template315, [
       (EN.Certificate.SharedKeys.v19124, maskMove224), (EN.Certificate.SharedKeys.v26190,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 95), mark66, mark95, template315, [
       (EN.Certificate.SharedKeys.v19126, maskMove224), (EN.Certificate.SharedKeys.v26192,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 96), mark66, mark96, template315, [
       (EN.Certificate.SharedKeys.v19123, maskMove224), (EN.Certificate.SharedKeys.v26189,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 97), mark66, mark97, template316, [
       (EN.Certificate.SharedKeys.v22887, maskMove233), (EN.Certificate.SharedKeys.v26985,
       maskMove803)]⟩,
     ⟨(blockIndex 66), (blockIndex 98), mark66, mark98, template316, [
       (EN.Certificate.SharedKeys.v22898, maskMove233), (EN.Certificate.SharedKeys.v26993,
       maskMove802)]⟩,
     ⟨(blockIndex 66), (blockIndex 99), mark66, mark99, template316, [
       (EN.Certificate.SharedKeys.v22902, maskMove233), (EN.Certificate.SharedKeys.v26997,
       maskMove802)]⟩,
     ⟨(blockIndex 66), (blockIndex 100), mark66, mark100, template316, [
       (EN.Certificate.SharedKeys.v22899, maskMove233), (EN.Certificate.SharedKeys.v26996,
       maskMove802)]⟩] (by checked_rfl)

end Representatives7264

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7296


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 101), mark66, mark101, template316, [
      (EN.Certificate.SharedKeys.v22901, maskMove233), (EN.Certificate.SharedKeys.v26994,
      maskMove802)]⟩,
     ⟨(blockIndex 66), (blockIndex 102), mark66, mark102, template316, [
       (EN.Certificate.SharedKeys.v22902, maskMove234), (EN.Certificate.SharedKeys.v26995,
       maskMove803)]⟩,
     ⟨(blockIndex 66), (blockIndex 103), mark66, mark103, template316, [
       (EN.Certificate.SharedKeys.v22899, maskMove234), (EN.Certificate.SharedKeys.v26994,
       maskMove803)]⟩,
     ⟨(blockIndex 66), (blockIndex 104), mark66, mark104, template317, [
       (EN.Certificate.SharedKeys.v22967, maskMove237), (EN.Certificate.SharedKeys.v27023,
       maskMove806)]⟩,
     ⟨(blockIndex 66), (blockIndex 105), mark66, mark105, template317, [
       (EN.Certificate.SharedKeys.v22982, maskMove237), (EN.Certificate.SharedKeys.v27031,
       maskMove805)]⟩,
     ⟨(blockIndex 66), (blockIndex 106), mark66, mark106, template317, [
       (EN.Certificate.SharedKeys.v22958, maskMove237), (EN.Certificate.SharedKeys.v27016,
       maskMove805)]⟩,
     ⟨(blockIndex 66), (blockIndex 107), mark66, mark107, template317, [
       (EN.Certificate.SharedKeys.v22988, maskMove237), (EN.Certificate.SharedKeys.v27035,
       maskMove805)]⟩,
     ⟨(blockIndex 66), (blockIndex 108), mark66, mark108, template317, [
       (EN.Certificate.SharedKeys.v22984, maskMove237), (EN.Certificate.SharedKeys.v27034,
       maskMove805)]⟩,
     ⟨(blockIndex 66), (blockIndex 109), mark66, mark109, template317, [
       (EN.Certificate.SharedKeys.v22986, maskMove237), (EN.Certificate.SharedKeys.v27032,
       maskMove805)]⟩,
     ⟨(blockIndex 66), (blockIndex 110), mark66, mark110, template317, [
       (EN.Certificate.SharedKeys.v22987, maskMove237), (EN.Certificate.SharedKeys.v27033,
       maskMove806)]⟩,
     ⟨(blockIndex 66), (blockIndex 111), mark66, mark111, template317, [
       (EN.Certificate.SharedKeys.v22983, maskMove237), (EN.Certificate.SharedKeys.v27032,
       maskMove806)]⟩,
     ⟨(blockIndex 66), (blockIndex 121), mark66, mark121, template318, [
       (EN.Certificate.SharedKeys.v24545, maskMove333), (EN.Certificate.SharedKeys.v27528,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 122), mark66, mark122, template318, [
       (EN.Certificate.SharedKeys.v24543, maskMove331), (EN.Certificate.SharedKeys.v27527,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 123), mark66, mark123, template318, [
       (EN.Certificate.SharedKeys.v24544, maskMove331), (EN.Certificate.SharedKeys.v27512,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 124), mark66, mark124, template318, [
       (EN.Certificate.SharedKeys.v24547, maskMove331), (EN.Certificate.SharedKeys.v27530,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 125), mark66, mark125, template318, [
       (EN.Certificate.SharedKeys.v24546, maskMove331), (EN.Certificate.SharedKeys.v27529,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 126), mark66, mark126, template318, [
       (EN.Certificate.SharedKeys.v24548, maskMove331), (EN.Certificate.SharedKeys.v27532,
       maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 127), mark66, mark127, template319, [
       (EN.Certificate.SharedKeys.v24858, maskMove342), (EN.Certificate.SharedKeys.v27767,
       maskMove922)]⟩,
     ⟨(blockIndex 66), (blockIndex 128), mark66, mark128, template319, [
       (EN.Certificate.SharedKeys.v24856, maskMove342), (EN.Certificate.SharedKeys.v27766,
       maskMove922)]⟩,
     ⟨(blockIndex 66), (blockIndex 130), mark66, mark130, template319, [
       (EN.Certificate.SharedKeys.v24859, maskMove342), (EN.Certificate.SharedKeys.v27768,
       maskMove922)]⟩,
     ⟨(blockIndex 66), (blockIndex 131), mark66, mark131, template319, [
       (EN.Certificate.SharedKeys.v24860, maskMove342), (EN.Certificate.SharedKeys.v27761,
       maskMove923)]⟩,
     ⟨(blockIndex 66), (blockIndex 132), mark66, mark132, template319, [
       (EN.Certificate.SharedKeys.v24863, maskMove342), (EN.Certificate.SharedKeys.v27771,
       maskMove922)]⟩,
     ⟨(blockIndex 66), (blockIndex 133), mark66, mark133, template320, [
       (EN.Certificate.SharedKeys.v24904, maskMove347), (EN.Certificate.SharedKeys.v27833,
       maskMove925)]⟩,
     ⟨(blockIndex 66), (blockIndex 134), mark66, mark134, template320, [
       (EN.Certificate.SharedKeys.v24903, maskMove347), (EN.Certificate.SharedKeys.v27832,
       maskMove925)]⟩,
     ⟨(blockIndex 66), (blockIndex 135), mark66, mark135, template320, [
       (EN.Certificate.SharedKeys.v24888, maskMove347), (EN.Certificate.SharedKeys.v27815,
       maskMove925)]⟩,
     ⟨(blockIndex 66), (blockIndex 136), mark66, mark136, template320, [
       (EN.Certificate.SharedKeys.v24907, maskMove347), (EN.Certificate.SharedKeys.v27836,
       maskMove925)]⟩,
     ⟨(blockIndex 66), (blockIndex 137), mark66, mark137, template320, [
       (EN.Certificate.SharedKeys.v24906, maskMove347), (EN.Certificate.SharedKeys.v27835,
       maskMove925)]⟩,
     ⟨(blockIndex 66), (blockIndex 138), mark66, mark138, template320, [
       (EN.Certificate.SharedKeys.v24905, maskMove347), (EN.Certificate.SharedKeys.v27834,
       maskMove925)]⟩,
     ⟨(blockIndex 66), (blockIndex 139), mark66, mark139, template320, [
       (EN.Certificate.SharedKeys.v24908, maskMove347), (EN.Certificate.SharedKeys.v27838,
       maskMove925)]⟩,
     ⟨(blockIndex 66), (blockIndex 140), mark66, mark140, template321, [
       (EN.Certificate.SharedKeys.v27445, maskMove354), (EN.Certificate.SharedKeys.v29662,
       maskMove932)]⟩,
     ⟨(blockIndex 66), (blockIndex 141), mark66, mark141, template321, [
       (EN.Certificate.SharedKeys.v27449, maskMove354), (EN.Certificate.SharedKeys.v29669,
       maskMove931)]⟩,
     ⟨(blockIndex 66), (blockIndex 142), mark66, mark142, template321, [
       (EN.Certificate.SharedKeys.v27455, maskMove354), (EN.Certificate.SharedKeys.v29672,
       maskMove931)]⟩] (by checked_rfl)

end Representatives7296

namespace Representatives7328


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 143), mark66, mark143, template321, [
      (EN.Certificate.SharedKeys.v27451, maskMove354), (EN.Certificate.SharedKeys.v29671,
      maskMove931)]⟩,
     ⟨(blockIndex 66), (blockIndex 144), mark66, mark144, template321, [
       (EN.Certificate.SharedKeys.v27453, maskMove355), (EN.Certificate.SharedKeys.v29665,
       maskMove934)]⟩,
     ⟨(blockIndex 66), (blockIndex 145), mark66, mark145, template321, [
       (EN.Certificate.SharedKeys.v27454, maskMove354), (EN.Certificate.SharedKeys.v29670,
       maskMove931)]⟩,
     ⟨(blockIndex 66), (blockIndex 146), mark66, mark146, template322, [
       (EN.Certificate.SharedKeys.v27520, maskMove358), (EN.Certificate.SharedKeys.v29684,
       maskMove937)]⟩,
     ⟨(blockIndex 66), (blockIndex 147), mark66, mark147, template322, [
       (EN.Certificate.SharedKeys.v27527, maskMove358), (EN.Certificate.SharedKeys.v29691,
       maskMove936)]⟩,
     ⟨(blockIndex 66), (blockIndex 148), mark66, mark148, template322, [
       (EN.Certificate.SharedKeys.v27512, maskMove358), (EN.Certificate.SharedKeys.v29679,
       maskMove936)]⟩,
     ⟨(blockIndex 66), (blockIndex 149), mark66, mark149, template322, [
       (EN.Certificate.SharedKeys.v27533, maskMove358), (EN.Certificate.SharedKeys.v29694,
       maskMove936)]⟩,
     ⟨(blockIndex 66), (blockIndex 150), mark66, mark150, template322, [
       (EN.Certificate.SharedKeys.v27529, maskMove358), (EN.Certificate.SharedKeys.v29693,
       maskMove936)]⟩,
     ⟨(blockIndex 66), (blockIndex 151), mark66, mark151, template322, [
       (EN.Certificate.SharedKeys.v27531, maskMove358), (EN.Certificate.SharedKeys.v29687,
       maskMove939)]⟩,
     ⟨(blockIndex 66), (blockIndex 152), mark66, mark152, template322, [
       (EN.Certificate.SharedKeys.v27532, maskMove358), (EN.Certificate.SharedKeys.v29692,
       maskMove936)]⟩,
     ⟨(blockIndex 66), (blockIndex 153), mark66, mark153, template323, [
       (EN.Certificate.SharedKeys.v28435, maskMove372), (EN.Certificate.SharedKeys.v29740,
       maskMove949)]⟩,
     ⟨(blockIndex 66), (blockIndex 154), mark66, mark154, template323, [
       (EN.Certificate.SharedKeys.v28450, maskMove372), (EN.Certificate.SharedKeys.v29744,
       maskMove949)]⟩,
     ⟨(blockIndex 66), (blockIndex 155), mark66, mark155, template323, [
       (EN.Certificate.SharedKeys.v28456, maskMove372), (EN.Certificate.SharedKeys.v29746,
       maskMove949)]⟩,
     ⟨(blockIndex 66), (blockIndex 156), mark66, mark156, template323, [
       (EN.Certificate.SharedKeys.v28454, maskMove372), (EN.Certificate.SharedKeys.v29745,
       maskMove949)]⟩,
     ⟨(blockIndex 66), (blockIndex 157), mark66, mark157, template323, [
       (EN.Certificate.SharedKeys.v28451, maskMove372), (EN.Certificate.SharedKeys.v29705,
       maskMove949)]⟩,
     ⟨(blockIndex 66), (blockIndex 158), mark66, mark158, template323, [
       (EN.Certificate.SharedKeys.v28452, maskMove372), (EN.Certificate.SharedKeys.v29722,
       maskMove949)]⟩,
     ⟨(blockIndex 66), (blockIndex 159), mark66, mark159, template323, [
       (EN.Certificate.SharedKeys.v28453, maskMove372), (EN.Certificate.SharedKeys.v29729,
       maskMove949)]⟩,
     ⟨(blockIndex 66), (blockIndex 160), mark66, mark160, template324, [
       (EN.Certificate.SharedKeys.v28490, maskMove374), (EN.Certificate.SharedKeys.v29806,
       maskMove951)]⟩,
     ⟨(blockIndex 66), (blockIndex 161), mark66, mark161, template324, [
       (EN.Certificate.SharedKeys.v28505, maskMove374), (EN.Certificate.SharedKeys.v29810,
       maskMove951)]⟩,
     ⟨(blockIndex 66), (blockIndex 162), mark66, mark162, template324, [
       (EN.Certificate.SharedKeys.v28481, maskMove374), (EN.Certificate.SharedKeys.v29761,
       maskMove951)]⟩,
     ⟨(blockIndex 66), (blockIndex 163), mark66, mark163, template324, [
       (EN.Certificate.SharedKeys.v28511, maskMove374), (EN.Certificate.SharedKeys.v29812,
       maskMove951)]⟩,
     ⟨(blockIndex 66), (blockIndex 164), mark66, mark164, template324, [
       (EN.Certificate.SharedKeys.v28509, maskMove374), (EN.Certificate.SharedKeys.v29811,
       maskMove951)]⟩,
     ⟨(blockIndex 66), (blockIndex 165), mark66, mark165, template324, [
       (EN.Certificate.SharedKeys.v28506, maskMove374), (EN.Certificate.SharedKeys.v29771,
       maskMove951)]⟩,
     ⟨(blockIndex 66), (blockIndex 166), mark66, mark166, template324, [
       (EN.Certificate.SharedKeys.v28507, maskMove374), (EN.Certificate.SharedKeys.v29788,
       maskMove951)]⟩,
     ⟨(blockIndex 66), (blockIndex 167), mark66, mark167, template324, [
       (EN.Certificate.SharedKeys.v28508, maskMove374), (EN.Certificate.SharedKeys.v29795,
       maskMove951)]⟩,
     ⟨(blockIndex 66), (blockIndex 168), mark66, mark168, template325, [
       (EN.Certificate.SharedKeys.v24857, maskMove491), (EN.Certificate.SharedKeys.v28443,
       maskMove1064)]⟩,
     ⟨(blockIndex 66), (blockIndex 169), mark66, mark169, template325, [
       (EN.Certificate.SharedKeys.v24856, maskMove491), (EN.Certificate.SharedKeys.v28450,
       maskMove1064)]⟩,
     ⟨(blockIndex 66), (blockIndex 170), mark66, mark170, template325, [
       (EN.Certificate.SharedKeys.v24862, maskMove491), (EN.Certificate.SharedKeys.v28455,
       maskMove1064)]⟩,
     ⟨(blockIndex 66), (blockIndex 171), mark66, mark171, template325, [
       (EN.Certificate.SharedKeys.v24859, maskMove491), (EN.Certificate.SharedKeys.v28454,
       maskMove1064)]⟩,
     ⟨(blockIndex 66), (blockIndex 172), mark66, mark172, template325, [
       (EN.Certificate.SharedKeys.v24860, maskMove491), (EN.Certificate.SharedKeys.v28451,
       maskMove1064)]⟩,
     ⟨(blockIndex 66), (blockIndex 173), mark66, mark173, template325, [
       (EN.Certificate.SharedKeys.v24863, maskMove491), (EN.Certificate.SharedKeys.v28453,
       maskMove1064)]⟩,
     ⟨(blockIndex 66), (blockIndex 174), mark66, mark174, template326, [
       (EN.Certificate.SharedKeys.v24896, maskMove496), (EN.Certificate.SharedKeys.v28498,
       maskMove1067)]⟩] (by checked_rfl)

end Representatives7328

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7360


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 175), mark66, mark175, template326, [
      (EN.Certificate.SharedKeys.v24903, maskMove496), (EN.Certificate.SharedKeys.v28505,
      maskMove1067)]⟩,
     ⟨(blockIndex 66), (blockIndex 176), mark66, mark176, template326, [
       (EN.Certificate.SharedKeys.v24888, maskMove496), (EN.Certificate.SharedKeys.v28481,
       maskMove1067)]⟩,
     ⟨(blockIndex 66), (blockIndex 177), mark66, mark177, template326, [
       (EN.Certificate.SharedKeys.v24909, maskMove496), (EN.Certificate.SharedKeys.v28510,
       maskMove1067)]⟩,
     ⟨(blockIndex 66), (blockIndex 178), mark66, mark178, template326, [
       (EN.Certificate.SharedKeys.v24906, maskMove496), (EN.Certificate.SharedKeys.v28509,
       maskMove1067)]⟩,
     ⟨(blockIndex 66), (blockIndex 179), mark66, mark179, template326, [
       (EN.Certificate.SharedKeys.v24905, maskMove496), (EN.Certificate.SharedKeys.v28506,
       maskMove1067)]⟩,
     ⟨(blockIndex 66), (blockIndex 180), mark66, mark180, template326, [
       (EN.Certificate.SharedKeys.v24908, maskMove496), (EN.Certificate.SharedKeys.v28508,
       maskMove1067)]⟩,
     ⟨(blockIndex 66), (blockIndex 181), mark66, mark181, template327, [
       (EN.Certificate.SharedKeys.v27291, maskMove507), (EN.Certificate.SharedKeys.v29093,
       maskMove1078)]⟩,
     ⟨(blockIndex 66), (blockIndex 182), mark66, mark182, template327, [
       (EN.Certificate.SharedKeys.v27290, maskMove505), (EN.Certificate.SharedKeys.v29101,
       maskMove1078)]⟩,
     ⟨(blockIndex 66), (blockIndex 183), mark66, mark183, template327, [
       (EN.Certificate.SharedKeys.v27294, maskMove505), (EN.Certificate.SharedKeys.v29107,
       maskMove1078)]⟩,
     ⟨(blockIndex 66), (blockIndex 184), mark66, mark184, template327, [
       (EN.Certificate.SharedKeys.v27292, maskMove505), (EN.Certificate.SharedKeys.v29106,
       maskMove1078)]⟩,
     ⟨(blockIndex 66), (blockIndex 185), mark66, mark185, template327, [
       (EN.Certificate.SharedKeys.v27293, maskMove505), (EN.Certificate.SharedKeys.v29102,
       maskMove1078)]⟩,
     ⟨(blockIndex 66), (blockIndex 186), mark66, mark186, template327, [
       (EN.Certificate.SharedKeys.v27293, maskMove507), (EN.Certificate.SharedKeys.v29103,
       maskMove1078)]⟩,
     ⟨(blockIndex 66), (blockIndex 187), mark66, mark187, template327, [
       (EN.Certificate.SharedKeys.v27295, maskMove505), (EN.Certificate.SharedKeys.v29105,
       maskMove1078)]⟩,
     ⟨(blockIndex 66), (blockIndex 188), mark66, mark188, template328, [
       (EN.Certificate.SharedKeys.v27311, maskMove513), (EN.Certificate.SharedKeys.v29159,
       maskMove1080)]⟩,
     ⟨(blockIndex 66), (blockIndex 189), mark66, mark189, template328, [
       (EN.Certificate.SharedKeys.v27318, maskMove512), (EN.Certificate.SharedKeys.v29167,
       maskMove1080)]⟩,
     ⟨(blockIndex 66), (blockIndex 190), mark66, mark190, template328, [
       (EN.Certificate.SharedKeys.v27304, maskMove512), (EN.Certificate.SharedKeys.v29140,
       maskMove1080)]⟩,
     ⟨(blockIndex 66), (blockIndex 191), mark66, mark191, template328, [
       (EN.Certificate.SharedKeys.v27322, maskMove512), (EN.Certificate.SharedKeys.v29173,
       maskMove1080)]⟩,
     ⟨(blockIndex 66), (blockIndex 192), mark66, mark192, template328, [
       (EN.Certificate.SharedKeys.v27321, maskMove512), (EN.Certificate.SharedKeys.v29172,
       maskMove1080)]⟩,
     ⟨(blockIndex 66), (blockIndex 193), mark66, mark193, template328, [
       (EN.Certificate.SharedKeys.v27319, maskMove512), (EN.Certificate.SharedKeys.v29168,
       maskMove1080)]⟩,
     ⟨(blockIndex 66), (blockIndex 194), mark66, mark194, template328, [
       (EN.Certificate.SharedKeys.v27319, maskMove513), (EN.Certificate.SharedKeys.v29169,
       maskMove1080)]⟩,
     ⟨(blockIndex 66), (blockIndex 195), mark66, mark195, template328, [
       (EN.Certificate.SharedKeys.v27320, maskMove512), (EN.Certificate.SharedKeys.v29171,
       maskMove1080)]⟩,
     ⟨(blockIndex 66), (blockIndex 196), mark66, mark196, template329, [
       (EN.Certificate.SharedKeys.v27758, maskMove557), (EN.Certificate.SharedKeys.v29735,
       maskMove1118)]⟩,
     ⟨(blockIndex 66), (blockIndex 197), mark66, mark197, template329, [
       (EN.Certificate.SharedKeys.v27766, maskMove557), (EN.Certificate.SharedKeys.v29744,
       maskMove1118)]⟩,
     ⟨(blockIndex 66), (blockIndex 198), mark66, mark198, template329, [
       (EN.Certificate.SharedKeys.v27772, maskMove557), (EN.Certificate.SharedKeys.v29747,
       maskMove1118)]⟩,
     ⟨(blockIndex 66), (blockIndex 199), mark66, mark199, template329, [
       (EN.Certificate.SharedKeys.v27768, maskMove557), (EN.Certificate.SharedKeys.v29745,
       maskMove1118)]⟩,
     ⟨(blockIndex 66), (blockIndex 200), mark66, mark200, template329, [
       (EN.Certificate.SharedKeys.v27770, maskMove557), (EN.Certificate.SharedKeys.v29714,
       maskMove1118)]⟩,
     ⟨(blockIndex 66), (blockIndex 201), mark66, mark201, template329, [
       (EN.Certificate.SharedKeys.v27761, maskMove558), (EN.Certificate.SharedKeys.v29705,
       maskMove1118)]⟩,
     ⟨(blockIndex 66), (blockIndex 202), mark66, mark202, template329, [
       (EN.Certificate.SharedKeys.v27771, maskMove557), (EN.Certificate.SharedKeys.v29729,
       maskMove1118)]⟩,
     ⟨(blockIndex 66), (blockIndex 203), mark66, mark203, template330, [
       (EN.Certificate.SharedKeys.v27824, maskMove560), (EN.Certificate.SharedKeys.v29801,
       maskMove1120)]⟩,
     ⟨(blockIndex 66), (blockIndex 204), mark66, mark204, template330, [
       (EN.Certificate.SharedKeys.v27832, maskMove560), (EN.Certificate.SharedKeys.v29810,
       maskMove1120)]⟩,
     ⟨(blockIndex 66), (blockIndex 205), mark66, mark205, template330, [
       (EN.Certificate.SharedKeys.v27815, maskMove560), (EN.Certificate.SharedKeys.v29761,
       maskMove1120)]⟩,
     ⟨(blockIndex 66), (blockIndex 206), mark66, mark206, template330, [
       (EN.Certificate.SharedKeys.v27839, maskMove560), (EN.Certificate.SharedKeys.v29813,
       maskMove1120)]⟩] (by checked_rfl)

end Representatives7360

namespace Representatives7392


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 207), mark66, mark207, template330, [
      (EN.Certificate.SharedKeys.v27835, maskMove560), (EN.Certificate.SharedKeys.v29811,
      maskMove1120)]⟩,
     ⟨(blockIndex 66), (blockIndex 208), mark66, mark208, template330, [
       (EN.Certificate.SharedKeys.v27837, maskMove560), (EN.Certificate.SharedKeys.v29780,
       maskMove1120)]⟩,
     ⟨(blockIndex 66), (blockIndex 209), mark66, mark209, template330, [
       (EN.Certificate.SharedKeys.v27834, maskMove560), (EN.Certificate.SharedKeys.v29771,
       maskMove1120)]⟩,
     ⟨(blockIndex 66), (blockIndex 210), mark66, mark210, template330, [
       (EN.Certificate.SharedKeys.v27838, maskMove560), (EN.Certificate.SharedKeys.v29795,
       maskMove1120)]⟩,
     ⟨(blockIndex 66), (blockIndex 211), mark66, mark211, template331, [
       (EN.Certificate.SharedKeys.v29084, maskMove569), (EN.Certificate.SharedKeys.v29847,
       maskMove1129)]⟩,
     ⟨(blockIndex 66), (blockIndex 212), mark66, mark212, template331, [
       (EN.Certificate.SharedKeys.v29101, maskMove569), (EN.Certificate.SharedKeys.v29851,
       maskMove1128)]⟩,
     ⟨(blockIndex 66), (blockIndex 213), mark66, mark213, template331, [
       (EN.Certificate.SharedKeys.v29108, maskMove569), (EN.Certificate.SharedKeys.v29853,
       maskMove1128)]⟩,
     ⟨(blockIndex 66), (blockIndex 214), mark66, mark214, template331, [
       (EN.Certificate.SharedKeys.v29106, maskMove569), (EN.Certificate.SharedKeys.v29852,
       maskMove1128)]⟩,
     ⟨(blockIndex 66), (blockIndex 215), mark66, mark215, template331, [
       (EN.Certificate.SharedKeys.v29103, maskMove569), (EN.Certificate.SharedKeys.v29827,
       maskMove1128)]⟩,
     ⟨(blockIndex 66), (blockIndex 216), mark66, mark216, template331, [
       (EN.Certificate.SharedKeys.v29104, maskMove569), (EN.Certificate.SharedKeys.v29836,
       maskMove1129)]⟩,
     ⟨(blockIndex 66), (blockIndex 217), mark66, mark217, template331, [
       (EN.Certificate.SharedKeys.v29102, maskMove569), (EN.Certificate.SharedKeys.v29827,
       maskMove1129)]⟩,
     ⟨(blockIndex 66), (blockIndex 218), mark66, mark218, template331, [
       (EN.Certificate.SharedKeys.v29105, maskMove569), (EN.Certificate.SharedKeys.v29842,
       maskMove1128)]⟩,
     ⟨(blockIndex 66), (blockIndex 219), mark66, mark219, template332, [
       (EN.Certificate.SharedKeys.v29150, maskMove571), (EN.Certificate.SharedKeys.v29893,
       maskMove1133)]⟩,
     ⟨(blockIndex 66), (blockIndex 220), mark66, mark220, template332, [
       (EN.Certificate.SharedKeys.v29167, maskMove571), (EN.Certificate.SharedKeys.v29897,
       maskMove1132)]⟩,
     ⟨(blockIndex 66), (blockIndex 221), mark66, mark221, template332, [
       (EN.Certificate.SharedKeys.v29140, maskMove571), (EN.Certificate.SharedKeys.v29863,
       maskMove1132)]⟩,
     ⟨(blockIndex 66), (blockIndex 222), mark66, mark222, template332, [
       (EN.Certificate.SharedKeys.v29174, maskMove571), (EN.Certificate.SharedKeys.v29899,
       maskMove1132)]⟩,
     ⟨(blockIndex 66), (blockIndex 223), mark66, mark223, template332, [
       (EN.Certificate.SharedKeys.v29172, maskMove571), (EN.Certificate.SharedKeys.v29898,
       maskMove1132)]⟩,
     ⟨(blockIndex 66), (blockIndex 224), mark66, mark224, template332, [
       (EN.Certificate.SharedKeys.v29169, maskMove571), (EN.Certificate.SharedKeys.v29873,
       maskMove1132)]⟩,
     ⟨(blockIndex 66), (blockIndex 225), mark66, mark225, template332, [
       (EN.Certificate.SharedKeys.v29170, maskMove571), (EN.Certificate.SharedKeys.v29882,
       maskMove1133)]⟩,
     ⟨(blockIndex 66), (blockIndex 226), mark66, mark226, template332, [
       (EN.Certificate.SharedKeys.v29168, maskMove571), (EN.Certificate.SharedKeys.v29873,
       maskMove1133)]⟩,
     ⟨(blockIndex 66), (blockIndex 227), mark66, mark227, template332, [
       (EN.Certificate.SharedKeys.v29171, maskMove571), (EN.Certificate.SharedKeys.v29888,
       maskMove1132)]⟩,
     ⟨(blockIndex 67), (blockIndex 67), mark67, mark67, template311, [
       (EN.Certificate.SharedKeys.v17118, maskMove206), (EN.Certificate.SharedKeys.v22327,
       maskMove772)]⟩,
     ⟨(blockIndex 67), (blockIndex 68), mark67, mark68, template311, [
       (EN.Certificate.SharedKeys.v17123, maskMove206), (EN.Certificate.SharedKeys.v22331,
       maskMove772)]⟩,
     ⟨(blockIndex 67), (blockIndex 69), mark67, mark69, template311, [
       (EN.Certificate.SharedKeys.v17120, maskMove206), (EN.Certificate.SharedKeys.v22330,
       maskMove772)]⟩,
     ⟨(blockIndex 67), (blockIndex 70), mark67, mark70, template311, [
       (EN.Certificate.SharedKeys.v17122, maskMove206), (EN.Certificate.SharedKeys.v22333,
       maskMove772)]⟩,
     ⟨(blockIndex 67), (blockIndex 71), mark67, mark71, template312, [
       (EN.Certificate.SharedKeys.v18613, maskMove209), (EN.Certificate.SharedKeys.v22886,
       maskMove776)]⟩,
     ⟨(blockIndex 67), (blockIndex 72), mark67, mark72, template312, [
       (EN.Certificate.SharedKeys.v18614, maskMove209), (EN.Certificate.SharedKeys.v22887,
       maskMove776)]⟩,
     ⟨(blockIndex 67), (blockIndex 73), mark67, mark73, template312, [
       (EN.Certificate.SharedKeys.v18617, maskMove209), (EN.Certificate.SharedKeys.v22889,
       maskMove776)]⟩,
     ⟨(blockIndex 67), (blockIndex 74), mark67, mark74, template312, [
       (EN.Certificate.SharedKeys.v18615, maskMove209), (EN.Certificate.SharedKeys.v22888,
       maskMove776)]⟩,
     ⟨(blockIndex 67), (blockIndex 75), mark67, mark75, template312, [
       (EN.Certificate.SharedKeys.v18616, maskMove209), (EN.Certificate.SharedKeys.v22888,
       maskMove777)]⟩,
     ⟨(blockIndex 67), (blockIndex 76), mark67, mark76, template312, [
       (EN.Certificate.SharedKeys.v18618, maskMove209), (EN.Certificate.SharedKeys.v22890,
       maskMove776)]⟩,
     ⟨(blockIndex 67), (blockIndex 77), mark67, mark77, template313, [
       (EN.Certificate.SharedKeys.v18716, maskMove212), (EN.Certificate.SharedKeys.v22966,
       maskMove779)]⟩] (by checked_rfl)

end Representatives7392

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7424


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 78), mark67, mark78, template313, [
      (EN.Certificate.SharedKeys.v18717, maskMove212), (EN.Certificate.SharedKeys.v22967,
      maskMove779)]⟩,
     ⟨(blockIndex 67), (blockIndex 79), mark67, mark79, template313, [
       (EN.Certificate.SharedKeys.v18710, maskMove212), (EN.Certificate.SharedKeys.v22956,
       maskMove779)]⟩,
     ⟨(blockIndex 67), (blockIndex 80), mark67, mark80, template313, [
       (EN.Certificate.SharedKeys.v18720, maskMove212), (EN.Certificate.SharedKeys.v22970,
       maskMove779)]⟩,
     ⟨(blockIndex 67), (blockIndex 81), mark67, mark81, template313, [
       (EN.Certificate.SharedKeys.v18718, maskMove212), (EN.Certificate.SharedKeys.v22969,
       maskMove779)]⟩,
     ⟨(blockIndex 67), (blockIndex 82), mark67, mark82, template313, [
       (EN.Certificate.SharedKeys.v18719, maskMove212), (EN.Certificate.SharedKeys.v22968,
       maskMove779)]⟩,
     ⟨(blockIndex 67), (blockIndex 83), mark67, mark83, template313, [
       (EN.Certificate.SharedKeys.v18721, maskMove212), (EN.Certificate.SharedKeys.v22971,
       maskMove779)]⟩,
     ⟨(blockIndex 67), (blockIndex 84), mark67, mark84, template314, [
       (EN.Certificate.SharedKeys.v18963, maskMove221), (EN.Certificate.SharedKeys.v26062,
       maskMove790)]⟩,
     ⟨(blockIndex 67), (blockIndex 85), mark67, mark85, template314, [
       (EN.Certificate.SharedKeys.v18969, maskMove221), (EN.Certificate.SharedKeys.v26071,
       maskMove790)]⟩,
     ⟨(blockIndex 67), (blockIndex 86), mark67, mark86, template314, [
       (EN.Certificate.SharedKeys.v18972, maskMove221), (EN.Certificate.SharedKeys.v26077,
       maskMove790)]⟩,
     ⟨(blockIndex 67), (blockIndex 87), mark67, mark87, template314, [
       (EN.Certificate.SharedKeys.v18970, maskMove221), (EN.Certificate.SharedKeys.v26073,
       maskMove790)]⟩,
     ⟨(blockIndex 67), (blockIndex 88), mark67, mark88, template314, [
       (EN.Certificate.SharedKeys.v18972, maskMove222), (EN.Certificate.SharedKeys.v26075,
       maskMove790)]⟩,
     ⟨(blockIndex 67), (blockIndex 89), mark67, mark89, template314, [
       (EN.Certificate.SharedKeys.v18970, maskMove222), (EN.Certificate.SharedKeys.v26072,
       maskMove790)]⟩,
     ⟨(blockIndex 67), (blockIndex 90), mark67, mark90, template315, [
       (EN.Certificate.SharedKeys.v19100, maskMove224), (EN.Certificate.SharedKeys.v26172,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 91), mark67, mark91, template315, [
       (EN.Certificate.SharedKeys.v19116, maskMove224), (EN.Certificate.SharedKeys.v26181,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 92), mark67, mark92, template315, [
       (EN.Certificate.SharedKeys.v19108, maskMove224), (EN.Certificate.SharedKeys.v26163,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 93), mark67, mark93, template315, [
       (EN.Certificate.SharedKeys.v19121, maskMove224), (EN.Certificate.SharedKeys.v26187,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 94), mark67, mark94, template315, [
       (EN.Certificate.SharedKeys.v19118, maskMove224), (EN.Certificate.SharedKeys.v26183,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 95), mark67, mark95, template315, [
       (EN.Certificate.SharedKeys.v19120, maskMove224), (EN.Certificate.SharedKeys.v26185,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 96), mark67, mark96, template315, [
       (EN.Certificate.SharedKeys.v19117, maskMove224), (EN.Certificate.SharedKeys.v26182,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 97), mark67, mark97, template316, [
       (EN.Certificate.SharedKeys.v22886, maskMove233), (EN.Certificate.SharedKeys.v26984,
       maskMove802)]⟩,
     ⟨(blockIndex 67), (blockIndex 98), mark67, mark98, template316, [
       (EN.Certificate.SharedKeys.v22893, maskMove233), (EN.Certificate.SharedKeys.v26985,
       maskMove802)]⟩,
     ⟨(blockIndex 67), (blockIndex 99), mark67, mark99, template316, [
       (EN.Certificate.SharedKeys.v22897, maskMove233), (EN.Certificate.SharedKeys.v26991,
       maskMove802)]⟩,
     ⟨(blockIndex 67), (blockIndex 100), mark67, mark100, template316, [
       (EN.Certificate.SharedKeys.v22894, maskMove233), (EN.Certificate.SharedKeys.v26990,
       maskMove802)]⟩,
     ⟨(blockIndex 67), (blockIndex 101), mark67, mark101, template316, [
       (EN.Certificate.SharedKeys.v22896, maskMove233), (EN.Certificate.SharedKeys.v26986,
       maskMove802)]⟩,
     ⟨(blockIndex 67), (blockIndex 102), mark67, mark102, template316, [
       (EN.Certificate.SharedKeys.v22897, maskMove234), (EN.Certificate.SharedKeys.v26989,
       maskMove802)]⟩,
     ⟨(blockIndex 67), (blockIndex 103), mark67, mark103, template316, [
       (EN.Certificate.SharedKeys.v22894, maskMove234), (EN.Certificate.SharedKeys.v26987,
       maskMove802)]⟩,
     ⟨(blockIndex 67), (blockIndex 104), mark67, mark104, template317, [
       (EN.Certificate.SharedKeys.v22966, maskMove237), (EN.Certificate.SharedKeys.v27022,
       maskMove805)]⟩,
     ⟨(blockIndex 67), (blockIndex 105), mark67, mark105, template317, [
       (EN.Certificate.SharedKeys.v22975, maskMove237), (EN.Certificate.SharedKeys.v27023,
       maskMove805)]⟩,
     ⟨(blockIndex 67), (blockIndex 106), mark67, mark106, template317, [
       (EN.Certificate.SharedKeys.v22957, maskMove237), (EN.Certificate.SharedKeys.v27015,
       maskMove805)]⟩,
     ⟨(blockIndex 67), (blockIndex 107), mark67, mark107, template317, [
       (EN.Certificate.SharedKeys.v22981, maskMove237), (EN.Certificate.SharedKeys.v27029,
       maskMove805)]⟩,
     ⟨(blockIndex 67), (blockIndex 108), mark67, mark108, template317, [
       (EN.Certificate.SharedKeys.v22977, maskMove237), (EN.Certificate.SharedKeys.v27028,
       maskMove805)]⟩,
     ⟨(blockIndex 67), (blockIndex 109), mark67, mark109, template317, [
       (EN.Certificate.SharedKeys.v22979, maskMove237), (EN.Certificate.SharedKeys.v27024,
       maskMove805)]⟩] (by checked_rfl)

end Representatives7424

namespace Representatives7456


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 110), mark67, mark110, template317, [
      (EN.Certificate.SharedKeys.v22980, maskMove237), (EN.Certificate.SharedKeys.v27027,
      maskMove805)]⟩,
     ⟨(blockIndex 67), (blockIndex 111), mark67, mark111, template317, [
       (EN.Certificate.SharedKeys.v22976, maskMove237), (EN.Certificate.SharedKeys.v27025,
       maskMove805)]⟩,
     ⟨(blockIndex 67), (blockIndex 121), mark67, mark121, template318, [
       (EN.Certificate.SharedKeys.v24550, maskMove331), (EN.Certificate.SharedKeys.v27521,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 122), mark67, mark122, template318, [
       (EN.Certificate.SharedKeys.v24545, maskMove331), (EN.Certificate.SharedKeys.v27520,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 123), mark67, mark123, template318, [
       (EN.Certificate.SharedKeys.v24545, maskMove332), (EN.Certificate.SharedKeys.v27511,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 124), mark67, mark124, template318, [
       (EN.Certificate.SharedKeys.v24552, maskMove331), (EN.Certificate.SharedKeys.v27523,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 125), mark67, mark125, template318, [
       (EN.Certificate.SharedKeys.v24551, maskMove331), (EN.Certificate.SharedKeys.v27522,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 126), mark67, mark126, template318, [
       (EN.Certificate.SharedKeys.v24554, maskMove331), (EN.Certificate.SharedKeys.v27525,
       maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 127), mark67, mark127, template319, [
       (EN.Certificate.SharedKeys.v24858, maskMove343), (EN.Certificate.SharedKeys.v27759,
       maskMove922)]⟩,
     ⟨(blockIndex 67), (blockIndex 128), mark67, mark128, template319, [
       (EN.Certificate.SharedKeys.v24857, maskMove342), (EN.Certificate.SharedKeys.v27758,
       maskMove922)]⟩,
     ⟨(blockIndex 67), (blockIndex 131), mark67, mark131, template319, [
       (EN.Certificate.SharedKeys.v24859, maskMove343), (EN.Certificate.SharedKeys.v27760,
       maskMove922)]⟩,
     ⟨(blockIndex 67), (blockIndex 132), mark67, mark132, template319, [
       (EN.Certificate.SharedKeys.v24862, maskMove343), (EN.Certificate.SharedKeys.v27764,
       maskMove922)]⟩,
     ⟨(blockIndex 67), (blockIndex 133), mark67, mark133, template320, [
       (EN.Certificate.SharedKeys.v24897, maskMove347), (EN.Certificate.SharedKeys.v27825,
       maskMove925)]⟩,
     ⟨(blockIndex 67), (blockIndex 134), mark67, mark134, template320, [
       (EN.Certificate.SharedKeys.v24896, maskMove347), (EN.Certificate.SharedKeys.v27824,
       maskMove925)]⟩,
     ⟨(blockIndex 67), (blockIndex 135), mark67, mark135, template320, [
       (EN.Certificate.SharedKeys.v24887, maskMove347), (EN.Certificate.SharedKeys.v27814,
       maskMove925)]⟩,
     ⟨(blockIndex 67), (blockIndex 136), mark67, mark136, template320, [
       (EN.Certificate.SharedKeys.v24900, maskMove347), (EN.Certificate.SharedKeys.v27828,
       maskMove925)]⟩,
     ⟨(blockIndex 67), (blockIndex 137), mark67, mark137, template320, [
       (EN.Certificate.SharedKeys.v24899, maskMove347), (EN.Certificate.SharedKeys.v27827,
       maskMove925)]⟩,
     ⟨(blockIndex 67), (blockIndex 138), mark67, mark138, template320, [
       (EN.Certificate.SharedKeys.v24898, maskMove347), (EN.Certificate.SharedKeys.v27826,
       maskMove925)]⟩,
     ⟨(blockIndex 67), (blockIndex 139), mark67, mark139, template320, [
       (EN.Certificate.SharedKeys.v24901, maskMove347), (EN.Certificate.SharedKeys.v27830,
       maskMove925)]⟩,
     ⟨(blockIndex 67), (blockIndex 140), mark67, mark140, template321, [
       (EN.Certificate.SharedKeys.v27446, maskMove354), (EN.Certificate.SharedKeys.v29661,
       maskMove931)]⟩,
     ⟨(blockIndex 67), (blockIndex 141), mark67, mark141, template321, [
       (EN.Certificate.SharedKeys.v27450, maskMove354), (EN.Certificate.SharedKeys.v29662,
       maskMove931)]⟩,
     ⟨(blockIndex 67), (blockIndex 142), mark67, mark142, template321, [
       (EN.Certificate.SharedKeys.v27460, maskMove355), (EN.Certificate.SharedKeys.v29667,
       maskMove931)]⟩,
     ⟨(blockIndex 67), (blockIndex 143), mark67, mark143, template321, [
       (EN.Certificate.SharedKeys.v27457, maskMove354), (EN.Certificate.SharedKeys.v29666,
       maskMove931)]⟩,
     ⟨(blockIndex 67), (blockIndex 144), mark67, mark144, template321, [
       (EN.Certificate.SharedKeys.v27455, maskMove355), (EN.Certificate.SharedKeys.v29664,
       maskMove931)]⟩,
     ⟨(blockIndex 67), (blockIndex 145), mark67, mark145, template321, [
       (EN.Certificate.SharedKeys.v27459, maskMove354), (EN.Certificate.SharedKeys.v29665,
       maskMove931)]⟩,
     ⟨(blockIndex 67), (blockIndex 146), mark67, mark146, template322, [
       (EN.Certificate.SharedKeys.v27521, maskMove358), (EN.Certificate.SharedKeys.v29683,
       maskMove936)]⟩,
     ⟨(blockIndex 67), (blockIndex 147), mark67, mark147, template322, [
       (EN.Certificate.SharedKeys.v27528, maskMove358), (EN.Certificate.SharedKeys.v29684,
       maskMove936)]⟩,
     ⟨(blockIndex 67), (blockIndex 148), mark67, mark148, template322, [
       (EN.Certificate.SharedKeys.v27513, maskMove358), (EN.Certificate.SharedKeys.v29678,
       maskMove936)]⟩,
     ⟨(blockIndex 67), (blockIndex 149), mark67, mark149, template322, [
       (EN.Certificate.SharedKeys.v27539, maskMove358), (EN.Certificate.SharedKeys.v29689,
       maskMove936)]⟩,
     ⟨(blockIndex 67), (blockIndex 150), mark67, mark150, template322, [
       (EN.Certificate.SharedKeys.v27535, maskMove358), (EN.Certificate.SharedKeys.v29688,
       maskMove936)]⟩,
     ⟨(blockIndex 67), (blockIndex 151), mark67, mark151, template322, [
       (EN.Certificate.SharedKeys.v27537, maskMove358), (EN.Certificate.SharedKeys.v29686,
       maskMove936)]⟩,
     ⟨(blockIndex 67), (blockIndex 152), mark67, mark152, template322, [
       (EN.Certificate.SharedKeys.v27538, maskMove358), (EN.Certificate.SharedKeys.v29687,
       maskMove936)]⟩] (by checked_rfl)

end Representatives7456

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7488


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 153), mark67, mark153, template323, [
      (EN.Certificate.SharedKeys.v28434, maskMove372), (EN.Certificate.SharedKeys.v29734,
      maskMove949)]⟩,
     ⟨(blockIndex 67), (blockIndex 154), mark67, mark154, template323, [
       (EN.Certificate.SharedKeys.v28443, maskMove372), (EN.Certificate.SharedKeys.v29735,
       maskMove949)]⟩,
     ⟨(blockIndex 67), (blockIndex 155), mark67, mark155, template323, [
       (EN.Certificate.SharedKeys.v28449, maskMove372), (EN.Certificate.SharedKeys.v29737,
       maskMove949)]⟩,
     ⟨(blockIndex 67), (blockIndex 156), mark67, mark156, template323, [
       (EN.Certificate.SharedKeys.v28447, maskMove372), (EN.Certificate.SharedKeys.v29736,
       maskMove949)]⟩,
     ⟨(blockIndex 67), (blockIndex 157), mark67, mark157, template323, [
       (EN.Certificate.SharedKeys.v28444, maskMove372), (EN.Certificate.SharedKeys.v29703,
       maskMove949)]⟩,
     ⟨(blockIndex 67), (blockIndex 158), mark67, mark158, template323, [
       (EN.Certificate.SharedKeys.v28445, maskMove372), (EN.Certificate.SharedKeys.v29720,
       maskMove949)]⟩,
     ⟨(blockIndex 67), (blockIndex 159), mark67, mark159, template323, [
       (EN.Certificate.SharedKeys.v28446, maskMove372), (EN.Certificate.SharedKeys.v29727,
       maskMove949)]⟩,
     ⟨(blockIndex 67), (blockIndex 160), mark67, mark160, template324, [
       (EN.Certificate.SharedKeys.v28489, maskMove374), (EN.Certificate.SharedKeys.v29800,
       maskMove951)]⟩,
     ⟨(blockIndex 67), (blockIndex 161), mark67, mark161, template324, [
       (EN.Certificate.SharedKeys.v28498, maskMove374), (EN.Certificate.SharedKeys.v29801,
       maskMove951)]⟩,
     ⟨(blockIndex 67), (blockIndex 162), mark67, mark162, template324, [
       (EN.Certificate.SharedKeys.v28480, maskMove374), (EN.Certificate.SharedKeys.v29759,
       maskMove951)]⟩,
     ⟨(blockIndex 67), (blockIndex 163), mark67, mark163, template324, [
       (EN.Certificate.SharedKeys.v28504, maskMove374), (EN.Certificate.SharedKeys.v29803,
       maskMove951)]⟩,
     ⟨(blockIndex 67), (blockIndex 164), mark67, mark164, template324, [
       (EN.Certificate.SharedKeys.v28502, maskMove374), (EN.Certificate.SharedKeys.v29802,
       maskMove951)]⟩,
     ⟨(blockIndex 67), (blockIndex 165), mark67, mark165, template324, [
       (EN.Certificate.SharedKeys.v28499, maskMove374), (EN.Certificate.SharedKeys.v29769,
       maskMove951)]⟩,
     ⟨(blockIndex 67), (blockIndex 166), mark67, mark166, template324, [
       (EN.Certificate.SharedKeys.v28500, maskMove374), (EN.Certificate.SharedKeys.v29786,
       maskMove951)]⟩,
     ⟨(blockIndex 67), (blockIndex 167), mark67, mark167, template324, [
       (EN.Certificate.SharedKeys.v28501, maskMove374), (EN.Certificate.SharedKeys.v29793,
       maskMove951)]⟩,
     ⟨(blockIndex 67), (blockIndex 168), mark67, mark168, template325, [
       (EN.Certificate.SharedKeys.v24858, maskMove492), (EN.Certificate.SharedKeys.v28434,
       maskMove1064)]⟩,
     ⟨(blockIndex 67), (blockIndex 169), mark67, mark169, template325, [
       (EN.Certificate.SharedKeys.v24858, maskMove491), (EN.Certificate.SharedKeys.v28435,
       maskMove1064)]⟩,
     ⟨(blockIndex 67), (blockIndex 170), mark67, mark170, template325, [
       (EN.Certificate.SharedKeys.v24866, maskMove491), (EN.Certificate.SharedKeys.v28440,
       maskMove1064)]⟩,
     ⟨(blockIndex 67), (blockIndex 171), mark67, mark171, template325, [
       (EN.Certificate.SharedKeys.v24861, maskMove493), (EN.Certificate.SharedKeys.v28439,
       maskMove1064)]⟩,
     ⟨(blockIndex 67), (blockIndex 172), mark67, mark172, template325, [
       (EN.Certificate.SharedKeys.v24861, maskMove494), (EN.Certificate.SharedKeys.v28436,
       maskMove1064)]⟩,
     ⟨(blockIndex 67), (blockIndex 173), mark67, mark173, template325, [
       (EN.Certificate.SharedKeys.v24866, maskMove492), (EN.Certificate.SharedKeys.v28438,
       maskMove1064)]⟩,
     ⟨(blockIndex 67), (blockIndex 174), mark67, mark174, template326, [
       (EN.Certificate.SharedKeys.v24897, maskMove496), (EN.Certificate.SharedKeys.v28489,
       maskMove1067)]⟩,
     ⟨(blockIndex 67), (blockIndex 175), mark67, mark175, template326, [
       (EN.Certificate.SharedKeys.v24904, maskMove496), (EN.Certificate.SharedKeys.v28490,
       maskMove1067)]⟩,
     ⟨(blockIndex 67), (blockIndex 176), mark67, mark176, template326, [
       (EN.Certificate.SharedKeys.v24889, maskMove496), (EN.Certificate.SharedKeys.v28479,
       maskMove1067)]⟩,
     ⟨(blockIndex 67), (blockIndex 177), mark67, mark177, template326, [
       (EN.Certificate.SharedKeys.v24915, maskMove496), (EN.Certificate.SharedKeys.v28495,
       maskMove1067)]⟩,
     ⟨(blockIndex 67), (blockIndex 178), mark67, mark178, template326, [
       (EN.Certificate.SharedKeys.v24912, maskMove496), (EN.Certificate.SharedKeys.v28494,
       maskMove1067)]⟩,
     ⟨(blockIndex 67), (blockIndex 179), mark67, mark179, template326, [
       (EN.Certificate.SharedKeys.v24911, maskMove496), (EN.Certificate.SharedKeys.v28491,
       maskMove1067)]⟩,
     ⟨(blockIndex 67), (blockIndex 180), mark67, mark180, template326, [
       (EN.Certificate.SharedKeys.v24914, maskMove496), (EN.Certificate.SharedKeys.v28493,
       maskMove1067)]⟩,
     ⟨(blockIndex 67), (blockIndex 181), mark67, mark181, template327, [
       (EN.Certificate.SharedKeys.v27291, maskMove508), (EN.Certificate.SharedKeys.v29083,
       maskMove1078)]⟩,
     ⟨(blockIndex 67), (blockIndex 182), mark67, mark182, template327, [
       (EN.Certificate.SharedKeys.v27291, maskMove505), (EN.Certificate.SharedKeys.v29084,
       maskMove1078)]⟩,
     ⟨(blockIndex 67), (blockIndex 183), mark67, mark183, template327, [
       (EN.Certificate.SharedKeys.v27294, maskMove506), (EN.Certificate.SharedKeys.v29090,
       maskMove1078)]⟩,
     ⟨(blockIndex 67), (blockIndex 184), mark67, mark184, template327, [
       (EN.Certificate.SharedKeys.v27293, maskMove506), (EN.Certificate.SharedKeys.v29089,
       maskMove1078)]⟩] (by checked_rfl)

end Representatives7488

namespace Representatives7520


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 185), mark67, mark185, template327, [
      (EN.Certificate.SharedKeys.v27292, maskMove506), (EN.Certificate.SharedKeys.v29085,
      maskMove1078)]⟩,
     ⟨(blockIndex 67), (blockIndex 186), mark67, mark186, template327, [
       (EN.Certificate.SharedKeys.v27293, maskMove508), (EN.Certificate.SharedKeys.v29086,
       maskMove1078)]⟩,
     ⟨(blockIndex 67), (blockIndex 187), mark67, mark187, template327, [
       (EN.Certificate.SharedKeys.v27294, maskMove508), (EN.Certificate.SharedKeys.v29088,
       maskMove1078)]⟩,
     ⟨(blockIndex 67), (blockIndex 188), mark67, mark188, template328, [
       (EN.Certificate.SharedKeys.v27310, maskMove512), (EN.Certificate.SharedKeys.v29149,
       maskMove1080)]⟩,
     ⟨(blockIndex 67), (blockIndex 189), mark67, mark189, template328, [
       (EN.Certificate.SharedKeys.v27311, maskMove512), (EN.Certificate.SharedKeys.v29150,
       maskMove1080)]⟩,
     ⟨(blockIndex 67), (blockIndex 190), mark67, mark190, template328, [
       (EN.Certificate.SharedKeys.v27303, maskMove512), (EN.Certificate.SharedKeys.v29138,
       maskMove1080)]⟩,
     ⟨(blockIndex 67), (blockIndex 191), mark67, mark191, template328, [
       (EN.Certificate.SharedKeys.v27316, maskMove512), (EN.Certificate.SharedKeys.v29156,
       maskMove1080)]⟩,
     ⟨(blockIndex 67), (blockIndex 192), mark67, mark192, template328, [
       (EN.Certificate.SharedKeys.v27315, maskMove512), (EN.Certificate.SharedKeys.v29155,
       maskMove1080)]⟩,
     ⟨(blockIndex 67), (blockIndex 193), mark67, mark193, template328, [
       (EN.Certificate.SharedKeys.v27312, maskMove512), (EN.Certificate.SharedKeys.v29151,
       maskMove1080)]⟩,
     ⟨(blockIndex 67), (blockIndex 194), mark67, mark194, template328, [
       (EN.Certificate.SharedKeys.v27313, maskMove512), (EN.Certificate.SharedKeys.v29152,
       maskMove1080)]⟩,
     ⟨(blockIndex 67), (blockIndex 195), mark67, mark195, template328, [
       (EN.Certificate.SharedKeys.v27314, maskMove512), (EN.Certificate.SharedKeys.v29154,
       maskMove1080)]⟩,
     ⟨(blockIndex 67), (blockIndex 196), mark67, mark196, template329, [
       (EN.Certificate.SharedKeys.v27759, maskMove557), (EN.Certificate.SharedKeys.v29734,
       maskMove1118)]⟩,
     ⟨(blockIndex 67), (blockIndex 197), mark67, mark197, template329, [
       (EN.Certificate.SharedKeys.v27767, maskMove557), (EN.Certificate.SharedKeys.v29740,
       maskMove1118)]⟩,
     ⟨(blockIndex 67), (blockIndex 198), mark67, mark198, template329, [
       (EN.Certificate.SharedKeys.v27777, maskMove557), (EN.Certificate.SharedKeys.v29743,
       maskMove1118)]⟩,
     ⟨(blockIndex 67), (blockIndex 199), mark67, mark199, template329, [
       (EN.Certificate.SharedKeys.v27769, maskMove558), (EN.Certificate.SharedKeys.v29741,
       maskMove1118)]⟩,
     ⟨(blockIndex 67), (blockIndex 200), mark67, mark200, template329, [
       (EN.Certificate.SharedKeys.v27775, maskMove557), (EN.Certificate.SharedKeys.v29713,
       maskMove1118)]⟩,
     ⟨(blockIndex 67), (blockIndex 201), mark67, mark201, template329, [
       (EN.Certificate.SharedKeys.v27762, maskMove558), (EN.Certificate.SharedKeys.v29704,
       maskMove1118)]⟩,
     ⟨(blockIndex 67), (blockIndex 202), mark67, mark202, template329, [
       (EN.Certificate.SharedKeys.v27776, maskMove557), (EN.Certificate.SharedKeys.v29728,
       maskMove1118)]⟩,
     ⟨(blockIndex 67), (blockIndex 203), mark67, mark203, template330, [
       (EN.Certificate.SharedKeys.v27825, maskMove560), (EN.Certificate.SharedKeys.v29800,
       maskMove1120)]⟩,
     ⟨(blockIndex 67), (blockIndex 204), mark67, mark204, template330, [
       (EN.Certificate.SharedKeys.v27833, maskMove560), (EN.Certificate.SharedKeys.v29806,
       maskMove1120)]⟩,
     ⟨(blockIndex 67), (blockIndex 205), mark67, mark205, template330, [
       (EN.Certificate.SharedKeys.v27816, maskMove560), (EN.Certificate.SharedKeys.v29760,
       maskMove1120)]⟩,
     ⟨(blockIndex 67), (blockIndex 206), mark67, mark206, template330, [
       (EN.Certificate.SharedKeys.v27846, maskMove560), (EN.Certificate.SharedKeys.v29809,
       maskMove1120)]⟩,
     ⟨(blockIndex 67), (blockIndex 207), mark67, mark207, template330, [
       (EN.Certificate.SharedKeys.v27842, maskMove560), (EN.Certificate.SharedKeys.v29807,
       maskMove1120)]⟩,
     ⟨(blockIndex 67), (blockIndex 208), mark67, mark208, template330, [
       (EN.Certificate.SharedKeys.v27844, maskMove560), (EN.Certificate.SharedKeys.v29779,
       maskMove1120)]⟩,
     ⟨(blockIndex 67), (blockIndex 209), mark67, mark209, template330, [
       (EN.Certificate.SharedKeys.v27841, maskMove560), (EN.Certificate.SharedKeys.v29770,
       maskMove1120)]⟩,
     ⟨(blockIndex 67), (blockIndex 210), mark67, mark210, template330, [
       (EN.Certificate.SharedKeys.v27845, maskMove560), (EN.Certificate.SharedKeys.v29794,
       maskMove1120)]⟩,
     ⟨(blockIndex 67), (blockIndex 211), mark67, mark211, template331, [
       (EN.Certificate.SharedKeys.v29083, maskMove569), (EN.Certificate.SharedKeys.v29846,
       maskMove1128)]⟩,
     ⟨(blockIndex 67), (blockIndex 212), mark67, mark212, template331, [
       (EN.Certificate.SharedKeys.v29093, maskMove569), (EN.Certificate.SharedKeys.v29847,
       maskMove1128)]⟩,
     ⟨(blockIndex 67), (blockIndex 213), mark67, mark213, template331, [
       (EN.Certificate.SharedKeys.v29100, maskMove569), (EN.Certificate.SharedKeys.v29849,
       maskMove1128)]⟩,
     ⟨(blockIndex 67), (blockIndex 214), mark67, mark214, template331, [
       (EN.Certificate.SharedKeys.v29098, maskMove569), (EN.Certificate.SharedKeys.v29848,
       maskMove1128)]⟩,
     ⟨(blockIndex 67), (blockIndex 215), mark67, mark215, template331, [
       (EN.Certificate.SharedKeys.v29095, maskMove569), (EN.Certificate.SharedKeys.v29825,
       maskMove1128)]⟩,
     ⟨(blockIndex 67), (blockIndex 216), mark67, mark216, template331, [
       (EN.Certificate.SharedKeys.v29096, maskMove569), (EN.Certificate.SharedKeys.v29835,
       maskMove1129)]⟩] (by checked_rfl)

end Representatives7520

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7552


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 217), mark67, mark217, template331, [
      (EN.Certificate.SharedKeys.v29094, maskMove569), (EN.Certificate.SharedKeys.v29826,
      maskMove1129)]⟩,
     ⟨(blockIndex 67), (blockIndex 218), mark67, mark218, template331, [
       (EN.Certificate.SharedKeys.v29097, maskMove569), (EN.Certificate.SharedKeys.v29841,
       maskMove1128)]⟩,
     ⟨(blockIndex 67), (blockIndex 219), mark67, mark219, template332, [
       (EN.Certificate.SharedKeys.v29149, maskMove571), (EN.Certificate.SharedKeys.v29892,
       maskMove1132)]⟩,
     ⟨(blockIndex 67), (blockIndex 220), mark67, mark220, template332, [
       (EN.Certificate.SharedKeys.v29159, maskMove571), (EN.Certificate.SharedKeys.v29893,
       maskMove1132)]⟩,
     ⟨(blockIndex 67), (blockIndex 221), mark67, mark221, template332, [
       (EN.Certificate.SharedKeys.v29139, maskMove571), (EN.Certificate.SharedKeys.v29862,
       maskMove1132)]⟩,
     ⟨(blockIndex 67), (blockIndex 222), mark67, mark222, template332, [
       (EN.Certificate.SharedKeys.v29166, maskMove571), (EN.Certificate.SharedKeys.v29895,
       maskMove1132)]⟩,
     ⟨(blockIndex 67), (blockIndex 223), mark67, mark223, template332, [
       (EN.Certificate.SharedKeys.v29164, maskMove571), (EN.Certificate.SharedKeys.v29894,
       maskMove1132)]⟩,
     ⟨(blockIndex 67), (blockIndex 224), mark67, mark224, template332, [
       (EN.Certificate.SharedKeys.v29161, maskMove571), (EN.Certificate.SharedKeys.v29871,
       maskMove1132)]⟩,
     ⟨(blockIndex 67), (blockIndex 225), mark67, mark225, template332, [
       (EN.Certificate.SharedKeys.v29162, maskMove571), (EN.Certificate.SharedKeys.v29881,
       maskMove1133)]⟩,
     ⟨(blockIndex 67), (blockIndex 226), mark67, mark226, template332, [
       (EN.Certificate.SharedKeys.v29160, maskMove571), (EN.Certificate.SharedKeys.v29872,
       maskMove1133)]⟩,
     ⟨(blockIndex 67), (blockIndex 227), mark67, mark227, template332, [
       (EN.Certificate.SharedKeys.v29163, maskMove571), (EN.Certificate.SharedKeys.v29887,
       maskMove1132)]⟩,
     ⟨(blockIndex 68), (blockIndex 68), mark68, mark68, template311, [
       (EN.Certificate.SharedKeys.v17134, maskMove206), (EN.Certificate.SharedKeys.v22350,
       maskMove772)]⟩,
     ⟨(blockIndex 68), (blockIndex 69), mark68, mark69, template311, [
       (EN.Certificate.SharedKeys.v17130, maskMove206), (EN.Certificate.SharedKeys.v22347,
       maskMove772)]⟩,
     ⟨(blockIndex 68), (blockIndex 70), mark68, mark70, template311, [
       (EN.Certificate.SharedKeys.v17133, maskMove207), (EN.Certificate.SharedKeys.v22351,
       maskMove773)]⟩,
     ⟨(blockIndex 68), (blockIndex 71), mark68, mark71, template312, [
       (EN.Certificate.SharedKeys.v18619, maskMove210), (EN.Certificate.SharedKeys.v22895,
       maskMove776)]⟩,
     ⟨(blockIndex 68), (blockIndex 72), mark68, mark72, template312, [
       (EN.Certificate.SharedKeys.v18623, maskMove209), (EN.Certificate.SharedKeys.v22900,
       maskMove776)]⟩,
     ⟨(blockIndex 68), (blockIndex 73), mark68, mark73, template312, [
       (EN.Certificate.SharedKeys.v18631, maskMove209), (EN.Certificate.SharedKeys.v22909,
       maskMove776)]⟩,
     ⟨(blockIndex 68), (blockIndex 74), mark68, mark74, template312, [
       (EN.Certificate.SharedKeys.v18626, maskMove209), (EN.Certificate.SharedKeys.v22905,
       maskMove776)]⟩,
     ⟨(blockIndex 68), (blockIndex 75), mark68, mark75, template312, [
       (EN.Certificate.SharedKeys.v18628, maskMove209), (EN.Certificate.SharedKeys.v22905,
       maskMove777)]⟩,
     ⟨(blockIndex 68), (blockIndex 76), mark68, mark76, template312, [
       (EN.Certificate.SharedKeys.v18630, maskMove210), (EN.Certificate.SharedKeys.v22910,
       maskMove776)]⟩,
     ⟨(blockIndex 68), (blockIndex 77), mark68, mark77, template313, [
       (EN.Certificate.SharedKeys.v18722, maskMove213), (EN.Certificate.SharedKeys.v22978,
       maskMove779)]⟩,
     ⟨(blockIndex 68), (blockIndex 78), mark68, mark78, template313, [
       (EN.Certificate.SharedKeys.v18726, maskMove212), (EN.Certificate.SharedKeys.v22985,
       maskMove779)]⟩,
     ⟨(blockIndex 68), (blockIndex 79), mark68, mark79, template313, [
       (EN.Certificate.SharedKeys.v18714, maskMove212), (EN.Certificate.SharedKeys.v22961,
       maskMove779)]⟩,
     ⟨(blockIndex 68), (blockIndex 80), mark68, mark80, template313, [
       (EN.Certificate.SharedKeys.v18734, maskMove212), (EN.Certificate.SharedKeys.v23000,
       maskMove779)]⟩,
     ⟨(blockIndex 68), (blockIndex 81), mark68, mark81, template313, [
       (EN.Certificate.SharedKeys.v18729, maskMove212), (EN.Certificate.SharedKeys.v22996,
       maskMove779)]⟩,
     ⟨(blockIndex 68), (blockIndex 82), mark68, mark82, template313, [
       (EN.Certificate.SharedKeys.v18731, maskMove212), (EN.Certificate.SharedKeys.v22991,
       maskMove779)]⟩,
     ⟨(blockIndex 68), (blockIndex 83), mark68, mark83, template313, [
       (EN.Certificate.SharedKeys.v18733, maskMove213), (EN.Certificate.SharedKeys.v23001,
       maskMove779)]⟩,
     ⟨(blockIndex 68), (blockIndex 84), mark68, mark84, template314, [
       (EN.Certificate.SharedKeys.v18967, maskMove221), (EN.Certificate.SharedKeys.v26069,
       maskMove790)]⟩,
     ⟨(blockIndex 68), (blockIndex 85), mark68, mark85, template314, [
       (EN.Certificate.SharedKeys.v18976, maskMove221), (EN.Certificate.SharedKeys.v26084,
       maskMove790)]⟩,
     ⟨(blockIndex 68), (blockIndex 86), mark68, mark86, template314, [
       (EN.Certificate.SharedKeys.v18984, maskMove221), (EN.Certificate.SharedKeys.v26105,
       maskMove790)]⟩,
     ⟨(blockIndex 68), (blockIndex 87), mark68, mark87, template314, [
       (EN.Certificate.SharedKeys.v18980, maskMove221), (EN.Certificate.SharedKeys.v26095,
       maskMove790)]⟩,
     ⟨(blockIndex 68), (blockIndex 88), mark68, mark88, template314, [
       (EN.Certificate.SharedKeys.v18985, maskMove221), (EN.Certificate.SharedKeys.v26102,
       maskMove790)]⟩] (by checked_rfl)

end Representatives7552

namespace Representatives7584


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 89), mark68, mark89, template314, [
      (EN.Certificate.SharedKeys.v18981, maskMove222), (EN.Certificate.SharedKeys.v26090,
      maskMove790)]⟩,
     ⟨(blockIndex 68), (blockIndex 90), mark68, mark90, template315, [
       (EN.Certificate.SharedKeys.v19106, maskMove224), (EN.Certificate.SharedKeys.v26179,
       maskMove792)]⟩,
     ⟨(blockIndex 68), (blockIndex 91), mark68, mark91, template315, [
       (EN.Certificate.SharedKeys.v19127, maskMove224), (EN.Certificate.SharedKeys.v26194,
       maskMove792)]⟩,
     ⟨(blockIndex 68), (blockIndex 92), mark68, mark92, template315, [
       (EN.Certificate.SharedKeys.v19114, maskMove224), (EN.Certificate.SharedKeys.v26170,
       maskMove792)]⟩,
     ⟨(blockIndex 68), (blockIndex 93), mark68, mark93, template315, [
       (EN.Certificate.SharedKeys.v19142, maskMove224), (EN.Certificate.SharedKeys.v26215,
       maskMove792)]⟩,
     ⟨(blockIndex 68), (blockIndex 94), mark68, mark94, template315, [
       (EN.Certificate.SharedKeys.v19136, maskMove224), (EN.Certificate.SharedKeys.v26205,
       maskMove792)]⟩,
     ⟨(blockIndex 68), (blockIndex 95), mark68, mark95, template315, [
       (EN.Certificate.SharedKeys.v19141, maskMove224), (EN.Certificate.SharedKeys.v26212,
       maskMove792)]⟩,
     ⟨(blockIndex 68), (blockIndex 96), mark68, mark96, template315, [
       (EN.Certificate.SharedKeys.v19132, maskMove224), (EN.Certificate.SharedKeys.v26200,
       maskMove792)]⟩,
     ⟨(blockIndex 68), (blockIndex 97), mark68, mark97, template316, [
       (EN.Certificate.SharedKeys.v22891, maskMove233), (EN.Certificate.SharedKeys.v26992,
       maskMove803)]⟩,
     ⟨(blockIndex 68), (blockIndex 98), mark68, mark98, template316, [
       (EN.Certificate.SharedKeys.v22902, maskMove233), (EN.Certificate.SharedKeys.v26997,
       maskMove802)]⟩,
     ⟨(blockIndex 68), (blockIndex 99), mark68, mark99, template316, [
       (EN.Certificate.SharedKeys.v22914, maskMove233), (EN.Certificate.SharedKeys.v27012,
       maskMove802)]⟩,
     ⟨(blockIndex 68), (blockIndex 100), mark68, mark100, template316, [
       (EN.Certificate.SharedKeys.v22907, maskMove233), (EN.Certificate.SharedKeys.v27011,
       maskMove802)]⟩,
     ⟨(blockIndex 68), (blockIndex 101), mark68, mark101, template316, [
       (EN.Certificate.SharedKeys.v22913, maskMove233), (EN.Certificate.SharedKeys.v27003,
       maskMove802)]⟩,
     ⟨(blockIndex 68), (blockIndex 102), mark68, mark102, template316, [
       (EN.Certificate.SharedKeys.v22915, maskMove233), (EN.Certificate.SharedKeys.v27009,
       maskMove803)]⟩,
     ⟨(blockIndex 68), (blockIndex 103), mark68, mark103, template316, [
       (EN.Certificate.SharedKeys.v22908, maskMove234), (EN.Certificate.SharedKeys.v27004,
       maskMove803)]⟩,
     ⟨(blockIndex 68), (blockIndex 104), mark68, mark104, template317, [
       (EN.Certificate.SharedKeys.v22973, maskMove237), (EN.Certificate.SharedKeys.v27030,
       maskMove806)]⟩,
     ⟨(blockIndex 68), (blockIndex 105), mark68, mark105, template317, [
       (EN.Certificate.SharedKeys.v22988, maskMove237), (EN.Certificate.SharedKeys.v27035,
       maskMove805)]⟩,
     ⟨(blockIndex 68), (blockIndex 106), mark68, mark106, template317, [
       (EN.Certificate.SharedKeys.v22964, maskMove237), (EN.Certificate.SharedKeys.v27020,
       maskMove805)]⟩,
     ⟨(blockIndex 68), (blockIndex 107), mark68, mark107, template317, [
       (EN.Certificate.SharedKeys.v23009, maskMove237), (EN.Certificate.SharedKeys.v27050,
       maskMove805)]⟩,
     ⟨(blockIndex 68), (blockIndex 108), mark68, mark108, template317, [
       (EN.Certificate.SharedKeys.v22999, maskMove237), (EN.Certificate.SharedKeys.v27049,
       maskMove805)]⟩,
     ⟨(blockIndex 68), (blockIndex 109), mark68, mark109, template317, [
       (EN.Certificate.SharedKeys.v23006, maskMove237), (EN.Certificate.SharedKeys.v27041,
       maskMove805)]⟩,
     ⟨(blockIndex 68), (blockIndex 110), mark68, mark110, template317, [
       (EN.Certificate.SharedKeys.v23008, maskMove237), (EN.Certificate.SharedKeys.v27047,
       maskMove806)]⟩,
     ⟨(blockIndex 68), (blockIndex 111), mark68, mark111, template317, [
       (EN.Certificate.SharedKeys.v22994, maskMove237), (EN.Certificate.SharedKeys.v27042,
       maskMove806)]⟩,
     ⟨(blockIndex 68), (blockIndex 121), mark68, mark121, template318, [
       (EN.Certificate.SharedKeys.v24553, maskMove333), (EN.Certificate.SharedKeys.v27536,
       maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 122), mark68, mark122, template318, [
       (EN.Certificate.SharedKeys.v24547, maskMove331), (EN.Certificate.SharedKeys.v27530,
       maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 123), mark68, mark123, template318, [
       (EN.Certificate.SharedKeys.v24547, maskMove332), (EN.Certificate.SharedKeys.v27515,
       maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 124), mark68, mark124, template318, [
       (EN.Certificate.SharedKeys.v24558, maskMove331), (EN.Certificate.SharedKeys.v27545,
       maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 125), mark68, mark125, template318, [
       (EN.Certificate.SharedKeys.v24556, maskMove331), (EN.Certificate.SharedKeys.v27541,
       maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 126), mark68, mark126, template318, [
       (EN.Certificate.SharedKeys.v24560, maskMove331), (EN.Certificate.SharedKeys.v27547,
       maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 127), mark68, mark127, template319, [
       (EN.Certificate.SharedKeys.v24865, maskMove342), (EN.Certificate.SharedKeys.v27774,
       maskMove922)]⟩,
     ⟨(blockIndex 68), (blockIndex 128), mark68, mark128, template319, [
       (EN.Certificate.SharedKeys.v24861, maskMove342), (EN.Certificate.SharedKeys.v27769,
       maskMove922)]⟩,
     ⟨(blockIndex 68), (blockIndex 132), mark68, mark132, template319, [
       (EN.Certificate.SharedKeys.v24866, maskMove344), (EN.Certificate.SharedKeys.v27777,
       maskMove923)]⟩] (by checked_rfl)

end Representatives7584

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7616


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 133), mark68, mark133, template320, [
      (EN.Certificate.SharedKeys.v24913, maskMove347), (EN.Certificate.SharedKeys.v27843,
      maskMove925)]⟩,
     ⟨(blockIndex 68), (blockIndex 134), mark68, mark134, template320, [
       (EN.Certificate.SharedKeys.v24907, maskMove347), (EN.Certificate.SharedKeys.v27836,
       maskMove925)]⟩,
     ⟨(blockIndex 68), (blockIndex 135), mark68, mark135, template320, [
       (EN.Certificate.SharedKeys.v24892, maskMove347), (EN.Certificate.SharedKeys.v27819,
       maskMove925)]⟩,
     ⟨(blockIndex 68), (blockIndex 136), mark68, mark136, template320, [
       (EN.Certificate.SharedKeys.v24925, maskMove347), (EN.Certificate.SharedKeys.v27858,
       maskMove925)]⟩,
     ⟨(blockIndex 68), (blockIndex 137), mark68, mark137, template320, [
       (EN.Certificate.SharedKeys.v24922, maskMove347), (EN.Certificate.SharedKeys.v27854,
       maskMove925)]⟩,
     ⟨(blockIndex 68), (blockIndex 138), mark68, mark138, template320, [
       (EN.Certificate.SharedKeys.v24918, maskMove347), (EN.Certificate.SharedKeys.v27849,
       maskMove925)]⟩,
     ⟨(blockIndex 68), (blockIndex 139), mark68, mark139, template320, [
       (EN.Certificate.SharedKeys.v24926, maskMove347), (EN.Certificate.SharedKeys.v27860,
       maskMove925)]⟩,
     ⟨(blockIndex 68), (blockIndex 140), mark68, mark140, template321, [
       (EN.Certificate.SharedKeys.v27446, maskMove355), (EN.Certificate.SharedKeys.v29668,
       maskMove932)]⟩,
     ⟨(blockIndex 68), (blockIndex 141), mark68, mark141, template321, [
       (EN.Certificate.SharedKeys.v27455, maskMove354), (EN.Certificate.SharedKeys.v29672,
       maskMove931)]⟩,
     ⟨(blockIndex 68), (blockIndex 142), mark68, mark142, template321, [
       (EN.Certificate.SharedKeys.v27456, maskMove355), (EN.Certificate.SharedKeys.v29675,
       maskMove931)]⟩,
     ⟨(blockIndex 68), (blockIndex 143), mark68, mark143, template321, [
       (EN.Certificate.SharedKeys.v27458, maskMove355), (EN.Certificate.SharedKeys.v29674,
       maskMove931)]⟩,
     ⟨(blockIndex 68), (blockIndex 144), mark68, mark144, template321, [
       (EN.Certificate.SharedKeys.v27450, maskMove355), (EN.Certificate.SharedKeys.v29668,
       maskMove934)]⟩,
     ⟨(blockIndex 68), (blockIndex 145), mark68, mark145, template321, [
       (EN.Certificate.SharedKeys.v27459, maskMove355), (EN.Certificate.SharedKeys.v29672,
       maskMove933)]⟩,
     ⟨(blockIndex 68), (blockIndex 146), mark68, mark146, template322, [
       (EN.Certificate.SharedKeys.v27526, maskMove358), (EN.Certificate.SharedKeys.v29690,
       maskMove937)]⟩,
     ⟨(blockIndex 68), (blockIndex 147), mark68, mark147, template322, [
       (EN.Certificate.SharedKeys.v27533, maskMove358), (EN.Certificate.SharedKeys.v29694,
       maskMove936)]⟩,
     ⟨(blockIndex 68), (blockIndex 148), mark68, mark148, template322, [
       (EN.Certificate.SharedKeys.v27518, maskMove358), (EN.Certificate.SharedKeys.v29681,
       maskMove936)]⟩,
     ⟨(blockIndex 68), (blockIndex 149), mark68, mark149, template322, [
       (EN.Certificate.SharedKeys.v27554, maskMove358), (EN.Certificate.SharedKeys.v29697,
       maskMove936)]⟩,
     ⟨(blockIndex 68), (blockIndex 150), mark68, mark150, template322, [
       (EN.Certificate.SharedKeys.v27544, maskMove358), (EN.Certificate.SharedKeys.v29696,
       maskMove936)]⟩,
     ⟨(blockIndex 68), (blockIndex 151), mark68, mark151, template322, [
       (EN.Certificate.SharedKeys.v27551, maskMove358), (EN.Certificate.SharedKeys.v29690,
       maskMove939)]⟩,
     ⟨(blockIndex 68), (blockIndex 152), mark68, mark152, template322, [
       (EN.Certificate.SharedKeys.v27553, maskMove358), (EN.Certificate.SharedKeys.v29694,
       maskMove938)]⟩,
     ⟨(blockIndex 68), (blockIndex 153), mark68, mark153, template323, [
       (EN.Certificate.SharedKeys.v28441, maskMove372), (EN.Certificate.SharedKeys.v29742,
       maskMove949)]⟩,
     ⟨(blockIndex 68), (blockIndex 154), mark68, mark154, template323, [
       (EN.Certificate.SharedKeys.v28456, maskMove372), (EN.Certificate.SharedKeys.v29746,
       maskMove949)]⟩,
     ⟨(blockIndex 68), (blockIndex 155), mark68, mark155, template323, [
       (EN.Certificate.SharedKeys.v28477, maskMove372), (EN.Certificate.SharedKeys.v29751,
       maskMove949)]⟩,
     ⟨(blockIndex 68), (blockIndex 156), mark68, mark156, template323, [
       (EN.Certificate.SharedKeys.v28474, maskMove372), (EN.Certificate.SharedKeys.v29749,
       maskMove949)]⟩,
     ⟨(blockIndex 68), (blockIndex 157), mark68, mark157, template323, [
       (EN.Certificate.SharedKeys.v28462, maskMove372), (EN.Certificate.SharedKeys.v29707,
       maskMove949)]⟩,
     ⟨(blockIndex 68), (blockIndex 158), mark68, mark158, template323, [
       (EN.Certificate.SharedKeys.v28467, maskMove372), (EN.Certificate.SharedKeys.v29724,
       maskMove949)]⟩,
     ⟨(blockIndex 68), (blockIndex 159), mark68, mark159, template323, [
       (EN.Certificate.SharedKeys.v28471, maskMove372), (EN.Certificate.SharedKeys.v29731,
       maskMove949)]⟩,
     ⟨(blockIndex 68), (blockIndex 160), mark68, mark160, template324, [
       (EN.Certificate.SharedKeys.v28496, maskMove374), (EN.Certificate.SharedKeys.v29808,
       maskMove951)]⟩,
     ⟨(blockIndex 68), (blockIndex 161), mark68, mark161, template324, [
       (EN.Certificate.SharedKeys.v28511, maskMove374), (EN.Certificate.SharedKeys.v29812,
       maskMove951)]⟩,
     ⟨(blockIndex 68), (blockIndex 162), mark68, mark162, template324, [
       (EN.Certificate.SharedKeys.v28487, maskMove374), (EN.Certificate.SharedKeys.v29763,
       maskMove951)]⟩,
     ⟨(blockIndex 68), (blockIndex 163), mark68, mark163, template324, [
       (EN.Certificate.SharedKeys.v28532, maskMove374), (EN.Certificate.SharedKeys.v29817,
       maskMove951)]⟩,
     ⟨(blockIndex 68), (blockIndex 164), mark68, mark164, template324, [
       (EN.Certificate.SharedKeys.v28529, maskMove374), (EN.Certificate.SharedKeys.v29815,
       maskMove951)]⟩] (by checked_rfl)

end Representatives7616

namespace Representatives7648


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 165), mark68, mark165, template324, [
      (EN.Certificate.SharedKeys.v28517, maskMove374), (EN.Certificate.SharedKeys.v29773,
      maskMove951)]⟩,
     ⟨(blockIndex 68), (blockIndex 166), mark68, mark166, template324, [
       (EN.Certificate.SharedKeys.v28522, maskMove374), (EN.Certificate.SharedKeys.v29790,
       maskMove951)]⟩,
     ⟨(blockIndex 68), (blockIndex 167), mark68, mark167, template324, [
       (EN.Certificate.SharedKeys.v28526, maskMove374), (EN.Certificate.SharedKeys.v29797,
       maskMove951)]⟩,
     ⟨(blockIndex 68), (blockIndex 168), mark68, mark168, template325, [
       (EN.Certificate.SharedKeys.v24863, maskMove492), (EN.Certificate.SharedKeys.v28448,
       maskMove1064)]⟩,
     ⟨(blockIndex 68), (blockIndex 169), mark68, mark169, template325, [
       (EN.Certificate.SharedKeys.v24862, maskMove491), (EN.Certificate.SharedKeys.v28455,
       maskMove1064)]⟩,
     ⟨(blockIndex 68), (blockIndex 170), mark68, mark170, template325, [
       (EN.Certificate.SharedKeys.v24867, maskMove491), (EN.Certificate.SharedKeys.v28475,
       maskMove1064)]⟩,
     ⟨(blockIndex 68), (blockIndex 171), mark68, mark171, template325, [
       (EN.Certificate.SharedKeys.v24863, maskMove493), (EN.Certificate.SharedKeys.v28473,
       maskMove1064)]⟩,
     ⟨(blockIndex 68), (blockIndex 172), mark68, mark172, template325, [
       (EN.Certificate.SharedKeys.v24862, maskMove494), (EN.Certificate.SharedKeys.v28461,
       maskMove1064)]⟩,
     ⟨(blockIndex 68), (blockIndex 173), mark68, mark173, template325, [
       (EN.Certificate.SharedKeys.v24868, maskMove491), (EN.Certificate.SharedKeys.v28470,
       maskMove1064)]⟩,
     ⟨(blockIndex 68), (blockIndex 174), mark68, mark174, template326, [
       (EN.Certificate.SharedKeys.v24902, maskMove496), (EN.Certificate.SharedKeys.v28503,
       maskMove1067)]⟩,
     ⟨(blockIndex 68), (blockIndex 175), mark68, mark175, template326, [
       (EN.Certificate.SharedKeys.v24909, maskMove496), (EN.Certificate.SharedKeys.v28510,
       maskMove1067)]⟩,
     ⟨(blockIndex 68), (blockIndex 176), mark68, mark176, template326, [
       (EN.Certificate.SharedKeys.v24894, maskMove496), (EN.Certificate.SharedKeys.v28486,
       maskMove1067)]⟩,
     ⟨(blockIndex 68), (blockIndex 177), mark68, mark177, template326, [
       (EN.Certificate.SharedKeys.v24930, maskMove496), (EN.Certificate.SharedKeys.v28530,
       maskMove1067)]⟩,
     ⟨(blockIndex 68), (blockIndex 178), mark68, mark178, template326, [
       (EN.Certificate.SharedKeys.v24924, maskMove496), (EN.Certificate.SharedKeys.v28528,
       maskMove1067)]⟩,
     ⟨(blockIndex 68), (blockIndex 179), mark68, mark179, template326, [
       (EN.Certificate.SharedKeys.v24920, maskMove496), (EN.Certificate.SharedKeys.v28516,
       maskMove1067)]⟩,
     ⟨(blockIndex 68), (blockIndex 180), mark68, mark180, template326, [
       (EN.Certificate.SharedKeys.v24929, maskMove496), (EN.Certificate.SharedKeys.v28525,
       maskMove1067)]⟩,
     ⟨(blockIndex 68), (blockIndex 181), mark68, mark181, template327, [
       (EN.Certificate.SharedKeys.v27295, maskMove510), (EN.Certificate.SharedKeys.v29099,
       maskMove1078)]⟩,
     ⟨(blockIndex 68), (blockIndex 182), mark68, mark182, template327, [
       (EN.Certificate.SharedKeys.v27294, maskMove505), (EN.Certificate.SharedKeys.v29107,
       maskMove1078)]⟩,
     ⟨(blockIndex 68), (blockIndex 183), mark68, mark183, template327, [
       (EN.Certificate.SharedKeys.v27300, maskMove505), (EN.Certificate.SharedKeys.v29134,
       maskMove1078)]⟩,
     ⟨(blockIndex 68), (blockIndex 184), mark68, mark184, template327, [
       (EN.Certificate.SharedKeys.v27298, maskMove505), (EN.Certificate.SharedKeys.v29132,
       maskMove1078)]⟩,
     ⟨(blockIndex 68), (blockIndex 185), mark68, mark185, template327, [
       (EN.Certificate.SharedKeys.v27298, maskMove506), (EN.Certificate.SharedKeys.v29114,
       maskMove1078)]⟩,
     ⟨(blockIndex 68), (blockIndex 186), mark68, mark186, template327, [
       (EN.Certificate.SharedKeys.v27299, maskMove510), (EN.Certificate.SharedKeys.v29120,
       maskMove1078)]⟩,
     ⟨(blockIndex 68), (blockIndex 187), mark68, mark187, template327, [
       (EN.Certificate.SharedKeys.v27301, maskMove506), (EN.Certificate.SharedKeys.v29129,
       maskMove1078)]⟩,
     ⟨(blockIndex 68), (blockIndex 188), mark68, mark188, template328, [
       (EN.Certificate.SharedKeys.v27317, maskMove513), (EN.Certificate.SharedKeys.v29165,
       maskMove1080)]⟩,
     ⟨(blockIndex 68), (blockIndex 189), mark68, mark189, template328, [
       (EN.Certificate.SharedKeys.v27322, maskMove512), (EN.Certificate.SharedKeys.v29173,
       maskMove1080)]⟩,
     ⟨(blockIndex 68), (blockIndex 190), mark68, mark190, template328, [
       (EN.Certificate.SharedKeys.v27308, maskMove512), (EN.Certificate.SharedKeys.v29146,
       maskMove1080)]⟩,
     ⟨(blockIndex 68), (blockIndex 191), mark68, mark191, template328, [
       (EN.Certificate.SharedKeys.v27334, maskMove512), (EN.Certificate.SharedKeys.v29200,
       maskMove1080)]⟩,
     ⟨(blockIndex 68), (blockIndex 192), mark68, mark192, template328, [
       (EN.Certificate.SharedKeys.v27333, maskMove512), (EN.Certificate.SharedKeys.v29198,
       maskMove1080)]⟩,
     ⟨(blockIndex 68), (blockIndex 193), mark68, mark193, template328, [
       (EN.Certificate.SharedKeys.v27327, maskMove512), (EN.Certificate.SharedKeys.v29180,
       maskMove1080)]⟩,
     ⟨(blockIndex 68), (blockIndex 194), mark68, mark194, template328, [
       (EN.Certificate.SharedKeys.v27328, maskMove513), (EN.Certificate.SharedKeys.v29186,
       maskMove1080)]⟩,
     ⟨(blockIndex 68), (blockIndex 195), mark68, mark195, template328, [
       (EN.Certificate.SharedKeys.v27331, maskMove512), (EN.Certificate.SharedKeys.v29195,
       maskMove1080)]⟩,
     ⟨(blockIndex 68), (blockIndex 196), mark68, mark196, template329, [
       (EN.Certificate.SharedKeys.v27765, maskMove557), (EN.Certificate.SharedKeys.v29738,
       maskMove1118)]⟩] (by checked_rfl)

end Representatives7648

end EN.Certificate.ReplayFlagActions.Block325
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7680


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 197), mark68, mark197, template329, [
      (EN.Certificate.SharedKeys.v27772, maskMove557), (EN.Certificate.SharedKeys.v29747,
      maskMove1118)]⟩,
     ⟨(blockIndex 68), (blockIndex 198), mark68, mark198, template329, [
       (EN.Certificate.SharedKeys.v27780, maskMove558), (EN.Certificate.SharedKeys.v29753,
       maskMove1118)]⟩,
     ⟨(blockIndex 68), (blockIndex 199), mark68, mark199, template329, [
       (EN.Certificate.SharedKeys.v27771, maskMove558), (EN.Certificate.SharedKeys.v29750,
       maskMove1118)]⟩,
     ⟨(blockIndex 68), (blockIndex 200), mark68, mark200, template329, [
       (EN.Certificate.SharedKeys.v27779, maskMove558), (EN.Certificate.SharedKeys.v29717,
       maskMove1118)]⟩,
     ⟨(blockIndex 68), (blockIndex 201), mark68, mark201, template329, [
       (EN.Certificate.SharedKeys.v27764, maskMove558), (EN.Certificate.SharedKeys.v29708,
       maskMove1118)]⟩,
     ⟨(blockIndex 68), (blockIndex 202), mark68, mark202, template329, [
       (EN.Certificate.SharedKeys.v27781, maskMove557), (EN.Certificate.SharedKeys.v29732,
       maskMove1118)]⟩,
     ⟨(blockIndex 68), (blockIndex 203), mark68, mark203, template330, [
       (EN.Certificate.SharedKeys.v27831, maskMove560), (EN.Certificate.SharedKeys.v29804,
       maskMove1120)]⟩,
     ⟨(blockIndex 68), (blockIndex 204), mark68, mark204, template330, [
       (EN.Certificate.SharedKeys.v27839, maskMove560), (EN.Certificate.SharedKeys.v29813,
       maskMove1120)]⟩,
     ⟨(blockIndex 68), (blockIndex 205), mark68, mark205, template330, [
       (EN.Certificate.SharedKeys.v27822, maskMove560), (EN.Certificate.SharedKeys.v29764,
       maskMove1120)]⟩,
     ⟨(blockIndex 68), (blockIndex 206), mark68, mark206, template330, [
       (EN.Certificate.SharedKeys.v27867, maskMove560), (EN.Certificate.SharedKeys.v29819,
       maskMove1120)]⟩,
     ⟨(blockIndex 68), (blockIndex 207), mark68, mark207, template330, [
       (EN.Certificate.SharedKeys.v27857, maskMove560), (EN.Certificate.SharedKeys.v29816,
       maskMove1120)]⟩,
     ⟨(blockIndex 68), (blockIndex 208), mark68, mark208, template330, [
       (EN.Certificate.SharedKeys.v27864, maskMove560), (EN.Certificate.SharedKeys.v29783,
       maskMove1120)]⟩,
     ⟨(blockIndex 68), (blockIndex 209), mark68, mark209, template330, [
       (EN.Certificate.SharedKeys.v27852, maskMove560), (EN.Certificate.SharedKeys.v29774,
       maskMove1120)]⟩,
     ⟨(blockIndex 68), (blockIndex 210), mark68, mark210, template330, [
       (EN.Certificate.SharedKeys.v27866, maskMove560), (EN.Certificate.SharedKeys.v29798,
       maskMove1120)]⟩,
     ⟨(blockIndex 68), (blockIndex 211), mark68, mark211, template331, [
       (EN.Certificate.SharedKeys.v29091, maskMove569), (EN.Certificate.SharedKeys.v29850,
       maskMove1129)]⟩,
     ⟨(blockIndex 68), (blockIndex 212), mark68, mark212, template331, [
       (EN.Certificate.SharedKeys.v29108, maskMove569), (EN.Certificate.SharedKeys.v29853,
       maskMove1128)]⟩,
     ⟨(blockIndex 68), (blockIndex 213), mark68, mark213, template331, [
       (EN.Certificate.SharedKeys.v29136, maskMove569), (EN.Certificate.SharedKeys.v29856,
       maskMove1128)]⟩,
     ⟨(blockIndex 68), (blockIndex 214), mark68, mark214, template331, [
       (EN.Certificate.SharedKeys.v29133, maskMove569), (EN.Certificate.SharedKeys.v29855,
       maskMove1128)]⟩,
     ⟨(blockIndex 68), (blockIndex 215), mark68, mark215, template331, [
       (EN.Certificate.SharedKeys.v29121, maskMove569), (EN.Certificate.SharedKeys.v29829,
       maskMove1128)]⟩,
     ⟨(blockIndex 68), (blockIndex 216), mark68, mark216, template331, [
       (EN.Certificate.SharedKeys.v29126, maskMove569), (EN.Certificate.SharedKeys.v29839,
       maskMove1129)]⟩,
     ⟨(blockIndex 68), (blockIndex 217), mark68, mark217, template331, [
       (EN.Certificate.SharedKeys.v29115, maskMove569), (EN.Certificate.SharedKeys.v29830,
       maskMove1129)]⟩,
     ⟨(blockIndex 68), (blockIndex 218), mark68, mark218, template331, [
       (EN.Certificate.SharedKeys.v29130, maskMove569), (EN.Certificate.SharedKeys.v29844,
       maskMove1128)]⟩,
     ⟨(blockIndex 68), (blockIndex 219), mark68, mark219, template332, [
       (EN.Certificate.SharedKeys.v29157, maskMove571), (EN.Certificate.SharedKeys.v29896,
       maskMove1133)]⟩,
     ⟨(blockIndex 68), (blockIndex 220), mark68, mark220, template332, [
       (EN.Certificate.SharedKeys.v29174, maskMove571), (EN.Certificate.SharedKeys.v29899,
       maskMove1132)]⟩,
     ⟨(blockIndex 68), (blockIndex 221), mark68, mark221, template332, [
       (EN.Certificate.SharedKeys.v29147, maskMove571), (EN.Certificate.SharedKeys.v29865,
       maskMove1132)]⟩,
     ⟨(blockIndex 68), (blockIndex 222), mark68, mark222, template332, [
       (EN.Certificate.SharedKeys.v29202, maskMove571), (EN.Certificate.SharedKeys.v29902,
       maskMove1132)]⟩,
     ⟨(blockIndex 68), (blockIndex 223), mark68, mark223, template332, [
       (EN.Certificate.SharedKeys.v29199, maskMove571), (EN.Certificate.SharedKeys.v29901,
       maskMove1132)]⟩,
     ⟨(blockIndex 68), (blockIndex 224), mark68, mark224, template332, [
       (EN.Certificate.SharedKeys.v29187, maskMove571), (EN.Certificate.SharedKeys.v29875,
       maskMove1132)]⟩,
     ⟨(blockIndex 68), (blockIndex 225), mark68, mark225, template332, [
       (EN.Certificate.SharedKeys.v29192, maskMove571), (EN.Certificate.SharedKeys.v29885,
       maskMove1133)]⟩,
     ⟨(blockIndex 68), (blockIndex 226), mark68, mark226, template332, [
       (EN.Certificate.SharedKeys.v29181, maskMove571), (EN.Certificate.SharedKeys.v29876,
       maskMove1133)]⟩,
     ⟨(blockIndex 68), (blockIndex 227), mark68, mark227, template332, [
       (EN.Certificate.SharedKeys.v29196, maskMove571), (EN.Certificate.SharedKeys.v29890,
       maskMove1132)]⟩,
     ⟨(blockIndex 69), (blockIndex 69), mark69, mark69, template311, [
       (EN.Certificate.SharedKeys.v17128, maskMove206), (EN.Certificate.SharedKeys.v22346,
       maskMove772)]⟩] (by checked_rfl)

end Representatives7680

namespace Representatives7712


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 70), mark69, mark70, template311, [
      (EN.Certificate.SharedKeys.v17129, maskMove207), (EN.Certificate.SharedKeys.v22348,
      maskMove773)]⟩,
     ⟨(blockIndex 69), (blockIndex 71), mark69, mark71, template312, [
       (EN.Certificate.SharedKeys.v18615, maskMove210), (EN.Certificate.SharedKeys.v22894,
       maskMove776)]⟩,
     ⟨(blockIndex 69), (blockIndex 72), mark69, mark72, template312, [
       (EN.Certificate.SharedKeys.v18621, maskMove209), (EN.Certificate.SharedKeys.v22899,
       maskMove776)]⟩,
     ⟨(blockIndex 69), (blockIndex 73), mark69, mark73, template312, [
       (EN.Certificate.SharedKeys.v18626, maskMove209), (EN.Certificate.SharedKeys.v22905,
       maskMove776)]⟩,
     ⟨(blockIndex 69), (blockIndex 74), mark69, mark74, template312, [
       (EN.Certificate.SharedKeys.v18624, maskMove209), (EN.Certificate.SharedKeys.v22903,
       maskMove776)]⟩,
     ⟨(blockIndex 69), (blockIndex 75), mark69, mark75, template312, [
       (EN.Certificate.SharedKeys.v18625, maskMove209), (EN.Certificate.SharedKeys.v22904,
       maskMove776)]⟩,
     ⟨(blockIndex 69), (blockIndex 76), mark69, mark76, template312, [
       (EN.Certificate.SharedKeys.v18625, maskMove210), (EN.Certificate.SharedKeys.v22906,
       maskMove776)]⟩,
     ⟨(blockIndex 69), (blockIndex 77), mark69, mark77, template313, [
       (EN.Certificate.SharedKeys.v18718, maskMove213), (EN.Certificate.SharedKeys.v22977,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 78), mark69, mark78, template313, [
       (EN.Certificate.SharedKeys.v18724, maskMove212), (EN.Certificate.SharedKeys.v22984,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 79), mark69, mark79, template313, [
       (EN.Certificate.SharedKeys.v18712, maskMove212), (EN.Certificate.SharedKeys.v22960,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 80), mark69, mark80, template313, [
       (EN.Certificate.SharedKeys.v18729, maskMove212), (EN.Certificate.SharedKeys.v22996,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 81), mark69, mark81, template313, [
       (EN.Certificate.SharedKeys.v18727, maskMove212), (EN.Certificate.SharedKeys.v22995,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 82), mark69, mark82, template313, [
       (EN.Certificate.SharedKeys.v18728, maskMove212), (EN.Certificate.SharedKeys.v22990,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 83), mark69, mark83, template313, [
       (EN.Certificate.SharedKeys.v18728, maskMove213), (EN.Certificate.SharedKeys.v22997,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 84), mark69, mark84, template314, [
       (EN.Certificate.SharedKeys.v18965, maskMove221), (EN.Certificate.SharedKeys.v26065,
       maskMove790)]⟩,
     ⟨(blockIndex 69), (blockIndex 85), mark69, mark85, template314, [
       (EN.Certificate.SharedKeys.v18974, maskMove221), (EN.Certificate.SharedKeys.v26080,
       maskMove790)]⟩,
     ⟨(blockIndex 69), (blockIndex 86), mark69, mark86, template314, [
       (EN.Certificate.SharedKeys.v18980, maskMove221), (EN.Certificate.SharedKeys.v26095,
       maskMove790)]⟩,
     ⟨(blockIndex 69), (blockIndex 87), mark69, mark87, template314, [
       (EN.Certificate.SharedKeys.v18977, maskMove221), (EN.Certificate.SharedKeys.v26091,
       maskMove790)]⟩,
     ⟨(blockIndex 69), (blockIndex 88), mark69, mark88, template314, [
       (EN.Certificate.SharedKeys.v18981, maskMove221), (EN.Certificate.SharedKeys.v26093,
       maskMove790)]⟩,
     ⟨(blockIndex 69), (blockIndex 89), mark69, mark89, template314, [
       (EN.Certificate.SharedKeys.v18978, maskMove221), (EN.Certificate.SharedKeys.v26086,
       maskMove790)]⟩,
     ⟨(blockIndex 69), (blockIndex 90), mark69, mark90, template315, [
       (EN.Certificate.SharedKeys.v19103, maskMove224), (EN.Certificate.SharedKeys.v26175,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 91), mark69, mark91, template315, [
       (EN.Certificate.SharedKeys.v19124, maskMove224), (EN.Certificate.SharedKeys.v26190,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 92), mark69, mark92, template315, [
       (EN.Certificate.SharedKeys.v19111, maskMove224), (EN.Certificate.SharedKeys.v26166,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 93), mark69, mark93, template315, [
       (EN.Certificate.SharedKeys.v19136, maskMove224), (EN.Certificate.SharedKeys.v26205,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 94), mark69, mark94, template315, [
       (EN.Certificate.SharedKeys.v19133, maskMove224), (EN.Certificate.SharedKeys.v26201,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 95), mark69, mark95, template315, [
       (EN.Certificate.SharedKeys.v19135, maskMove224), (EN.Certificate.SharedKeys.v26203,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 96), mark69, mark96, template315, [
       (EN.Certificate.SharedKeys.v19129, maskMove224), (EN.Certificate.SharedKeys.v26196,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 97), mark69, mark97, template316, [
       (EN.Certificate.SharedKeys.v22888, maskMove233), (EN.Certificate.SharedKeys.v26990,
       maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 98), mark69, mark98, template316, [
       (EN.Certificate.SharedKeys.v22899, maskMove233), (EN.Certificate.SharedKeys.v26996,
       maskMove802)]⟩,
     ⟨(blockIndex 69), (blockIndex 99), mark69, mark99, template316, [
       (EN.Certificate.SharedKeys.v22907, maskMove233), (EN.Certificate.SharedKeys.v27011,
       maskMove802)]⟩,
     ⟨(blockIndex 69), (blockIndex 100), mark69, mark100, template316, [
       (EN.Certificate.SharedKeys.v22903, maskMove233), (EN.Certificate.SharedKeys.v27010,
       maskMove802)]⟩,
     ⟨(blockIndex 69), (blockIndex 101), mark69, mark101, template316, [
       (EN.Certificate.SharedKeys.v22906, maskMove233), (EN.Certificate.SharedKeys.v27002,
       maskMove802)]⟩] (by checked_rfl)

end Representatives7712

end EN.Certificate.ReplayFlagActions.Block325
end
end
end
end
