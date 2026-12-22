/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock325.B0018.FirstHalf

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
section
section
noncomputable section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7744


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
    [⟨(blockIndex 69), (blockIndex 102), mark69, mark102, template316, [
      (EN.Certificate.SharedKeys.v22908, maskMove233), (EN.Certificate.SharedKeys.v27007,
      maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 103), mark69, mark103, template316, [
       (EN.Certificate.SharedKeys.v22904, maskMove233), (EN.Certificate.SharedKeys.v27002,
       maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 104), mark69, mark104, template317, [
       (EN.Certificate.SharedKeys.v22969, maskMove237), (EN.Certificate.SharedKeys.v27028,
       maskMove806)]⟩,
     ⟨(blockIndex 69), (blockIndex 105), mark69, mark105, template317, [
       (EN.Certificate.SharedKeys.v22984, maskMove237), (EN.Certificate.SharedKeys.v27034,
       maskMove805)]⟩,
     ⟨(blockIndex 69), (blockIndex 106), mark69, mark106, template317, [
       (EN.Certificate.SharedKeys.v22960, maskMove237), (EN.Certificate.SharedKeys.v27019,
       maskMove805)]⟩,
     ⟨(blockIndex 69), (blockIndex 107), mark69, mark107, template317, [
       (EN.Certificate.SharedKeys.v22999, maskMove237), (EN.Certificate.SharedKeys.v27049,
       maskMove805)]⟩,
     ⟨(blockIndex 69), (blockIndex 108), mark69, mark108, template317, [
       (EN.Certificate.SharedKeys.v22995, maskMove237), (EN.Certificate.SharedKeys.v27048,
       maskMove805)]⟩,
     ⟨(blockIndex 69), (blockIndex 109), mark69, mark109, template317, [
       (EN.Certificate.SharedKeys.v22997, maskMove237), (EN.Certificate.SharedKeys.v27040,
       maskMove805)]⟩,
     ⟨(blockIndex 69), (blockIndex 110), mark69, mark110, template317, [
       (EN.Certificate.SharedKeys.v22998, maskMove237), (EN.Certificate.SharedKeys.v27045,
       maskMove806)]⟩,
     ⟨(blockIndex 69), (blockIndex 111), mark69, mark111, template317, [
       (EN.Certificate.SharedKeys.v22990, maskMove237), (EN.Certificate.SharedKeys.v27040,
       maskMove806)]⟩,
     ⟨(blockIndex 69), (blockIndex 121), mark69, mark121, template318, [
       (EN.Certificate.SharedKeys.v24551, maskMove333), (EN.Certificate.SharedKeys.v27535,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 122), mark69, mark122, template318, [
       (EN.Certificate.SharedKeys.v24546, maskMove331), (EN.Certificate.SharedKeys.v27529,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 123), mark69, mark123, template318, [
       (EN.Certificate.SharedKeys.v24546, maskMove332), (EN.Certificate.SharedKeys.v27514,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 124), mark69, mark124, template318, [
       (EN.Certificate.SharedKeys.v24556, maskMove331), (EN.Certificate.SharedKeys.v27541,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 125), mark69, mark125, template318, [
       (EN.Certificate.SharedKeys.v24555, maskMove331), (EN.Certificate.SharedKeys.v27540,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 126), mark69, mark126, template318, [
       (EN.Certificate.SharedKeys.v24557, maskMove331), (EN.Certificate.SharedKeys.v27543,
       maskMove917)]⟩,
     ⟨(blockIndex 69), (blockIndex 128), mark69, mark128, template319, [
       (EN.Certificate.SharedKeys.v24859, maskMove342), (EN.Certificate.SharedKeys.v27768,
       maskMove922)]⟩,
     ⟨(blockIndex 69), (blockIndex 132), mark69, mark132, template319, [
       (EN.Certificate.SharedKeys.v24862, maskMove344), (EN.Certificate.SharedKeys.v27772,
       maskMove923)]⟩,
     ⟨(blockIndex 69), (blockIndex 133), mark69, mark133, template320, [
       (EN.Certificate.SharedKeys.v24912, maskMove347), (EN.Certificate.SharedKeys.v27842,
       maskMove925)]⟩,
     ⟨(blockIndex 69), (blockIndex 134), mark69, mark134, template320, [
       (EN.Certificate.SharedKeys.v24906, maskMove347), (EN.Certificate.SharedKeys.v27835,
       maskMove925)]⟩,
     ⟨(blockIndex 69), (blockIndex 135), mark69, mark135, template320, [
       (EN.Certificate.SharedKeys.v24891, maskMove347), (EN.Certificate.SharedKeys.v27818,
       maskMove925)]⟩,
     ⟨(blockIndex 69), (blockIndex 136), mark69, mark136, template320, [
       (EN.Certificate.SharedKeys.v24922, maskMove347), (EN.Certificate.SharedKeys.v27854,
       maskMove925)]⟩,
     ⟨(blockIndex 69), (blockIndex 137), mark69, mark137, template320, [
       (EN.Certificate.SharedKeys.v24921, maskMove347), (EN.Certificate.SharedKeys.v27853,
       maskMove925)]⟩,
     ⟨(blockIndex 69), (blockIndex 138), mark69, mark138, template320, [
       (EN.Certificate.SharedKeys.v24917, maskMove347), (EN.Certificate.SharedKeys.v27848,
       maskMove925)]⟩,
     ⟨(blockIndex 69), (blockIndex 139), mark69, mark139, template320, [
       (EN.Certificate.SharedKeys.v24923, maskMove347), (EN.Certificate.SharedKeys.v27856,
       maskMove925)]⟩,
     ⟨(blockIndex 69), (blockIndex 140), mark69, mark140, template321, [
       (EN.Certificate.SharedKeys.v27447, maskMove354), (EN.Certificate.SharedKeys.v29666,
       maskMove932)]⟩,
     ⟨(blockIndex 69), (blockIndex 141), mark69, mark141, template321, [
       (EN.Certificate.SharedKeys.v27451, maskMove354), (EN.Certificate.SharedKeys.v29671,
       maskMove931)]⟩,
     ⟨(blockIndex 69), (blockIndex 142), mark69, mark142, template321, [
       (EN.Certificate.SharedKeys.v27458, maskMove355), (EN.Certificate.SharedKeys.v29674,
       maskMove931)]⟩,
     ⟨(blockIndex 69), (blockIndex 143), mark69, mark143, template321, [
       (EN.Certificate.SharedKeys.v27461, maskMove354), (EN.Certificate.SharedKeys.v29673,
       maskMove931)]⟩,
     ⟨(blockIndex 69), (blockIndex 144), mark69, mark144, template321, [
       (EN.Certificate.SharedKeys.v27452, maskMove355), (EN.Certificate.SharedKeys.v29666,
       maskMove934)]⟩,
     ⟨(blockIndex 69), (blockIndex 145), mark69, mark145, template321, [
       (EN.Certificate.SharedKeys.v27463, maskMove354), (EN.Certificate.SharedKeys.v29671,
       maskMove933)]⟩,
     ⟨(blockIndex 69), (blockIndex 146), mark69, mark146, template322, [
       (EN.Certificate.SharedKeys.v27522, maskMove358), (EN.Certificate.SharedKeys.v29688,
       maskMove937)]⟩] (by checked_rfl)

end Representatives7744

namespace Representatives7776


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
    [⟨(blockIndex 69), (blockIndex 147), mark69, mark147, template322, [
      (EN.Certificate.SharedKeys.v27529, maskMove358), (EN.Certificate.SharedKeys.v29693,
      maskMove936)]⟩,
     ⟨(blockIndex 69), (blockIndex 148), mark69, mark148, template322, [
       (EN.Certificate.SharedKeys.v27514, maskMove358), (EN.Certificate.SharedKeys.v29680,
       maskMove936)]⟩,
     ⟨(blockIndex 69), (blockIndex 149), mark69, mark149, template322, [
       (EN.Certificate.SharedKeys.v27544, maskMove358), (EN.Certificate.SharedKeys.v29696,
       maskMove936)]⟩,
     ⟨(blockIndex 69), (blockIndex 150), mark69, mark150, template322, [
       (EN.Certificate.SharedKeys.v27540, maskMove358), (EN.Certificate.SharedKeys.v29695,
       maskMove936)]⟩,
     ⟨(blockIndex 69), (blockIndex 151), mark69, mark151, template322, [
       (EN.Certificate.SharedKeys.v27542, maskMove358), (EN.Certificate.SharedKeys.v29688,
       maskMove939)]⟩,
     ⟨(blockIndex 69), (blockIndex 152), mark69, mark152, template322, [
       (EN.Certificate.SharedKeys.v27543, maskMove358), (EN.Certificate.SharedKeys.v29693,
       maskMove938)]⟩,
     ⟨(blockIndex 69), (blockIndex 153), mark69, mark153, template323, [
       (EN.Certificate.SharedKeys.v28439, maskMove372), (EN.Certificate.SharedKeys.v29741,
       maskMove949)]⟩,
     ⟨(blockIndex 69), (blockIndex 154), mark69, mark154, template323, [
       (EN.Certificate.SharedKeys.v28454, maskMove372), (EN.Certificate.SharedKeys.v29745,
       maskMove949)]⟩,
     ⟨(blockIndex 69), (blockIndex 155), mark69, mark155, template323, [
       (EN.Certificate.SharedKeys.v28474, maskMove372), (EN.Certificate.SharedKeys.v29749,
       maskMove949)]⟩,
     ⟨(blockIndex 69), (blockIndex 156), mark69, mark156, template323, [
       (EN.Certificate.SharedKeys.v28472, maskMove372), (EN.Certificate.SharedKeys.v29748,
       maskMove949)]⟩,
     ⟨(blockIndex 69), (blockIndex 157), mark69, mark157, template323, [
       (EN.Certificate.SharedKeys.v28460, maskMove372), (EN.Certificate.SharedKeys.v29706,
       maskMove949)]⟩,
     ⟨(blockIndex 69), (blockIndex 158), mark69, mark158, template323, [
       (EN.Certificate.SharedKeys.v28465, maskMove372), (EN.Certificate.SharedKeys.v29723,
       maskMove949)]⟩,
     ⟨(blockIndex 69), (blockIndex 159), mark69, mark159, template323, [
       (EN.Certificate.SharedKeys.v28469, maskMove372), (EN.Certificate.SharedKeys.v29730,
       maskMove949)]⟩,
     ⟨(blockIndex 69), (blockIndex 160), mark69, mark160, template324, [
       (EN.Certificate.SharedKeys.v28494, maskMove374), (EN.Certificate.SharedKeys.v29807,
       maskMove951)]⟩,
     ⟨(blockIndex 69), (blockIndex 161), mark69, mark161, template324, [
       (EN.Certificate.SharedKeys.v28509, maskMove374), (EN.Certificate.SharedKeys.v29811,
       maskMove951)]⟩,
     ⟨(blockIndex 69), (blockIndex 162), mark69, mark162, template324, [
       (EN.Certificate.SharedKeys.v28485, maskMove374), (EN.Certificate.SharedKeys.v29762,
       maskMove951)]⟩,
     ⟨(blockIndex 69), (blockIndex 163), mark69, mark163, template324, [
       (EN.Certificate.SharedKeys.v28529, maskMove374), (EN.Certificate.SharedKeys.v29815,
       maskMove951)]⟩,
     ⟨(blockIndex 69), (blockIndex 164), mark69, mark164, template324, [
       (EN.Certificate.SharedKeys.v28527, maskMove374), (EN.Certificate.SharedKeys.v29814,
       maskMove951)]⟩,
     ⟨(blockIndex 69), (blockIndex 165), mark69, mark165, template324, [
       (EN.Certificate.SharedKeys.v28515, maskMove374), (EN.Certificate.SharedKeys.v29772,
       maskMove951)]⟩,
     ⟨(blockIndex 69), (blockIndex 166), mark69, mark166, template324, [
       (EN.Certificate.SharedKeys.v28520, maskMove374), (EN.Certificate.SharedKeys.v29789,
       maskMove951)]⟩,
     ⟨(blockIndex 69), (blockIndex 167), mark69, mark167, template324, [
       (EN.Certificate.SharedKeys.v28524, maskMove374), (EN.Certificate.SharedKeys.v29796,
       maskMove951)]⟩,
     ⟨(blockIndex 69), (blockIndex 168), mark69, mark168, template325, [
       (EN.Certificate.SharedKeys.v24860, maskMove492), (EN.Certificate.SharedKeys.v28447,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 169), mark69, mark169, template325, [
       (EN.Certificate.SharedKeys.v24859, maskMove491), (EN.Certificate.SharedKeys.v28454,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 170), mark69, mark170, template325, [
       (EN.Certificate.SharedKeys.v24863, maskMove493), (EN.Certificate.SharedKeys.v28473,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 171), mark69, mark171, template325, [
       (EN.Certificate.SharedKeys.v24856, maskMove493), (EN.Certificate.SharedKeys.v28472,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 172), mark69, mark172, template325, [
       (EN.Certificate.SharedKeys.v24857, maskMove493), (EN.Certificate.SharedKeys.v28460,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 173), mark69, mark173, template325, [
       (EN.Certificate.SharedKeys.v24862, maskMove493), (EN.Certificate.SharedKeys.v28469,
       maskMove1064)]⟩,
     ⟨(blockIndex 69), (blockIndex 174), mark69, mark174, template326, [
       (EN.Certificate.SharedKeys.v24899, maskMove496), (EN.Certificate.SharedKeys.v28502,
       maskMove1067)]⟩,
     ⟨(blockIndex 69), (blockIndex 175), mark69, mark175, template326, [
       (EN.Certificate.SharedKeys.v24906, maskMove496), (EN.Certificate.SharedKeys.v28509,
       maskMove1067)]⟩,
     ⟨(blockIndex 69), (blockIndex 176), mark69, mark176, template326, [
       (EN.Certificate.SharedKeys.v24891, maskMove496), (EN.Certificate.SharedKeys.v28485,
       maskMove1067)]⟩,
     ⟨(blockIndex 69), (blockIndex 177), mark69, mark177, template326, [
       (EN.Certificate.SharedKeys.v24924, maskMove496), (EN.Certificate.SharedKeys.v28528,
       maskMove1067)]⟩,
     ⟨(blockIndex 69), (blockIndex 178), mark69, mark178, template326, [
       (EN.Certificate.SharedKeys.v24921, maskMove496), (EN.Certificate.SharedKeys.v28527,
       maskMove1067)]⟩] (by checked_rfl)

end Representatives7776

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7808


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
    [⟨(blockIndex 69), (blockIndex 179), mark69, mark179, template326, [
      (EN.Certificate.SharedKeys.v24917, maskMove496), (EN.Certificate.SharedKeys.v28515,
      maskMove1067)]⟩,
     ⟨(blockIndex 69), (blockIndex 180), mark69, mark180, template326, [
       (EN.Certificate.SharedKeys.v24923, maskMove496), (EN.Certificate.SharedKeys.v28524,
       maskMove1067)]⟩,
     ⟨(blockIndex 69), (blockIndex 181), mark69, mark181, template327, [
       (EN.Certificate.SharedKeys.v27293, maskMove509), (EN.Certificate.SharedKeys.v29098,
       maskMove1078)]⟩,
     ⟨(blockIndex 69), (blockIndex 182), mark69, mark182, template327, [
       (EN.Certificate.SharedKeys.v27292, maskMove505), (EN.Certificate.SharedKeys.v29106,
       maskMove1078)]⟩,
     ⟨(blockIndex 69), (blockIndex 183), mark69, mark183, template327, [
       (EN.Certificate.SharedKeys.v27298, maskMove505), (EN.Certificate.SharedKeys.v29132,
       maskMove1078)]⟩,
     ⟨(blockIndex 69), (blockIndex 184), mark69, mark184, template327, [
       (EN.Certificate.SharedKeys.v27296, maskMove505), (EN.Certificate.SharedKeys.v29131,
       maskMove1078)]⟩,
     ⟨(blockIndex 69), (blockIndex 185), mark69, mark185, template327, [
       (EN.Certificate.SharedKeys.v27297, maskMove505), (EN.Certificate.SharedKeys.v29113,
       maskMove1078)]⟩,
     ⟨(blockIndex 69), (blockIndex 186), mark69, mark186, template327, [
       (EN.Certificate.SharedKeys.v27297, maskMove507), (EN.Certificate.SharedKeys.v29119,
       maskMove1078)]⟩,
     ⟨(blockIndex 69), (blockIndex 187), mark69, mark187, template327, [
       (EN.Certificate.SharedKeys.v27299, maskMove505), (EN.Certificate.SharedKeys.v29128,
       maskMove1078)]⟩,
     ⟨(blockIndex 69), (blockIndex 188), mark69, mark188, template328, [
       (EN.Certificate.SharedKeys.v27315, maskMove513), (EN.Certificate.SharedKeys.v29164,
       maskMove1080)]⟩,
     ⟨(blockIndex 69), (blockIndex 189), mark69, mark189, template328, [
       (EN.Certificate.SharedKeys.v27321, maskMove512), (EN.Certificate.SharedKeys.v29172,
       maskMove1080)]⟩,
     ⟨(blockIndex 69), (blockIndex 190), mark69, mark190, template328, [
       (EN.Certificate.SharedKeys.v27307, maskMove512), (EN.Certificate.SharedKeys.v29145,
       maskMove1080)]⟩,
     ⟨(blockIndex 69), (blockIndex 191), mark69, mark191, template328, [
       (EN.Certificate.SharedKeys.v27333, maskMove512), (EN.Certificate.SharedKeys.v29198,
       maskMove1080)]⟩,
     ⟨(blockIndex 69), (blockIndex 192), mark69, mark192, template328, [
       (EN.Certificate.SharedKeys.v27332, maskMove512), (EN.Certificate.SharedKeys.v29197,
       maskMove1080)]⟩,
     ⟨(blockIndex 69), (blockIndex 193), mark69, mark193, template328, [
       (EN.Certificate.SharedKeys.v27326, maskMove512), (EN.Certificate.SharedKeys.v29179,
       maskMove1080)]⟩,
     ⟨(blockIndex 69), (blockIndex 194), mark69, mark194, template328, [
       (EN.Certificate.SharedKeys.v27326, maskMove513), (EN.Certificate.SharedKeys.v29185,
       maskMove1080)]⟩,
     ⟨(blockIndex 69), (blockIndex 195), mark69, mark195, template328, [
       (EN.Certificate.SharedKeys.v27330, maskMove512), (EN.Certificate.SharedKeys.v29194,
       maskMove1080)]⟩,
     ⟨(blockIndex 69), (blockIndex 196), mark69, mark196, template329, [
       (EN.Certificate.SharedKeys.v27761, maskMove557), (EN.Certificate.SharedKeys.v29736,
       maskMove1118)]⟩,
     ⟨(blockIndex 69), (blockIndex 197), mark69, mark197, template329, [
       (EN.Certificate.SharedKeys.v27768, maskMove557), (EN.Certificate.SharedKeys.v29745,
       maskMove1118)]⟩,
     ⟨(blockIndex 69), (blockIndex 198), mark69, mark198, template329, [
       (EN.Certificate.SharedKeys.v27771, maskMove558), (EN.Certificate.SharedKeys.v29750,
       maskMove1118)]⟩,
     ⟨(blockIndex 69), (blockIndex 199), mark69, mark199, template329, [
       (EN.Certificate.SharedKeys.v27766, maskMove558), (EN.Certificate.SharedKeys.v29748,
       maskMove1118)]⟩,
     ⟨(blockIndex 69), (blockIndex 200), mark69, mark200, template329, [
       (EN.Certificate.SharedKeys.v27770, maskMove558), (EN.Certificate.SharedKeys.v29715,
       maskMove1118)]⟩,
     ⟨(blockIndex 69), (blockIndex 201), mark69, mark201, template329, [
       (EN.Certificate.SharedKeys.v27758, maskMove558), (EN.Certificate.SharedKeys.v29706,
       maskMove1118)]⟩,
     ⟨(blockIndex 69), (blockIndex 202), mark69, mark202, template329, [
       (EN.Certificate.SharedKeys.v27772, maskMove558), (EN.Certificate.SharedKeys.v29730,
       maskMove1118)]⟩,
     ⟨(blockIndex 69), (blockIndex 203), mark69, mark203, template330, [
       (EN.Certificate.SharedKeys.v27827, maskMove560), (EN.Certificate.SharedKeys.v29802,
       maskMove1120)]⟩,
     ⟨(blockIndex 69), (blockIndex 204), mark69, mark204, template330, [
       (EN.Certificate.SharedKeys.v27835, maskMove560), (EN.Certificate.SharedKeys.v29811,
       maskMove1120)]⟩,
     ⟨(blockIndex 69), (blockIndex 205), mark69, mark205, template330, [
       (EN.Certificate.SharedKeys.v27818, maskMove560), (EN.Certificate.SharedKeys.v29762,
       maskMove1120)]⟩,
     ⟨(blockIndex 69), (blockIndex 206), mark69, mark206, template330, [
       (EN.Certificate.SharedKeys.v27857, maskMove560), (EN.Certificate.SharedKeys.v29816,
       maskMove1120)]⟩,
     ⟨(blockIndex 69), (blockIndex 207), mark69, mark207, template330, [
       (EN.Certificate.SharedKeys.v27853, maskMove560), (EN.Certificate.SharedKeys.v29814,
       maskMove1120)]⟩,
     ⟨(blockIndex 69), (blockIndex 208), mark69, mark208, template330, [
       (EN.Certificate.SharedKeys.v27855, maskMove560), (EN.Certificate.SharedKeys.v29781,
       maskMove1120)]⟩,
     ⟨(blockIndex 69), (blockIndex 209), mark69, mark209, template330, [
       (EN.Certificate.SharedKeys.v27848, maskMove560), (EN.Certificate.SharedKeys.v29772,
       maskMove1120)]⟩,
     ⟨(blockIndex 69), (blockIndex 210), mark69, mark210, template330, [
       (EN.Certificate.SharedKeys.v27856, maskMove560), (EN.Certificate.SharedKeys.v29796,
       maskMove1120)]⟩] (by checked_rfl)

end Representatives7808

namespace Representatives7840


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
    [⟨(blockIndex 69), (blockIndex 211), mark69, mark211, template331, [
      (EN.Certificate.SharedKeys.v29089, maskMove569), (EN.Certificate.SharedKeys.v29848,
      maskMove1129)]⟩,
     ⟨(blockIndex 69), (blockIndex 212), mark69, mark212, template331, [
       (EN.Certificate.SharedKeys.v29106, maskMove569), (EN.Certificate.SharedKeys.v29852,
       maskMove1128)]⟩,
     ⟨(blockIndex 69), (blockIndex 213), mark69, mark213, template331, [
       (EN.Certificate.SharedKeys.v29133, maskMove569), (EN.Certificate.SharedKeys.v29855,
       maskMove1128)]⟩,
     ⟨(blockIndex 69), (blockIndex 214), mark69, mark214, template331, [
       (EN.Certificate.SharedKeys.v29131, maskMove569), (EN.Certificate.SharedKeys.v29854,
       maskMove1128)]⟩,
     ⟨(blockIndex 69), (blockIndex 215), mark69, mark215, template331, [
       (EN.Certificate.SharedKeys.v29119, maskMove569), (EN.Certificate.SharedKeys.v29828,
       maskMove1128)]⟩,
     ⟨(blockIndex 69), (blockIndex 216), mark69, mark216, template331, [
       (EN.Certificate.SharedKeys.v29124, maskMove569), (EN.Certificate.SharedKeys.v29837,
       maskMove1129)]⟩,
     ⟨(blockIndex 69), (blockIndex 217), mark69, mark217, template331, [
       (EN.Certificate.SharedKeys.v29113, maskMove569), (EN.Certificate.SharedKeys.v29828,
       maskMove1129)]⟩,
     ⟨(blockIndex 69), (blockIndex 218), mark69, mark218, template331, [
       (EN.Certificate.SharedKeys.v29128, maskMove569), (EN.Certificate.SharedKeys.v29843,
       maskMove1128)]⟩,
     ⟨(blockIndex 69), (blockIndex 219), mark69, mark219, template332, [
       (EN.Certificate.SharedKeys.v29155, maskMove571), (EN.Certificate.SharedKeys.v29894,
       maskMove1133)]⟩,
     ⟨(blockIndex 69), (blockIndex 220), mark69, mark220, template332, [
       (EN.Certificate.SharedKeys.v29172, maskMove571), (EN.Certificate.SharedKeys.v29898,
       maskMove1132)]⟩,
     ⟨(blockIndex 69), (blockIndex 221), mark69, mark221, template332, [
       (EN.Certificate.SharedKeys.v29145, maskMove571), (EN.Certificate.SharedKeys.v29864,
       maskMove1132)]⟩,
     ⟨(blockIndex 69), (blockIndex 222), mark69, mark222, template332, [
       (EN.Certificate.SharedKeys.v29199, maskMove571), (EN.Certificate.SharedKeys.v29901,
       maskMove1132)]⟩,
     ⟨(blockIndex 69), (blockIndex 223), mark69, mark223, template332, [
       (EN.Certificate.SharedKeys.v29197, maskMove571), (EN.Certificate.SharedKeys.v29900,
       maskMove1132)]⟩,
     ⟨(blockIndex 69), (blockIndex 224), mark69, mark224, template332, [
       (EN.Certificate.SharedKeys.v29185, maskMove571), (EN.Certificate.SharedKeys.v29874,
       maskMove1132)]⟩,
     ⟨(blockIndex 69), (blockIndex 225), mark69, mark225, template332, [
       (EN.Certificate.SharedKeys.v29190, maskMove571), (EN.Certificate.SharedKeys.v29883,
       maskMove1133)]⟩,
     ⟨(blockIndex 69), (blockIndex 226), mark69, mark226, template332, [
       (EN.Certificate.SharedKeys.v29179, maskMove571), (EN.Certificate.SharedKeys.v29874,
       maskMove1133)]⟩,
     ⟨(blockIndex 69), (blockIndex 227), mark69, mark227, template332, [
       (EN.Certificate.SharedKeys.v29194, maskMove571), (EN.Certificate.SharedKeys.v29889,
       maskMove1132)]⟩,
     ⟨(blockIndex 70), (blockIndex 70), mark70, mark70, template311, [
       (EN.Certificate.SharedKeys.v17132, maskMove206), (EN.Certificate.SharedKeys.v22354,
       maskMove772)]⟩,
     ⟨(blockIndex 70), (blockIndex 71), mark70, mark71, template312, [
       (EN.Certificate.SharedKeys.v18617, maskMove210), (EN.Certificate.SharedKeys.v22897,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 72), mark70, mark72, template312, [
       (EN.Certificate.SharedKeys.v18623, maskMove210), (EN.Certificate.SharedKeys.v22902,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 73), mark70, mark73, template312, [
       (EN.Certificate.SharedKeys.v18632, maskMove209), (EN.Certificate.SharedKeys.v22911,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 74), mark70, mark74, template312, [
       (EN.Certificate.SharedKeys.v18626, maskMove210), (EN.Certificate.SharedKeys.v22907,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 75), mark70, mark75, template312, [
       (EN.Certificate.SharedKeys.v18630, maskMove209), (EN.Certificate.SharedKeys.v22908,
       maskMove777)]⟩,
     ⟨(blockIndex 70), (blockIndex 76), mark70, mark76, template312, [
       (EN.Certificate.SharedKeys.v18628, maskMove210), (EN.Certificate.SharedKeys.v22913,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 77), mark70, mark77, template313, [
       (EN.Certificate.SharedKeys.v18720, maskMove213), (EN.Certificate.SharedKeys.v22981,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 78), mark70, mark78, template313, [
       (EN.Certificate.SharedKeys.v18726, maskMove213), (EN.Certificate.SharedKeys.v22988,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 79), mark70, mark79, template313, [
       (EN.Certificate.SharedKeys.v18714, maskMove213), (EN.Certificate.SharedKeys.v22964,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 80), mark70, mark80, template313, [
       (EN.Certificate.SharedKeys.v18735, maskMove212), (EN.Certificate.SharedKeys.v23003,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 81), mark70, mark81, template313, [
       (EN.Certificate.SharedKeys.v18729, maskMove213), (EN.Certificate.SharedKeys.v22999,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 82), mark70, mark82, template313, [
       (EN.Certificate.SharedKeys.v18733, maskMove212), (EN.Certificate.SharedKeys.v22994,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 83), mark70, mark83, template313, [
       (EN.Certificate.SharedKeys.v18731, maskMove213), (EN.Certificate.SharedKeys.v23006,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 84), mark70, mark84, template314, [
       (EN.Certificate.SharedKeys.v18966, maskMove221), (EN.Certificate.SharedKeys.v26066,
       maskMove790)]⟩] (by checked_rfl)

end Representatives7840

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7872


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
    [⟨(blockIndex 70), (blockIndex 85), mark70, mark85, template314, [
      (EN.Certificate.SharedKeys.v18975, maskMove221), (EN.Certificate.SharedKeys.v26081,
      maskMove790)]⟩,
     ⟨(blockIndex 70), (blockIndex 86), mark70, mark86, template314, [
       (EN.Certificate.SharedKeys.v18983, maskMove221), (EN.Certificate.SharedKeys.v26099,
       maskMove790)]⟩,
     ⟨(blockIndex 70), (blockIndex 87), mark70, mark87, template314, [
       (EN.Certificate.SharedKeys.v18979, maskMove221), (EN.Certificate.SharedKeys.v26092,
       maskMove790)]⟩,
     ⟨(blockIndex 70), (blockIndex 88), mark70, mark88, template314, [
       (EN.Certificate.SharedKeys.v18983, maskMove222), (EN.Certificate.SharedKeys.v26097,
       maskMove790)]⟩,
     ⟨(blockIndex 70), (blockIndex 89), mark70, mark89, template314, [
       (EN.Certificate.SharedKeys.v18979, maskMove222), (EN.Certificate.SharedKeys.v26087,
       maskMove790)]⟩,
     ⟨(blockIndex 70), (blockIndex 90), mark70, mark90, template315, [
       (EN.Certificate.SharedKeys.v19104, maskMove224), (EN.Certificate.SharedKeys.v26176,
       maskMove792)]⟩,
     ⟨(blockIndex 70), (blockIndex 91), mark70, mark91, template315, [
       (EN.Certificate.SharedKeys.v19125, maskMove224), (EN.Certificate.SharedKeys.v26191,
       maskMove792)]⟩,
     ⟨(blockIndex 70), (blockIndex 92), mark70, mark92, template315, [
       (EN.Certificate.SharedKeys.v19112, maskMove224), (EN.Certificate.SharedKeys.v26167,
       maskMove792)]⟩,
     ⟨(blockIndex 70), (blockIndex 93), mark70, mark93, template315, [
       (EN.Certificate.SharedKeys.v19139, maskMove224), (EN.Certificate.SharedKeys.v26209,
       maskMove792)]⟩,
     ⟨(blockIndex 70), (blockIndex 94), mark70, mark94, template315, [
       (EN.Certificate.SharedKeys.v19134, maskMove224), (EN.Certificate.SharedKeys.v26202,
       maskMove792)]⟩,
     ⟨(blockIndex 70), (blockIndex 95), mark70, mark95, template315, [
       (EN.Certificate.SharedKeys.v19138, maskMove224), (EN.Certificate.SharedKeys.v26207,
       maskMove792)]⟩,
     ⟨(blockIndex 70), (blockIndex 96), mark70, mark96, template315, [
       (EN.Certificate.SharedKeys.v19130, maskMove224), (EN.Certificate.SharedKeys.v26197,
       maskMove792)]⟩,
     ⟨(blockIndex 70), (blockIndex 97), mark70, mark97, template316, [
       (EN.Certificate.SharedKeys.v22889, maskMove233), (EN.Certificate.SharedKeys.v26991,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 98), mark70, mark98, template316, [
       (EN.Certificate.SharedKeys.v22900, maskMove233), (EN.Certificate.SharedKeys.v26997,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 99), mark70, mark99, template316, [
       (EN.Certificate.SharedKeys.v22911, maskMove233), (EN.Certificate.SharedKeys.v27013,
       maskMove802)]⟩,
     ⟨(blockIndex 70), (blockIndex 100), mark70, mark100, template316, [
       (EN.Certificate.SharedKeys.v22905, maskMove233), (EN.Certificate.SharedKeys.v27011,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 101), mark70, mark101, template316, [
       (EN.Certificate.SharedKeys.v22910, maskMove233), (EN.Certificate.SharedKeys.v27004,
       maskMove802)]⟩,
     ⟨(blockIndex 70), (blockIndex 102), mark70, mark102, template316, [
       (EN.Certificate.SharedKeys.v22911, maskMove234), (EN.Certificate.SharedKeys.v27008,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 103), mark70, mark103, template316, [
       (EN.Certificate.SharedKeys.v22905, maskMove234), (EN.Certificate.SharedKeys.v27003,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 104), mark70, mark104, template317, [
       (EN.Certificate.SharedKeys.v22970, maskMove237), (EN.Certificate.SharedKeys.v27029,
       maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 105), mark70, mark105, template317, [
       (EN.Certificate.SharedKeys.v22985, maskMove237), (EN.Certificate.SharedKeys.v27035,
       maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 106), mark70, mark106, template317, [
       (EN.Certificate.SharedKeys.v22961, maskMove237), (EN.Certificate.SharedKeys.v27020,
       maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 107), mark70, mark107, template317, [
       (EN.Certificate.SharedKeys.v23003, maskMove237), (EN.Certificate.SharedKeys.v27051,
       maskMove805)]⟩,
     ⟨(blockIndex 70), (blockIndex 108), mark70, mark108, template317, [
       (EN.Certificate.SharedKeys.v22996, maskMove237), (EN.Certificate.SharedKeys.v27049,
       maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 109), mark70, mark109, template317, [
       (EN.Certificate.SharedKeys.v23001, maskMove237), (EN.Certificate.SharedKeys.v27042,
       maskMove805)]⟩,
     ⟨(blockIndex 70), (blockIndex 110), mark70, mark110, template317, [
       (EN.Certificate.SharedKeys.v23002, maskMove237), (EN.Certificate.SharedKeys.v27046,
       maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 111), mark70, mark111, template317, [
       (EN.Certificate.SharedKeys.v22991, maskMove237), (EN.Certificate.SharedKeys.v27041,
       maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 121), mark70, mark121, template318, [
       (EN.Certificate.SharedKeys.v24552, maskMove333), (EN.Certificate.SharedKeys.v27539,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 122), mark70, mark122, template318, [
       (EN.Certificate.SharedKeys.v24547, maskMove333), (EN.Certificate.SharedKeys.v27533,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 123), mark70, mark123, template318, [
       (EN.Certificate.SharedKeys.v24547, maskMove334), (EN.Certificate.SharedKeys.v27518,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 124), mark70, mark124, template318, [
       (EN.Certificate.SharedKeys.v24559, maskMove331), (EN.Certificate.SharedKeys.v27548,
       maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 125), mark70, mark125, template318, [
       (EN.Certificate.SharedKeys.v24556, maskMove333), (EN.Certificate.SharedKeys.v27544,
       maskMove917)]⟩] (by checked_rfl)

end Representatives7872

namespace Representatives7904


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 126), mark70, mark126, template318, [
      (EN.Certificate.SharedKeys.v24560, maskMove333), (EN.Certificate.SharedKeys.v27553,
      maskMove917)]⟩,
     ⟨(blockIndex 70), (blockIndex 132), mark70, mark132, template319, [
       (EN.Certificate.SharedKeys.v24868, maskMove342), (EN.Certificate.SharedKeys.v27781,
       maskMove922)]⟩,
     ⟨(blockIndex 70), (blockIndex 133), mark70, mark133, template320, [
       (EN.Certificate.SharedKeys.v24915, maskMove347), (EN.Certificate.SharedKeys.v27846,
       maskMove925)]⟩,
     ⟨(blockIndex 70), (blockIndex 134), mark70, mark134, template320, [
       (EN.Certificate.SharedKeys.v24909, maskMove347), (EN.Certificate.SharedKeys.v27839,
       maskMove925)]⟩,
     ⟨(blockIndex 70), (blockIndex 135), mark70, mark135, template320, [
       (EN.Certificate.SharedKeys.v24894, maskMove347), (EN.Certificate.SharedKeys.v27822,
       maskMove925)]⟩,
     ⟨(blockIndex 70), (blockIndex 136), mark70, mark136, template320, [
       (EN.Certificate.SharedKeys.v24927, maskMove347), (EN.Certificate.SharedKeys.v27861,
       maskMove925)]⟩,
     ⟨(blockIndex 70), (blockIndex 137), mark70, mark137, template320, [
       (EN.Certificate.SharedKeys.v24924, maskMove347), (EN.Certificate.SharedKeys.v27857,
       maskMove925)]⟩,
     ⟨(blockIndex 70), (blockIndex 138), mark70, mark138, template320, [
       (EN.Certificate.SharedKeys.v24920, maskMove347), (EN.Certificate.SharedKeys.v27852,
       maskMove925)]⟩,
     ⟨(blockIndex 70), (blockIndex 139), mark70, mark139, template320, [
       (EN.Certificate.SharedKeys.v24929, maskMove347), (EN.Certificate.SharedKeys.v27866,
       maskMove925)]⟩,
     ⟨(blockIndex 70), (blockIndex 140), mark70, mark140, template321, [
       (EN.Certificate.SharedKeys.v27447, maskMove355), (EN.Certificate.SharedKeys.v29667,
       maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 141), mark70, mark141, template321, [
       (EN.Certificate.SharedKeys.v27452, maskMove354), (EN.Certificate.SharedKeys.v29672,
       maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 142), mark70, mark142, template321, [
       (EN.Certificate.SharedKeys.v27457, maskMove355), (EN.Certificate.SharedKeys.v29676,
       maskMove931)]⟩,
     ⟨(blockIndex 70), (blockIndex 143), mark70, mark143, template321, [
       (EN.Certificate.SharedKeys.v27462, maskMove355), (EN.Certificate.SharedKeys.v29674,
       maskMove932)]⟩,
     ⟨(blockIndex 70), (blockIndex 144), mark70, mark144, template321, [
       (EN.Certificate.SharedKeys.v27451, maskMove355), (EN.Certificate.SharedKeys.v29667,
       maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 145), mark70, mark145, template321, [
       (EN.Certificate.SharedKeys.v27463, maskMove355), (EN.Certificate.SharedKeys.v29672,
       maskMove934)]⟩,
     ⟨(blockIndex 70), (blockIndex 146), mark70, mark146, template322, [
       (EN.Certificate.SharedKeys.v27523, maskMove358), (EN.Certificate.SharedKeys.v29689,
       maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 147), mark70, mark147, template322, [
       (EN.Certificate.SharedKeys.v27530, maskMove358), (EN.Certificate.SharedKeys.v29694,
       maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 148), mark70, mark148, template322, [
       (EN.Certificate.SharedKeys.v27515, maskMove358), (EN.Certificate.SharedKeys.v29681,
       maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 149), mark70, mark149, template322, [
       (EN.Certificate.SharedKeys.v27548, maskMove358), (EN.Certificate.SharedKeys.v29698,
       maskMove936)]⟩,
     ⟨(blockIndex 70), (blockIndex 150), mark70, mark150, template322, [
       (EN.Certificate.SharedKeys.v27541, maskMove358), (EN.Certificate.SharedKeys.v29696,
       maskMove937)]⟩,
     ⟨(blockIndex 70), (blockIndex 151), mark70, mark151, template322, [
       (EN.Certificate.SharedKeys.v27546, maskMove358), (EN.Certificate.SharedKeys.v29689,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 152), mark70, mark152, template322, [
       (EN.Certificate.SharedKeys.v27547, maskMove358), (EN.Certificate.SharedKeys.v29694,
       maskMove939)]⟩,
     ⟨(blockIndex 70), (blockIndex 153), mark70, mark153, template323, [
       (EN.Certificate.SharedKeys.v28440, maskMove372), (EN.Certificate.SharedKeys.v29743,
       maskMove949)]⟩,
     ⟨(blockIndex 70), (blockIndex 154), mark70, mark154, template323, [
       (EN.Certificate.SharedKeys.v28455, maskMove372), (EN.Certificate.SharedKeys.v29747,
       maskMove949)]⟩,
     ⟨(blockIndex 70), (blockIndex 155), mark70, mark155, template323, [
       (EN.Certificate.SharedKeys.v28476, maskMove372), (EN.Certificate.SharedKeys.v29752,
       maskMove949)]⟩,
     ⟨(blockIndex 70), (blockIndex 156), mark70, mark156, template323, [
       (EN.Certificate.SharedKeys.v28473, maskMove372), (EN.Certificate.SharedKeys.v29750,
       maskMove949)]⟩,
     ⟨(blockIndex 70), (blockIndex 157), mark70, mark157, template323, [
       (EN.Certificate.SharedKeys.v28461, maskMove372), (EN.Certificate.SharedKeys.v29708,
       maskMove949)]⟩,
     ⟨(blockIndex 70), (blockIndex 158), mark70, mark158, template323, [
       (EN.Certificate.SharedKeys.v28466, maskMove372), (EN.Certificate.SharedKeys.v29725,
       maskMove949)]⟩,
     ⟨(blockIndex 70), (blockIndex 159), mark70, mark159, template323, [
       (EN.Certificate.SharedKeys.v28470, maskMove372), (EN.Certificate.SharedKeys.v29732,
       maskMove949)]⟩,
     ⟨(blockIndex 70), (blockIndex 160), mark70, mark160, template324, [
       (EN.Certificate.SharedKeys.v28495, maskMove374), (EN.Certificate.SharedKeys.v29809,
       maskMove951)]⟩,
     ⟨(blockIndex 70), (blockIndex 161), mark70, mark161, template324, [
       (EN.Certificate.SharedKeys.v28510, maskMove374), (EN.Certificate.SharedKeys.v29813,
       maskMove951)]⟩,
     ⟨(blockIndex 70), (blockIndex 162), mark70, mark162, template324, [
       (EN.Certificate.SharedKeys.v28486, maskMove374), (EN.Certificate.SharedKeys.v29764,
       maskMove951)]⟩] (by checked_rfl)

end Representatives7904

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives7936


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
    [⟨(blockIndex 70), (blockIndex 163), mark70, mark163, template324, [
      (EN.Certificate.SharedKeys.v28531, maskMove374), (EN.Certificate.SharedKeys.v29818,
      maskMove951)]⟩,
     ⟨(blockIndex 70), (blockIndex 164), mark70, mark164, template324, [
       (EN.Certificate.SharedKeys.v28528, maskMove374), (EN.Certificate.SharedKeys.v29816,
       maskMove951)]⟩,
     ⟨(blockIndex 70), (blockIndex 165), mark70, mark165, template324, [
       (EN.Certificate.SharedKeys.v28516, maskMove374), (EN.Certificate.SharedKeys.v29774,
       maskMove951)]⟩,
     ⟨(blockIndex 70), (blockIndex 166), mark70, mark166, template324, [
       (EN.Certificate.SharedKeys.v28521, maskMove374), (EN.Certificate.SharedKeys.v29791,
       maskMove951)]⟩,
     ⟨(blockIndex 70), (blockIndex 167), mark70, mark167, template324, [
       (EN.Certificate.SharedKeys.v28525, maskMove374), (EN.Certificate.SharedKeys.v29798,
       maskMove951)]⟩,
     ⟨(blockIndex 70), (blockIndex 168), mark70, mark168, template325, [
       (EN.Certificate.SharedKeys.v24861, maskMove492), (EN.Certificate.SharedKeys.v28449,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 169), mark70, mark169, template325, [
       (EN.Certificate.SharedKeys.v24861, maskMove491), (EN.Certificate.SharedKeys.v28456,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 170), mark70, mark170, template325, [
       (EN.Certificate.SharedKeys.v24866, maskMove494), (EN.Certificate.SharedKeys.v28476,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 171), mark70, mark171, template325, [
       (EN.Certificate.SharedKeys.v24858, maskMove493), (EN.Certificate.SharedKeys.v28474,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 172), mark70, mark172, template325, [
       (EN.Certificate.SharedKeys.v24858, maskMove494), (EN.Certificate.SharedKeys.v28462,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 173), mark70, mark173, template325, [
       (EN.Certificate.SharedKeys.v24866, maskMove493), (EN.Certificate.SharedKeys.v28471,
       maskMove1064)]⟩,
     ⟨(blockIndex 70), (blockIndex 174), mark70, mark174, template326, [
       (EN.Certificate.SharedKeys.v24900, maskMove496), (EN.Certificate.SharedKeys.v28504,
       maskMove1067)]⟩,
     ⟨(blockIndex 70), (blockIndex 175), mark70, mark175, template326, [
       (EN.Certificate.SharedKeys.v24907, maskMove496), (EN.Certificate.SharedKeys.v28511,
       maskMove1067)]⟩,
     ⟨(blockIndex 70), (blockIndex 176), mark70, mark176, template326, [
       (EN.Certificate.SharedKeys.v24892, maskMove496), (EN.Certificate.SharedKeys.v28487,
       maskMove1067)]⟩,
     ⟨(blockIndex 70), (blockIndex 177), mark70, mark177, template326, [
       (EN.Certificate.SharedKeys.v24927, maskMove496), (EN.Certificate.SharedKeys.v28531,
       maskMove1067)]⟩,
     ⟨(blockIndex 70), (blockIndex 178), mark70, mark178, template326, [
       (EN.Certificate.SharedKeys.v24922, maskMove496), (EN.Certificate.SharedKeys.v28529,
       maskMove1067)]⟩,
     ⟨(blockIndex 70), (blockIndex 179), mark70, mark179, template326, [
       (EN.Certificate.SharedKeys.v24918, maskMove496), (EN.Certificate.SharedKeys.v28517,
       maskMove1067)]⟩,
     ⟨(blockIndex 70), (blockIndex 180), mark70, mark180, template326, [
       (EN.Certificate.SharedKeys.v24926, maskMove496), (EN.Certificate.SharedKeys.v28526,
       maskMove1067)]⟩,
     ⟨(blockIndex 70), (blockIndex 181), mark70, mark181, template327, [
       (EN.Certificate.SharedKeys.v27294, maskMove509), (EN.Certificate.SharedKeys.v29100,
       maskMove1078)]⟩,
     ⟨(blockIndex 70), (blockIndex 182), mark70, mark182, template327, [
       (EN.Certificate.SharedKeys.v27294, maskMove507), (EN.Certificate.SharedKeys.v29108,
       maskMove1078)]⟩,
     ⟨(blockIndex 70), (blockIndex 183), mark70, mark183, template327, [
       (EN.Certificate.SharedKeys.v27301, maskMove505), (EN.Certificate.SharedKeys.v29135,
       maskMove1078)]⟩,
     ⟨(blockIndex 70), (blockIndex 184), mark70, mark184, template327, [
       (EN.Certificate.SharedKeys.v27298, maskMove507), (EN.Certificate.SharedKeys.v29133,
       maskMove1078)]⟩,
     ⟨(blockIndex 70), (blockIndex 185), mark70, mark185, template327, [
       (EN.Certificate.SharedKeys.v27299, maskMove506), (EN.Certificate.SharedKeys.v29115,
       maskMove1078)]⟩,
     ⟨(blockIndex 70), (blockIndex 186), mark70, mark186, template327, [
       (EN.Certificate.SharedKeys.v27298, maskMove509), (EN.Certificate.SharedKeys.v29121,
       maskMove1078)]⟩,
     ⟨(blockIndex 70), (blockIndex 187), mark70, mark187, template327, [
       (EN.Certificate.SharedKeys.v27301, maskMove510), (EN.Certificate.SharedKeys.v29130,
       maskMove1078)]⟩,
     ⟨(blockIndex 70), (blockIndex 188), mark70, mark188, template328, [
       (EN.Certificate.SharedKeys.v27316, maskMove513), (EN.Certificate.SharedKeys.v29166,
       maskMove1080)]⟩,
     ⟨(blockIndex 70), (blockIndex 189), mark70, mark189, template328, [
       (EN.Certificate.SharedKeys.v27322, maskMove513), (EN.Certificate.SharedKeys.v29174,
       maskMove1080)]⟩,
     ⟨(blockIndex 70), (blockIndex 190), mark70, mark190, template328, [
       (EN.Certificate.SharedKeys.v27308, maskMove513), (EN.Certificate.SharedKeys.v29147,
       maskMove1080)]⟩,
     ⟨(blockIndex 70), (blockIndex 191), mark70, mark191, template328, [
       (EN.Certificate.SharedKeys.v27335, maskMove512), (EN.Certificate.SharedKeys.v29201,
       maskMove1080)]⟩,
     ⟨(blockIndex 70), (blockIndex 192), mark70, mark192, template328, [
       (EN.Certificate.SharedKeys.v27333, maskMove513), (EN.Certificate.SharedKeys.v29199,
       maskMove1080)]⟩,
     ⟨(blockIndex 70), (blockIndex 193), mark70, mark193, template328, [
       (EN.Certificate.SharedKeys.v27328, maskMove512), (EN.Certificate.SharedKeys.v29181,
       maskMove1080)]⟩,
     ⟨(blockIndex 70), (blockIndex 194), mark70, mark194, template328, [
       (EN.Certificate.SharedKeys.v27327, maskMove513), (EN.Certificate.SharedKeys.v29187,
       maskMove1080)]⟩] (by checked_rfl)

end Representatives7936

namespace Representatives7968


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 195), mark70, mark195, template328, [
      (EN.Certificate.SharedKeys.v27331, maskMove513), (EN.Certificate.SharedKeys.v29196,
      maskMove1080)]⟩,
     ⟨(blockIndex 70), (blockIndex 196), mark70, mark196, template329, [
       (EN.Certificate.SharedKeys.v27762, maskMove557), (EN.Certificate.SharedKeys.v29737,
       maskMove1118)]⟩,
     ⟨(blockIndex 70), (blockIndex 197), mark70, mark197, template329, [
       (EN.Certificate.SharedKeys.v27769, maskMove557), (EN.Certificate.SharedKeys.v29746,
       maskMove1118)]⟩,
     ⟨(blockIndex 70), (blockIndex 198), mark70, mark198, template329, [
       (EN.Certificate.SharedKeys.v27776, maskMove558), (EN.Certificate.SharedKeys.v29752,
       maskMove1118)]⟩,
     ⟨(blockIndex 70), (blockIndex 199), mark70, mark199, template329, [
       (EN.Certificate.SharedKeys.v27767, maskMove558), (EN.Certificate.SharedKeys.v29749,
       maskMove1118)]⟩,
     ⟨(blockIndex 70), (blockIndex 200), mark70, mark200, template329, [
       (EN.Certificate.SharedKeys.v27775, maskMove558), (EN.Certificate.SharedKeys.v29716,
       maskMove1118)]⟩,
     ⟨(blockIndex 70), (blockIndex 201), mark70, mark201, template329, [
       (EN.Certificate.SharedKeys.v27759, maskMove558), (EN.Certificate.SharedKeys.v29707,
       maskMove1118)]⟩,
     ⟨(blockIndex 70), (blockIndex 202), mark70, mark202, template329, [
       (EN.Certificate.SharedKeys.v27777, maskMove558), (EN.Certificate.SharedKeys.v29731,
       maskMove1118)]⟩,
     ⟨(blockIndex 70), (blockIndex 203), mark70, mark203, template330, [
       (EN.Certificate.SharedKeys.v27828, maskMove560), (EN.Certificate.SharedKeys.v29803,
       maskMove1120)]⟩,
     ⟨(blockIndex 70), (blockIndex 204), mark70, mark204, template330, [
       (EN.Certificate.SharedKeys.v27836, maskMove560), (EN.Certificate.SharedKeys.v29812,
       maskMove1120)]⟩,
     ⟨(blockIndex 70), (blockIndex 205), mark70, mark205, template330, [
       (EN.Certificate.SharedKeys.v27819, maskMove560), (EN.Certificate.SharedKeys.v29763,
       maskMove1120)]⟩,
     ⟨(blockIndex 70), (blockIndex 206), mark70, mark206, template330, [
       (EN.Certificate.SharedKeys.v27861, maskMove560), (EN.Certificate.SharedKeys.v29818,
       maskMove1120)]⟩,
     ⟨(blockIndex 70), (blockIndex 207), mark70, mark207, template330, [
       (EN.Certificate.SharedKeys.v27854, maskMove560), (EN.Certificate.SharedKeys.v29815,
       maskMove1120)]⟩,
     ⟨(blockIndex 70), (blockIndex 208), mark70, mark208, template330, [
       (EN.Certificate.SharedKeys.v27859, maskMove560), (EN.Certificate.SharedKeys.v29782,
       maskMove1120)]⟩,
     ⟨(blockIndex 70), (blockIndex 209), mark70, mark209, template330, [
       (EN.Certificate.SharedKeys.v27849, maskMove560), (EN.Certificate.SharedKeys.v29773,
       maskMove1120)]⟩,
     ⟨(blockIndex 70), (blockIndex 210), mark70, mark210, template330, [
       (EN.Certificate.SharedKeys.v27860, maskMove560), (EN.Certificate.SharedKeys.v29797,
       maskMove1120)]⟩,
     ⟨(blockIndex 70), (blockIndex 211), mark70, mark211, template331, [
       (EN.Certificate.SharedKeys.v29090, maskMove569), (EN.Certificate.SharedKeys.v29849,
       maskMove1129)]⟩,
     ⟨(blockIndex 70), (blockIndex 212), mark70, mark212, template331, [
       (EN.Certificate.SharedKeys.v29107, maskMove569), (EN.Certificate.SharedKeys.v29853,
       maskMove1129)]⟩,
     ⟨(blockIndex 70), (blockIndex 213), mark70, mark213, template331, [
       (EN.Certificate.SharedKeys.v29135, maskMove569), (EN.Certificate.SharedKeys.v29857,
       maskMove1128)]⟩,
     ⟨(blockIndex 70), (blockIndex 214), mark70, mark214, template331, [
       (EN.Certificate.SharedKeys.v29132, maskMove569), (EN.Certificate.SharedKeys.v29855,
       maskMove1129)]⟩,
     ⟨(blockIndex 70), (blockIndex 215), mark70, mark215, template331, [
       (EN.Certificate.SharedKeys.v29120, maskMove569), (EN.Certificate.SharedKeys.v29830,
       maskMove1128)]⟩,
     ⟨(blockIndex 70), (blockIndex 216), mark70, mark216, template331, [
       (EN.Certificate.SharedKeys.v29125, maskMove569), (EN.Certificate.SharedKeys.v29838,
       maskMove1129)]⟩,
     ⟨(blockIndex 70), (blockIndex 217), mark70, mark217, template331, [
       (EN.Certificate.SharedKeys.v29114, maskMove569), (EN.Certificate.SharedKeys.v29829,
       maskMove1129)]⟩,
     ⟨(blockIndex 70), (blockIndex 218), mark70, mark218, template331, [
       (EN.Certificate.SharedKeys.v29129, maskMove569), (EN.Certificate.SharedKeys.v29844,
       maskMove1129)]⟩,
     ⟨(blockIndex 70), (blockIndex 219), mark70, mark219, template332, [
       (EN.Certificate.SharedKeys.v29156, maskMove571), (EN.Certificate.SharedKeys.v29895,
       maskMove1133)]⟩,
     ⟨(blockIndex 70), (blockIndex 220), mark70, mark220, template332, [
       (EN.Certificate.SharedKeys.v29173, maskMove571), (EN.Certificate.SharedKeys.v29899,
       maskMove1133)]⟩,
     ⟨(blockIndex 70), (blockIndex 221), mark70, mark221, template332, [
       (EN.Certificate.SharedKeys.v29146, maskMove571), (EN.Certificate.SharedKeys.v29865,
       maskMove1133)]⟩,
     ⟨(blockIndex 70), (blockIndex 222), mark70, mark222, template332, [
       (EN.Certificate.SharedKeys.v29201, maskMove571), (EN.Certificate.SharedKeys.v29903,
       maskMove1132)]⟩,
     ⟨(blockIndex 70), (blockIndex 223), mark70, mark223, template332, [
       (EN.Certificate.SharedKeys.v29198, maskMove571), (EN.Certificate.SharedKeys.v29901,
       maskMove1133)]⟩,
     ⟨(blockIndex 70), (blockIndex 224), mark70, mark224, template332, [
       (EN.Certificate.SharedKeys.v29186, maskMove571), (EN.Certificate.SharedKeys.v29876,
       maskMove1132)]⟩,
     ⟨(blockIndex 70), (blockIndex 225), mark70, mark225, template332, [
       (EN.Certificate.SharedKeys.v29191, maskMove571), (EN.Certificate.SharedKeys.v29884,
       maskMove1133)]⟩,
     ⟨(blockIndex 70), (blockIndex 226), mark70, mark226, template332, [
       (EN.Certificate.SharedKeys.v29180, maskMove571), (EN.Certificate.SharedKeys.v29875,
       maskMove1133)]⟩] (by checked_rfl)

end Representatives7968

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8000


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 227), mark70, mark227, template332, [
      (EN.Certificate.SharedKeys.v29195, maskMove571), (EN.Certificate.SharedKeys.v29890,
      maskMove1133)]⟩,
     ⟨(blockIndex 71), (blockIndex 71), mark71, mark71, template333, [
       (EN.Certificate.SharedKeys.v19380, maskMove214), (EN.Certificate.SharedKeys.v23199,
       maskMove780)]⟩,
     ⟨(blockIndex 71), (blockIndex 72), mark71, mark72, template333, [
       (EN.Certificate.SharedKeys.v19381, maskMove214), (EN.Certificate.SharedKeys.v23200,
       maskMove780)]⟩,
     ⟨(blockIndex 71), (blockIndex 73), mark71, mark73, template333, [
       (EN.Certificate.SharedKeys.v19384, maskMove214), (EN.Certificate.SharedKeys.v23202,
       maskMove780)]⟩,
     ⟨(blockIndex 71), (blockIndex 74), mark71, mark74, template333, [
       (EN.Certificate.SharedKeys.v19382, maskMove214), (EN.Certificate.SharedKeys.v23201,
       maskMove780)]⟩,
     ⟨(blockIndex 71), (blockIndex 75), mark71, mark75, template333, [
       (EN.Certificate.SharedKeys.v19383, maskMove215), (EN.Certificate.SharedKeys.v23201,
       maskMove783)]⟩,
     ⟨(blockIndex 71), (blockIndex 76), mark71, mark76, template333, [
       (EN.Certificate.SharedKeys.v19385, maskMove215), (EN.Certificate.SharedKeys.v23203,
       maskMove781)]⟩,
     ⟨(blockIndex 71), (blockIndex 77), mark71, mark77, template334, [
       (EN.Certificate.SharedKeys.v19514, maskMove216), (EN.Certificate.SharedKeys.v23249,
       maskMove785)]⟩,
     ⟨(blockIndex 71), (blockIndex 78), mark71, mark78, template334, [
       (EN.Certificate.SharedKeys.v19515, maskMove216), (EN.Certificate.SharedKeys.v23250,
       maskMove785)]⟩,
     ⟨(blockIndex 71), (blockIndex 79), mark71, mark79, template334, [
       (EN.Certificate.SharedKeys.v19506, maskMove216), (EN.Certificate.SharedKeys.v23242,
       maskMove785)]⟩,
     ⟨(blockIndex 71), (blockIndex 80), mark71, mark80, template334, [
       (EN.Certificate.SharedKeys.v19519, maskMove216), (EN.Certificate.SharedKeys.v23253,
       maskMove785)]⟩,
     ⟨(blockIndex 71), (blockIndex 81), mark71, mark81, template334, [
       (EN.Certificate.SharedKeys.v19516, maskMove216), (EN.Certificate.SharedKeys.v23252,
       maskMove785)]⟩,
     ⟨(blockIndex 71), (blockIndex 82), mark71, mark82, template334, [
       (EN.Certificate.SharedKeys.v19517, maskMove216), (EN.Certificate.SharedKeys.v23251,
       maskMove785)]⟩,
     ⟨(blockIndex 71), (blockIndex 83), mark71, mark83, template334, [
       (EN.Certificate.SharedKeys.v19520, maskMove216), (EN.Certificate.SharedKeys.v23254,
       maskMove785)]⟩,
     ⟨(blockIndex 71), (blockIndex 84), mark71, mark84, template335, [
       (EN.Certificate.SharedKeys.v24696, maskMove225), (EN.Certificate.SharedKeys.v30397,
       maskMove793)]⟩,
     ⟨(blockIndex 71), (blockIndex 85), mark71, mark85, template335, [
       (EN.Certificate.SharedKeys.v24699, maskMove225), (EN.Certificate.SharedKeys.v30398,
       maskMove793)]⟩,
     ⟨(blockIndex 71), (blockIndex 86), mark71, mark86, template335, [
       (EN.Certificate.SharedKeys.v24697, maskMove225), (EN.Certificate.SharedKeys.v30400,
       maskMove793)]⟩,
     ⟨(blockIndex 71), (blockIndex 87), mark71, mark87, template335, [
       (EN.Certificate.SharedKeys.v24678, maskMove225), (EN.Certificate.SharedKeys.v30399,
       maskMove793)]⟩,
     ⟨(blockIndex 71), (blockIndex 88), mark71, mark88, template335, [
       (EN.Certificate.SharedKeys.v24698, maskMove225), (EN.Certificate.SharedKeys.v30400,
       maskMove795)]⟩,
     ⟨(blockIndex 71), (blockIndex 89), mark71, mark89, template335, [
       (EN.Certificate.SharedKeys.v24691, maskMove225), (EN.Certificate.SharedKeys.v30399,
       maskMove795)]⟩,
     ⟨(blockIndex 71), (blockIndex 90), mark71, mark90, template336, [
       (EN.Certificate.SharedKeys.v25838, maskMove228), (EN.Certificate.SharedKeys.v30425,
       maskMove798)]⟩,
     ⟨(blockIndex 71), (blockIndex 91), mark71, mark91, template336, [
       (EN.Certificate.SharedKeys.v25840, maskMove228), (EN.Certificate.SharedKeys.v30426,
       maskMove798)]⟩,
     ⟨(blockIndex 71), (blockIndex 92), mark71, mark92, template336, [
       (EN.Certificate.SharedKeys.v25839, maskMove227), (EN.Certificate.SharedKeys.v30418,
       maskMove798)]⟩,
     ⟨(blockIndex 71), (blockIndex 93), mark71, mark93, template336, [
       (EN.Certificate.SharedKeys.v25844, maskMove228), (EN.Certificate.SharedKeys.v30430,
       maskMove798)]⟩,
     ⟨(blockIndex 71), (blockIndex 94), mark71, mark94, template336, [
       (EN.Certificate.SharedKeys.v25841, maskMove228), (EN.Certificate.SharedKeys.v30429,
       maskMove798)]⟩,
     ⟨(blockIndex 71), (blockIndex 95), mark71, mark95, template336, [
       (EN.Certificate.SharedKeys.v25846, maskMove228), (EN.Certificate.SharedKeys.v30428,
       maskMove798)]⟩,
     ⟨(blockIndex 71), (blockIndex 96), mark71, mark96, template336, [
       (EN.Certificate.SharedKeys.v25842, maskMove228), (EN.Certificate.SharedKeys.v30427,
       maskMove798)]⟩,
     ⟨(blockIndex 71), (blockIndex 97), mark71, mark97, template337, [
       (EN.Certificate.SharedKeys.v26497, maskMove238), (EN.Certificate.SharedKeys.v30865,
       maskMove807)]⟩,
     ⟨(blockIndex 71), (blockIndex 98), mark71, mark98, template337, [
       (EN.Certificate.SharedKeys.v26498, maskMove238), (EN.Certificate.SharedKeys.v30866,
       maskMove807)]⟩,
     ⟨(blockIndex 71), (blockIndex 99), mark71, mark99, template337, [
       (EN.Certificate.SharedKeys.v26501, maskMove238), (EN.Certificate.SharedKeys.v30869,
       maskMove807)]⟩,
     ⟨(blockIndex 71), (blockIndex 100), mark71, mark100, template337, [
       (EN.Certificate.SharedKeys.v26499, maskMove238), (EN.Certificate.SharedKeys.v30868,
       maskMove807)]⟩,
     ⟨(blockIndex 71), (blockIndex 101), mark71, mark101, template337, [
       (EN.Certificate.SharedKeys.v26500, maskMove238), (EN.Certificate.SharedKeys.v30867,
       maskMove807)]⟩] (by checked_rfl)

end Representatives8000

namespace Representatives8032


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 102), mark71, mark102, template337, [
      (EN.Certificate.SharedKeys.v26505, maskMove238), (EN.Certificate.SharedKeys.v30869,
      maskMove809)]⟩,
     ⟨(blockIndex 71), (blockIndex 103), mark71, mark103, template337, [
       (EN.Certificate.SharedKeys.v26503, maskMove238), (EN.Certificate.SharedKeys.v30868,
       maskMove809)]⟩,
     ⟨(blockIndex 71), (blockIndex 104), mark71, mark104, template338, [
       (EN.Certificate.SharedKeys.v26728, maskMove241), (EN.Certificate.SharedKeys.v30900,
       maskMove812)]⟩,
     ⟨(blockIndex 71), (blockIndex 105), mark71, mark105, template338, [
       (EN.Certificate.SharedKeys.v26729, maskMove241), (EN.Certificate.SharedKeys.v30901,
       maskMove812)]⟩,
     ⟨(blockIndex 71), (blockIndex 106), mark71, mark106, template338, [
       (EN.Certificate.SharedKeys.v26719, maskMove241), (EN.Certificate.SharedKeys.v30892,
       maskMove812)]⟩,
     ⟨(blockIndex 71), (blockIndex 107), mark71, mark107, template338, [
       (EN.Certificate.SharedKeys.v26732, maskMove241), (EN.Certificate.SharedKeys.v30906,
       maskMove812)]⟩,
     ⟨(blockIndex 71), (blockIndex 108), mark71, mark108, template338, [
       (EN.Certificate.SharedKeys.v26730, maskMove241), (EN.Certificate.SharedKeys.v30905,
       maskMove812)]⟩,
     ⟨(blockIndex 71), (blockIndex 109), mark71, mark109, template338, [
       (EN.Certificate.SharedKeys.v26731, maskMove241), (EN.Certificate.SharedKeys.v30902,
       maskMove812)]⟩,
     ⟨(blockIndex 71), (blockIndex 110), mark71, mark110, template338, [
       (EN.Certificate.SharedKeys.v26736, maskMove241), (EN.Certificate.SharedKeys.v30904,
       maskMove812)]⟩,
     ⟨(blockIndex 71), (blockIndex 111), mark71, mark111, template338, [
       (EN.Certificate.SharedKeys.v26734, maskMove241), (EN.Certificate.SharedKeys.v30903,
       maskMove812)]⟩,
     ⟨(blockIndex 71), (blockIndex 121), mark71, mark121, template339, [
       (EN.Certificate.SharedKeys.v25132, maskMove335), (EN.Certificate.SharedKeys.v28272,
       maskMove918)]⟩,
     ⟨(blockIndex 71), (blockIndex 122), mark71, mark122, template339, [
       (EN.Certificate.SharedKeys.v25127, maskMove335), (EN.Certificate.SharedKeys.v28266,
       maskMove918)]⟩,
     ⟨(blockIndex 71), (blockIndex 123), mark71, mark123, template339, [
       (EN.Certificate.SharedKeys.v25127, maskMove336), (EN.Certificate.SharedKeys.v28258,
       maskMove918)]⟩,
     ⟨(blockIndex 71), (blockIndex 124), mark71, mark124, template339, [
       (EN.Certificate.SharedKeys.v25133, maskMove335), (EN.Certificate.SharedKeys.v28273,
       maskMove918)]⟩,
     ⟨(blockIndex 71), (blockIndex 125), mark71, mark125, template339, [
       (EN.Certificate.SharedKeys.v25129, maskMove338), (EN.Certificate.SharedKeys.v28268,
       maskMove919)]⟩,
     ⟨(blockIndex 71), (blockIndex 126), mark71, mark126, template339, [
       (EN.Certificate.SharedKeys.v25134, maskMove335), (EN.Certificate.SharedKeys.v28275,
       maskMove918)]⟩,
     ⟨(blockIndex 71), (blockIndex 133), mark71, mark133, template340, [
       (EN.Certificate.SharedKeys.v25186, maskMove348), (EN.Certificate.SharedKeys.v28357,
       maskMove926)]⟩,
     ⟨(blockIndex 71), (blockIndex 134), mark71, mark134, template340, [
       (EN.Certificate.SharedKeys.v25183, maskMove348), (EN.Certificate.SharedKeys.v28353,
       maskMove926)]⟩,
     ⟨(blockIndex 71), (blockIndex 135), mark71, mark135, template340, [
       (EN.Certificate.SharedKeys.v25179, maskMove348), (EN.Certificate.SharedKeys.v28348,
       maskMove926)]⟩,
     ⟨(blockIndex 71), (blockIndex 136), mark71, mark136, template340, [
       (EN.Certificate.SharedKeys.v25174, maskMove348), (EN.Certificate.SharedKeys.v28342,
       maskMove926)]⟩,
     ⟨(blockIndex 71), (blockIndex 137), mark71, mark137, template340, [
       (EN.Certificate.SharedKeys.v25161, maskMove348), (EN.Certificate.SharedKeys.v28335,
       maskMove926)]⟩,
     ⟨(blockIndex 71), (blockIndex 138), mark71, mark138, template340, [
       (EN.Certificate.SharedKeys.v25168, maskMove348), (EN.Certificate.SharedKeys.v28327,
       maskMove926)]⟩,
     ⟨(blockIndex 71), (blockIndex 139), mark71, mark139, template340, [
       (EN.Certificate.SharedKeys.v25188, maskMove348), (EN.Certificate.SharedKeys.v28360,
       maskMove926)]⟩,
     ⟨(blockIndex 71), (blockIndex 140), mark71, mark140, template341, [
       (EN.Certificate.SharedKeys.v23487, maskMove359), (EN.Certificate.SharedKeys.v32142,
       maskMove941)]⟩,
     ⟨(blockIndex 71), (blockIndex 141), mark71, mark141, template341, [
       (EN.Certificate.SharedKeys.v23489, maskMove359), (EN.Certificate.SharedKeys.v32144,
       maskMove941)]⟩,
     ⟨(blockIndex 71), (blockIndex 142), mark71, mark142, template341, [
       (EN.Certificate.SharedKeys.v23483, maskMove359), (EN.Certificate.SharedKeys.v32130,
       maskMove941)]⟩,
     ⟨(blockIndex 71), (blockIndex 143), mark71, mark143, template341, [
       (EN.Certificate.SharedKeys.v23491, maskMove359), (EN.Certificate.SharedKeys.v32147,
       maskMove941)]⟩,
     ⟨(blockIndex 71), (blockIndex 144), mark71, mark144, template341, [
       (EN.Certificate.SharedKeys.v23488, maskMove359), (EN.Certificate.SharedKeys.v32138,
       maskMove941)]⟩,
     ⟨(blockIndex 71), (blockIndex 145), mark71, mark145, template341, [
       (EN.Certificate.SharedKeys.v23490, maskMove359), (EN.Certificate.SharedKeys.v32143,
       maskMove940)]⟩,
     ⟨(blockIndex 71), (blockIndex 146), mark71, mark146, template342, [
       (EN.Certificate.SharedKeys.v32038, maskMove365), (EN.Certificate.SharedKeys.v32189,
       maskMove944)]⟩,
     ⟨(blockIndex 71), (blockIndex 147), mark71, mark147, template342, [
       (EN.Certificate.SharedKeys.v32039, maskMove365), (EN.Certificate.SharedKeys.v32190,
       maskMove944)]⟩,
     ⟨(blockIndex 71), (blockIndex 148), mark71, mark148, template342, [
       (EN.Certificate.SharedKeys.v32033, maskMove365), (EN.Certificate.SharedKeys.v32159,
       maskMove944)]⟩] (by checked_rfl)

end Representatives8032

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8064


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
    [⟨(blockIndex 71), (blockIndex 149), mark71, mark149, template342, [
      (EN.Certificate.SharedKeys.v32043, maskMove365), (EN.Certificate.SharedKeys.v32193,
      maskMove944)]⟩,
     ⟨(blockIndex 71), (blockIndex 150), mark71, mark150, template342, [
       (EN.Certificate.SharedKeys.v32042, maskMove365), (EN.Certificate.SharedKeys.v32192,
       maskMove944)]⟩,
     ⟨(blockIndex 71), (blockIndex 151), mark71, mark151, template342, [
       (EN.Certificate.SharedKeys.v32040, maskMove365), (EN.Certificate.SharedKeys.v32176,
       maskMove944)]⟩,
     ⟨(blockIndex 71), (blockIndex 152), mark71, mark152, template342, [
       (EN.Certificate.SharedKeys.v32041, maskMove365), (EN.Certificate.SharedKeys.v32183,
       maskMove944)]⟩,
     ⟨(blockIndex 71), (blockIndex 153), mark71, mark153, template343, [
       (EN.Certificate.SharedKeys.v32070, maskMove377), (EN.Certificate.SharedKeys.v32244,
       maskMove952)]⟩,
     ⟨(blockIndex 71), (blockIndex 154), mark71, mark154, template343, [
       (EN.Certificate.SharedKeys.v32072, maskMove377), (EN.Certificate.SharedKeys.v32245,
       maskMove952)]⟩,
     ⟨(blockIndex 71), (blockIndex 155), mark71, mark155, template343, [
       (EN.Certificate.SharedKeys.v32059, maskMove377), (EN.Certificate.SharedKeys.v32248,
       maskMove952)]⟩,
     ⟨(blockIndex 71), (blockIndex 156), mark71, mark156, template343, [
       (EN.Certificate.SharedKeys.v32073, maskMove377), (EN.Certificate.SharedKeys.v32247,
       maskMove952)]⟩,
     ⟨(blockIndex 71), (blockIndex 157), mark71, mark157, template343, [
       (EN.Certificate.SharedKeys.v32060, maskMove375), (EN.Certificate.SharedKeys.v32214,
       maskMove952)]⟩,
     ⟨(blockIndex 71), (blockIndex 158), mark71, mark158, template343, [
       (EN.Certificate.SharedKeys.v32066, maskMove377), (EN.Certificate.SharedKeys.v32231,
       maskMove952)]⟩,
     ⟨(blockIndex 71), (blockIndex 159), mark71, mark159, template343, [
       (EN.Certificate.SharedKeys.v32071, maskMove375), (EN.Certificate.SharedKeys.v32238,
       maskMove952)]⟩,
     ⟨(blockIndex 71), (blockIndex 160), mark71, mark160, template344, [
       (EN.Certificate.SharedKeys.v32112, maskMove380), (EN.Certificate.SharedKeys.v32310,
       maskMove954)]⟩,
     ⟨(blockIndex 71), (blockIndex 161), mark71, mark161, template344, [
       (EN.Certificate.SharedKeys.v32113, maskMove380), (EN.Certificate.SharedKeys.v32311,
       maskMove954)]⟩,
     ⟨(blockIndex 71), (blockIndex 162), mark71, mark162, template344, [
       (EN.Certificate.SharedKeys.v32086, maskMove380), (EN.Certificate.SharedKeys.v32270,
       maskMove954)]⟩,
     ⟨(blockIndex 71), (blockIndex 163), mark71, mark163, template344, [
       (EN.Certificate.SharedKeys.v32115, maskMove380), (EN.Certificate.SharedKeys.v32314,
       maskMove954)]⟩,
     ⟨(blockIndex 71), (blockIndex 164), mark71, mark164, template344, [
       (EN.Certificate.SharedKeys.v32114, maskMove380), (EN.Certificate.SharedKeys.v32313,
       maskMove954)]⟩,
     ⟨(blockIndex 71), (blockIndex 165), mark71, mark165, template344, [
       (EN.Certificate.SharedKeys.v32094, maskMove380), (EN.Certificate.SharedKeys.v32280,
       maskMove954)]⟩,
     ⟨(blockIndex 71), (blockIndex 166), mark71, mark166, template344, [
       (EN.Certificate.SharedKeys.v32101, maskMove380), (EN.Certificate.SharedKeys.v32297,
       maskMove954)]⟩,
     ⟨(blockIndex 71), (blockIndex 167), mark71, mark167, template344, [
       (EN.Certificate.SharedKeys.v32107, maskMove380), (EN.Certificate.SharedKeys.v32304,
       maskMove954)]⟩,
     ⟨(blockIndex 71), (blockIndex 168), mark71, mark168, template345, [
       (EN.Certificate.SharedKeys.v27417, maskMove497), (EN.Certificate.SharedKeys.v31292,
       maskMove1070)]⟩,
     ⟨(blockIndex 71), (blockIndex 169), mark71, mark169, template345, [
       (EN.Certificate.SharedKeys.v27416, maskMove497), (EN.Certificate.SharedKeys.v31293,
       maskMove1068)]⟩,
     ⟨(blockIndex 71), (blockIndex 170), mark71, mark170, template345, [
       (EN.Certificate.SharedKeys.v27408, maskMove497), (EN.Certificate.SharedKeys.v31297,
       maskMove1070)]⟩,
     ⟨(blockIndex 71), (blockIndex 171), mark71, mark171, template345, [
       (EN.Certificate.SharedKeys.v27402, maskMove497), (EN.Certificate.SharedKeys.v31296,
       maskMove1070)]⟩,
     ⟨(blockIndex 71), (blockIndex 172), mark71, mark172, template345, [
       (EN.Certificate.SharedKeys.v27409, maskMove498), (EN.Certificate.SharedKeys.v31294,
       maskMove1070)]⟩,
     ⟨(blockIndex 71), (blockIndex 173), mark71, mark173, template345, [
       (EN.Certificate.SharedKeys.v27418, maskMove497), (EN.Certificate.SharedKeys.v31295,
       maskMove1070)]⟩,
     ⟨(blockIndex 71), (blockIndex 174), mark71, mark174, template346, [
       (EN.Certificate.SharedKeys.v28272, maskMove500), (EN.Certificate.SharedKeys.v31318,
       maskMove1074)]⟩,
     ⟨(blockIndex 71), (blockIndex 175), mark71, mark175, template346, [
       (EN.Certificate.SharedKeys.v28266, maskMove500), (EN.Certificate.SharedKeys.v31319,
       maskMove1074)]⟩,
     ⟨(blockIndex 71), (blockIndex 176), mark71, mark176, template346, [
       (EN.Certificate.SharedKeys.v28258, maskMove500), (EN.Certificate.SharedKeys.v31311,
       maskMove1074)]⟩,
     ⟨(blockIndex 71), (blockIndex 177), mark71, mark177, template346, [
       (EN.Certificate.SharedKeys.v28273, maskMove500), (EN.Certificate.SharedKeys.v31323,
       maskMove1074)]⟩,
     ⟨(blockIndex 71), (blockIndex 178), mark71, mark178, template346, [
       (EN.Certificate.SharedKeys.v28261, maskMove501), (EN.Certificate.SharedKeys.v31322,
       maskMove1074)]⟩,
     ⟨(blockIndex 71), (blockIndex 179), mark71, mark179, template346, [
       (EN.Certificate.SharedKeys.v28274, maskMove500), (EN.Certificate.SharedKeys.v31320,
       maskMove1074)]⟩,
     ⟨(blockIndex 71), (blockIndex 180), mark71, mark180, template346, [
       (EN.Certificate.SharedKeys.v28275, maskMove500), (EN.Certificate.SharedKeys.v31321,
       maskMove1074)]⟩] (by checked_rfl)

end Representatives8064

namespace Representatives8096


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 181), mark71, mark181, template347, [
      (EN.Certificate.SharedKeys.v27545, maskMove514), (EN.Certificate.SharedKeys.v31627,
      maskMove1083)]⟩,
     ⟨(blockIndex 71), (blockIndex 182), mark71, mark182, template347, [
       (EN.Certificate.SharedKeys.v27541, maskMove514), (EN.Certificate.SharedKeys.v31628,
       maskMove1081)]⟩,
     ⟨(blockIndex 71), (blockIndex 183), mark71, mark183, template347, [
       (EN.Certificate.SharedKeys.v27536, maskMove514), (EN.Certificate.SharedKeys.v31633,
       maskMove1083)]⟩,
     ⟨(blockIndex 71), (blockIndex 184), mark71, mark184, template347, [
       (EN.Certificate.SharedKeys.v27515, maskMove514), (EN.Certificate.SharedKeys.v31632,
       maskMove1083)]⟩,
     ⟨(blockIndex 71), (blockIndex 185), mark71, mark185, template347, [
       (EN.Certificate.SharedKeys.v27523, maskMove514), (EN.Certificate.SharedKeys.v31629,
       maskMove1083)]⟩,
     ⟨(blockIndex 71), (blockIndex 186), mark71, mark186, template347, [
       (EN.Certificate.SharedKeys.v27546, maskMove514), (EN.Certificate.SharedKeys.v31630,
       maskMove1083)]⟩,
     ⟨(blockIndex 71), (blockIndex 187), mark71, mark187, template347, [
       (EN.Certificate.SharedKeys.v27548, maskMove514), (EN.Certificate.SharedKeys.v31631,
       maskMove1083)]⟩,
     ⟨(blockIndex 71), (blockIndex 188), mark71, mark188, template348, [
       (EN.Certificate.SharedKeys.v28357, maskMove516), (EN.Certificate.SharedKeys.v31659,
       maskMove1087)]⟩,
     ⟨(blockIndex 71), (blockIndex 189), mark71, mark189, template348, [
       (EN.Certificate.SharedKeys.v28353, maskMove516), (EN.Certificate.SharedKeys.v31660,
       maskMove1087)]⟩,
     ⟨(blockIndex 71), (blockIndex 190), mark71, mark190, template348, [
       (EN.Certificate.SharedKeys.v28348, maskMove516), (EN.Certificate.SharedKeys.v31651,
       maskMove1087)]⟩,
     ⟨(blockIndex 71), (blockIndex 191), mark71, mark191, template348, [
       (EN.Certificate.SharedKeys.v28342, maskMove516), (EN.Certificate.SharedKeys.v31665,
       maskMove1087)]⟩,
     ⟨(blockIndex 71), (blockIndex 192), mark71, mark192, template348, [
       (EN.Certificate.SharedKeys.v28318, maskMove516), (EN.Certificate.SharedKeys.v31664,
       maskMove1087)]⟩,
     ⟨(blockIndex 71), (blockIndex 193), mark71, mark193, template348, [
       (EN.Certificate.SharedKeys.v28327, maskMove516), (EN.Certificate.SharedKeys.v31661,
       maskMove1087)]⟩,
     ⟨(blockIndex 71), (blockIndex 194), mark71, mark194, template348, [
       (EN.Certificate.SharedKeys.v28358, maskMove516), (EN.Certificate.SharedKeys.v31662,
       maskMove1087)]⟩,
     ⟨(blockIndex 71), (blockIndex 195), mark71, mark195, template348, [
       (EN.Certificate.SharedKeys.v28360, maskMove516), (EN.Certificate.SharedKeys.v31663,
       maskMove1087)]⟩,
     ⟨(blockIndex 71), (blockIndex 196), mark71, mark196, template349, [
       (EN.Certificate.SharedKeys.v32142, maskMove562), (EN.Certificate.SharedKeys.v32354,
       maskMove1121)]⟩,
     ⟨(blockIndex 71), (blockIndex 197), mark71, mark197, template349, [
       (EN.Certificate.SharedKeys.v32144, maskMove562), (EN.Certificate.SharedKeys.v32355,
       maskMove1121)]⟩,
     ⟨(blockIndex 71), (blockIndex 198), mark71, mark198, template349, [
       (EN.Certificate.SharedKeys.v32130, maskMove562), (EN.Certificate.SharedKeys.v32357,
       maskMove1121)]⟩,
     ⟨(blockIndex 71), (blockIndex 199), mark71, mark199, template349, [
       (EN.Certificate.SharedKeys.v32145, maskMove562), (EN.Certificate.SharedKeys.v32356,
       maskMove1121)]⟩,
     ⟨(blockIndex 71), (blockIndex 200), mark71, mark200, template349, [
       (EN.Certificate.SharedKeys.v32138, maskMove562), (EN.Certificate.SharedKeys.v32343,
       maskMove1121)]⟩,
     ⟨(blockIndex 71), (blockIndex 201), mark71, mark201, template349, [
       (EN.Certificate.SharedKeys.v32131, maskMove561), (EN.Certificate.SharedKeys.v32335,
       maskMove1121)]⟩,
     ⟨(blockIndex 71), (blockIndex 202), mark71, mark202, template349, [
       (EN.Certificate.SharedKeys.v32143, maskMove561), (EN.Certificate.SharedKeys.v32349,
       maskMove1121)]⟩,
     ⟨(blockIndex 71), (blockIndex 203), mark71, mark203, template350, [
       (EN.Certificate.SharedKeys.v32189, maskMove565), (EN.Certificate.SharedKeys.v32402,
       maskMove1124)]⟩,
     ⟨(blockIndex 71), (blockIndex 204), mark71, mark204, template350, [
       (EN.Certificate.SharedKeys.v32190, maskMove565), (EN.Certificate.SharedKeys.v32403,
       maskMove1124)]⟩,
     ⟨(blockIndex 71), (blockIndex 205), mark71, mark205, template350, [
       (EN.Certificate.SharedKeys.v32159, maskMove565), (EN.Certificate.SharedKeys.v32374,
       maskMove1124)]⟩,
     ⟨(blockIndex 71), (blockIndex 206), mark71, mark206, template350, [
       (EN.Certificate.SharedKeys.v32193, maskMove565), (EN.Certificate.SharedKeys.v32405,
       maskMove1124)]⟩,
     ⟨(blockIndex 71), (blockIndex 207), mark71, mark207, template350, [
       (EN.Certificate.SharedKeys.v32191, maskMove565), (EN.Certificate.SharedKeys.v32404,
       maskMove1124)]⟩,
     ⟨(blockIndex 71), (blockIndex 208), mark71, mark208, template350, [
       (EN.Certificate.SharedKeys.v32176, maskMove565), (EN.Certificate.SharedKeys.v32391,
       maskMove1124)]⟩,
     ⟨(blockIndex 71), (blockIndex 209), mark71, mark209, template350, [
       (EN.Certificate.SharedKeys.v32168, maskMove565), (EN.Certificate.SharedKeys.v32383,
       maskMove1124)]⟩,
     ⟨(blockIndex 71), (blockIndex 210), mark71, mark210, template350, [
       (EN.Certificate.SharedKeys.v32183, maskMove565), (EN.Certificate.SharedKeys.v32397,
       maskMove1124)]⟩,
     ⟨(blockIndex 71), (blockIndex 211), mark71, mark211, template351, [
       (EN.Certificate.SharedKeys.v32244, maskMove572), (EN.Certificate.SharedKeys.v32450,
       maskMove1134)]⟩,
     ⟨(blockIndex 71), (blockIndex 212), mark71, mark212, template351, [
       (EN.Certificate.SharedKeys.v32245, maskMove572), (EN.Certificate.SharedKeys.v32451,
       maskMove1134)]⟩] (by checked_rfl)

end Representatives8096

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8128


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 213), mark71, mark213, template351, [
      (EN.Certificate.SharedKeys.v32248, maskMove572), (EN.Certificate.SharedKeys.v32453,
      maskMove1134)]⟩,
     ⟨(blockIndex 71), (blockIndex 214), mark71, mark214, template351, [
       (EN.Certificate.SharedKeys.v32246, maskMove572), (EN.Certificate.SharedKeys.v32452,
       maskMove1134)]⟩,
     ⟨(blockIndex 71), (blockIndex 215), mark71, mark215, template351, [
       (EN.Certificate.SharedKeys.v32214, maskMove572), (EN.Certificate.SharedKeys.v32422,
       maskMove1134)]⟩,
     ⟨(blockIndex 71), (blockIndex 216), mark71, mark216, template351, [
       (EN.Certificate.SharedKeys.v32231, maskMove572), (EN.Certificate.SharedKeys.v32439,
       maskMove1134)]⟩,
     ⟨(blockIndex 71), (blockIndex 217), mark71, mark217, template351, [
       (EN.Certificate.SharedKeys.v32223, maskMove572), (EN.Certificate.SharedKeys.v32431,
       maskMove1134)]⟩,
     ⟨(blockIndex 71), (blockIndex 218), mark71, mark218, template351, [
       (EN.Certificate.SharedKeys.v32238, maskMove572), (EN.Certificate.SharedKeys.v32445,
       maskMove1134)]⟩,
     ⟨(blockIndex 71), (blockIndex 219), mark71, mark219, template352, [
       (EN.Certificate.SharedKeys.v32310, maskMove574), (EN.Certificate.SharedKeys.v32508,
       maskMove1137)]⟩,
     ⟨(blockIndex 71), (blockIndex 220), mark71, mark220, template352, [
       (EN.Certificate.SharedKeys.v32311, maskMove574), (EN.Certificate.SharedKeys.v32509,
       maskMove1137)]⟩,
     ⟨(blockIndex 71), (blockIndex 221), mark71, mark221, template352, [
       (EN.Certificate.SharedKeys.v32270, maskMove574), (EN.Certificate.SharedKeys.v32471,
       maskMove1137)]⟩,
     ⟨(blockIndex 71), (blockIndex 222), mark71, mark222, template352, [
       (EN.Certificate.SharedKeys.v32314, maskMove574), (EN.Certificate.SharedKeys.v32511,
       maskMove1137)]⟩,
     ⟨(blockIndex 71), (blockIndex 223), mark71, mark223, template352, [
       (EN.Certificate.SharedKeys.v32312, maskMove574), (EN.Certificate.SharedKeys.v32510,
       maskMove1137)]⟩,
     ⟨(blockIndex 71), (blockIndex 224), mark71, mark224, template352, [
       (EN.Certificate.SharedKeys.v32280, maskMove574), (EN.Certificate.SharedKeys.v32480,
       maskMove1137)]⟩,
     ⟨(blockIndex 71), (blockIndex 225), mark71, mark225, template352, [
       (EN.Certificate.SharedKeys.v32297, maskMove574), (EN.Certificate.SharedKeys.v32497,
       maskMove1137)]⟩,
     ⟨(blockIndex 71), (blockIndex 226), mark71, mark226, template352, [
       (EN.Certificate.SharedKeys.v32289, maskMove574), (EN.Certificate.SharedKeys.v32489,
       maskMove1137)]⟩,
     ⟨(blockIndex 71), (blockIndex 227), mark71, mark227, template352, [
       (EN.Certificate.SharedKeys.v32304, maskMove574), (EN.Certificate.SharedKeys.v32503,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), mark72, mark72, template333, [
       (EN.Certificate.SharedKeys.v19386, maskMove214), (EN.Certificate.SharedKeys.v23204,
       maskMove780)]⟩,
     ⟨(blockIndex 72), (blockIndex 73), mark72, mark73, template333, [
       (EN.Certificate.SharedKeys.v19389, maskMove214), (EN.Certificate.SharedKeys.v23206,
       maskMove780)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), mark72, mark74, template333, [
       (EN.Certificate.SharedKeys.v19387, maskMove214), (EN.Certificate.SharedKeys.v23205,
       maskMove780)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), mark72, mark75, template333, [
       (EN.Certificate.SharedKeys.v19388, maskMove215), (EN.Certificate.SharedKeys.v23205,
       maskMove783)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), mark72, mark76, template333, [
       (EN.Certificate.SharedKeys.v19390, maskMove215), (EN.Certificate.SharedKeys.v23207,
       maskMove781)]⟩,
     ⟨(blockIndex 72), (blockIndex 77), mark72, mark77, template334, [
       (EN.Certificate.SharedKeys.v19515, maskMove216), (EN.Certificate.SharedKeys.v23250,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 78), mark72, mark78, template334, [
       (EN.Certificate.SharedKeys.v19522, maskMove216), (EN.Certificate.SharedKeys.v23256,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 79), mark72, mark79, template334, [
       (EN.Certificate.SharedKeys.v19507, maskMove216), (EN.Certificate.SharedKeys.v23243,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 80), mark72, mark80, template334, [
       (EN.Certificate.SharedKeys.v19526, maskMove216), (EN.Certificate.SharedKeys.v23259,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 81), mark72, mark81, template334, [
       (EN.Certificate.SharedKeys.v19523, maskMove216), (EN.Certificate.SharedKeys.v23258,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 82), mark72, mark82, template334, [
       (EN.Certificate.SharedKeys.v19524, maskMove216), (EN.Certificate.SharedKeys.v23257,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 83), mark72, mark83, template334, [
       (EN.Certificate.SharedKeys.v19527, maskMove216), (EN.Certificate.SharedKeys.v23260,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 84), mark72, mark84, template335, [
       (EN.Certificate.SharedKeys.v24699, maskMove225), (EN.Certificate.SharedKeys.v30398,
       maskMove793)]⟩,
     ⟨(blockIndex 72), (blockIndex 85), mark72, mark85, template335, [
       (EN.Certificate.SharedKeys.v24708, maskMove225), (EN.Certificate.SharedKeys.v30402,
       maskMove793)]⟩,
     ⟨(blockIndex 72), (blockIndex 86), mark72, mark86, template335, [
       (EN.Certificate.SharedKeys.v24703, maskMove225), (EN.Certificate.SharedKeys.v30404,
       maskMove793)]⟩,
     ⟨(blockIndex 72), (blockIndex 87), mark72, mark87, template335, [
       (EN.Certificate.SharedKeys.v24681, maskMove225), (EN.Certificate.SharedKeys.v30403,
       maskMove793)]⟩,
     ⟨(blockIndex 72), (blockIndex 88), mark72, mark88, template335, [
       (EN.Certificate.SharedKeys.v24706, maskMove225), (EN.Certificate.SharedKeys.v30404,
       maskMove795)]⟩] (by checked_rfl)

end Representatives8128

namespace Representatives8160


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 89), mark72, mark89, template335, [
      (EN.Certificate.SharedKeys.v24694, maskMove225), (EN.Certificate.SharedKeys.v30403,
      maskMove795)]⟩,
     ⟨(blockIndex 72), (blockIndex 90), mark72, mark90, template336, [
       (EN.Certificate.SharedKeys.v25840, maskMove228), (EN.Certificate.SharedKeys.v30426,
       maskMove798)]⟩,
     ⟨(blockIndex 72), (blockIndex 91), mark72, mark91, template336, [
       (EN.Certificate.SharedKeys.v25847, maskMove227), (EN.Certificate.SharedKeys.v30432,
       maskMove798)]⟩,
     ⟨(blockIndex 72), (blockIndex 92), mark72, mark92, template336, [
       (EN.Certificate.SharedKeys.v25840, maskMove227), (EN.Certificate.SharedKeys.v30419,
       maskMove798)]⟩,
     ⟨(blockIndex 72), (blockIndex 93), mark72, mark93, template336, [
       (EN.Certificate.SharedKeys.v25849, maskMove227), (EN.Certificate.SharedKeys.v30436,
       maskMove798)]⟩,
     ⟨(blockIndex 72), (blockIndex 94), mark72, mark94, template336, [
       (EN.Certificate.SharedKeys.v25848, maskMove227), (EN.Certificate.SharedKeys.v30435,
       maskMove798)]⟩,
     ⟨(blockIndex 72), (blockIndex 95), mark72, mark95, template336, [
       (EN.Certificate.SharedKeys.v25851, maskMove227), (EN.Certificate.SharedKeys.v30434,
       maskMove798)]⟩,
     ⟨(blockIndex 72), (blockIndex 96), mark72, mark96, template336, [
       (EN.Certificate.SharedKeys.v25849, maskMove228), (EN.Certificate.SharedKeys.v30433,
       maskMove798)]⟩,
     ⟨(blockIndex 72), (blockIndex 97), mark72, mark97, template337, [
       (EN.Certificate.SharedKeys.v26498, maskMove238), (EN.Certificate.SharedKeys.v30866,
       maskMove807)]⟩,
     ⟨(blockIndex 72), (blockIndex 98), mark72, mark98, template337, [
       (EN.Certificate.SharedKeys.v26506, maskMove238), (EN.Certificate.SharedKeys.v30871,
       maskMove807)]⟩,
     ⟨(blockIndex 72), (blockIndex 99), mark72, mark99, template337, [
       (EN.Certificate.SharedKeys.v26509, maskMove238), (EN.Certificate.SharedKeys.v30874,
       maskMove807)]⟩,
     ⟨(blockIndex 72), (blockIndex 100), mark72, mark100, template337, [
       (EN.Certificate.SharedKeys.v26507, maskMove238), (EN.Certificate.SharedKeys.v30873,
       maskMove807)]⟩,
     ⟨(blockIndex 72), (blockIndex 101), mark72, mark101, template337, [
       (EN.Certificate.SharedKeys.v26508, maskMove238), (EN.Certificate.SharedKeys.v30872,
       maskMove807)]⟩,
     ⟨(blockIndex 72), (blockIndex 102), mark72, mark102, template337, [
       (EN.Certificate.SharedKeys.v26513, maskMove238), (EN.Certificate.SharedKeys.v30874,
       maskMove809)]⟩,
     ⟨(blockIndex 72), (blockIndex 103), mark72, mark103, template337, [
       (EN.Certificate.SharedKeys.v26511, maskMove238), (EN.Certificate.SharedKeys.v30873,
       maskMove809)]⟩,
     ⟨(blockIndex 72), (blockIndex 104), mark72, mark104, template338, [
       (EN.Certificate.SharedKeys.v26729, maskMove241), (EN.Certificate.SharedKeys.v30901,
       maskMove812)]⟩,
     ⟨(blockIndex 72), (blockIndex 105), mark72, mark105, template338, [
       (EN.Certificate.SharedKeys.v26737, maskMove241), (EN.Certificate.SharedKeys.v30908,
       maskMove812)]⟩,
     ⟨(blockIndex 72), (blockIndex 106), mark72, mark106, template338, [
       (EN.Certificate.SharedKeys.v26720, maskMove241), (EN.Certificate.SharedKeys.v30893,
       maskMove812)]⟩,
     ⟨(blockIndex 72), (blockIndex 107), mark72, mark107, template338, [
       (EN.Certificate.SharedKeys.v26740, maskMove241), (EN.Certificate.SharedKeys.v30913,
       maskMove812)]⟩,
     ⟨(blockIndex 72), (blockIndex 108), mark72, mark108, template338, [
       (EN.Certificate.SharedKeys.v26738, maskMove241), (EN.Certificate.SharedKeys.v30912,
       maskMove812)]⟩,
     ⟨(blockIndex 72), (blockIndex 109), mark72, mark109, template338, [
       (EN.Certificate.SharedKeys.v26739, maskMove241), (EN.Certificate.SharedKeys.v30909,
       maskMove812)]⟩,
     ⟨(blockIndex 72), (blockIndex 110), mark72, mark110, template338, [
       (EN.Certificate.SharedKeys.v26744, maskMove241), (EN.Certificate.SharedKeys.v30911,
       maskMove812)]⟩,
     ⟨(blockIndex 72), (blockIndex 111), mark72, mark111, template338, [
       (EN.Certificate.SharedKeys.v26742, maskMove241), (EN.Certificate.SharedKeys.v30910,
       maskMove812)]⟩,
     ⟨(blockIndex 72), (blockIndex 121), mark72, mark121, template339, [
       (EN.Certificate.SharedKeys.v25127, maskMove335), (EN.Certificate.SharedKeys.v28266,
       maskMove918)]⟩,
     ⟨(blockIndex 72), (blockIndex 122), mark72, mark122, template339, [
       (EN.Certificate.SharedKeys.v25125, maskMove335), (EN.Certificate.SharedKeys.v28265,
       maskMove918)]⟩,
     ⟨(blockIndex 72), (blockIndex 123), mark72, mark123, template339, [
       (EN.Certificate.SharedKeys.v25126, maskMove335), (EN.Certificate.SharedKeys.v28257,
       maskMove918)]⟩,
     ⟨(blockIndex 72), (blockIndex 125), mark72, mark125, template339, [
       (EN.Certificate.SharedKeys.v25128, maskMove335), (EN.Certificate.SharedKeys.v28267,
       maskMove918)]⟩,
     ⟨(blockIndex 72), (blockIndex 126), mark72, mark126, template339, [
       (EN.Certificate.SharedKeys.v25130, maskMove335), (EN.Certificate.SharedKeys.v28270,
       maskMove918)]⟩,
     ⟨(blockIndex 72), (blockIndex 133), mark72, mark133, template340, [
       (EN.Certificate.SharedKeys.v25183, maskMove348), (EN.Certificate.SharedKeys.v28353,
       maskMove926)]⟩,
     ⟨(blockIndex 72), (blockIndex 134), mark72, mark134, template340, [
       (EN.Certificate.SharedKeys.v25182, maskMove348), (EN.Certificate.SharedKeys.v28352,
       maskMove926)]⟩,
     ⟨(blockIndex 72), (blockIndex 135), mark72, mark135, template340, [
       (EN.Certificate.SharedKeys.v25178, maskMove348), (EN.Certificate.SharedKeys.v28347,
       maskMove926)]⟩,
     ⟨(blockIndex 72), (blockIndex 136), mark72, mark136, template340, [
       (EN.Certificate.SharedKeys.v25173, maskMove348), (EN.Certificate.SharedKeys.v28341,
       maskMove926)]⟩] (by checked_rfl)

end Representatives8160

end EN.Certificate.ReplayFlagActions.Block325
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock325.B0022 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8192


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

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
    [⟨(blockIndex 72), (blockIndex 137), mark72, mark137, template340, [
      (EN.Certificate.SharedKeys.v25160, maskMove348), (EN.Certificate.SharedKeys.v28334,
      maskMove926)]⟩,
     ⟨(blockIndex 72), (blockIndex 138), mark72, mark138, template340, [
       (EN.Certificate.SharedKeys.v25167, maskMove348), (EN.Certificate.SharedKeys.v28326,
       maskMove926)]⟩,
     ⟨(blockIndex 72), (blockIndex 139), mark72, mark139, template340, [
       (EN.Certificate.SharedKeys.v25185, maskMove348), (EN.Certificate.SharedKeys.v28356,
       maskMove926)]⟩,
     ⟨(blockIndex 72), (blockIndex 140), mark72, mark140, template341, [
       (EN.Certificate.SharedKeys.v23489, maskMove359), (EN.Certificate.SharedKeys.v32144,
       maskMove941)]⟩,
     ⟨(blockIndex 72), (blockIndex 141), mark72, mark141, template341, [
       (EN.Certificate.SharedKeys.v23493, maskMove359), (EN.Certificate.SharedKeys.v32148,
       maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 142), mark72, mark142, template341, [
       (EN.Certificate.SharedKeys.v23484, maskMove359), (EN.Certificate.SharedKeys.v32132,
       maskMove941)]⟩,
     ⟨(blockIndex 72), (blockIndex 143), mark72, mark143, template341, [
       (EN.Certificate.SharedKeys.v23495, maskMove359), (EN.Certificate.SharedKeys.v32150,
       maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 144), mark72, mark144, template341, [
       (EN.Certificate.SharedKeys.v23490, maskMove361), (EN.Certificate.SharedKeys.v32139,
       maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 145), mark72, mark145, template341, [
       (EN.Certificate.SharedKeys.v23494, maskMove359), (EN.Certificate.SharedKeys.v32144,
       maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 146), mark72, mark146, template342, [
       (EN.Certificate.SharedKeys.v32039, maskMove365), (EN.Certificate.SharedKeys.v32190,
       maskMove944)]⟩,
     ⟨(blockIndex 72), (blockIndex 147), mark72, mark147, template342, [
       (EN.Certificate.SharedKeys.v32045, maskMove365), (EN.Certificate.SharedKeys.v32195,
       maskMove944)]⟩,
     ⟨(blockIndex 72), (blockIndex 148), mark72, mark148, template342, [
       (EN.Certificate.SharedKeys.v32034, maskMove365), (EN.Certificate.SharedKeys.v32160,
       maskMove944)]⟩,
     ⟨(blockIndex 72), (blockIndex 149), mark72, mark149, template342, [
       (EN.Certificate.SharedKeys.v32048, maskMove365), (EN.Certificate.SharedKeys.v32198,
       maskMove944)]⟩,
     ⟨(blockIndex 72), (blockIndex 150), mark72, mark150, template342, [
       (EN.Certificate.SharedKeys.v32047, maskMove365), (EN.Certificate.SharedKeys.v32197,
       maskMove944)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), mark72, mark151, template342, [
       (EN.Certificate.SharedKeys.v32041, maskMove367), (EN.Certificate.SharedKeys.v32177,
       maskMove944)]⟩,
     ⟨(blockIndex 72), (blockIndex 152), mark72, mark152, template342, [
       (EN.Certificate.SharedKeys.v32046, maskMove365), (EN.Certificate.SharedKeys.v32184,
       maskMove944)]⟩,
     ⟨(blockIndex 72), (blockIndex 153), mark72, mark153, template343, [
       (EN.Certificate.SharedKeys.v32072, maskMove377), (EN.Certificate.SharedKeys.v32245,
       maskMove952)]⟩,
     ⟨(blockIndex 72), (blockIndex 154), mark72, mark154, template343, [
       (EN.Certificate.SharedKeys.v32075, maskMove375), (EN.Certificate.SharedKeys.v32250,
       maskMove952)]⟩,
     ⟨(blockIndex 72), (blockIndex 155), mark72, mark155, template343, [
       (EN.Certificate.SharedKeys.v32061, maskMove377), (EN.Certificate.SharedKeys.v32253,
       maskMove952)]⟩,
     ⟨(blockIndex 72), (blockIndex 156), mark72, mark156, template343, [
       (EN.Certificate.SharedKeys.v32076, maskMove375), (EN.Certificate.SharedKeys.v32252,
       maskMove952)]⟩,
     ⟨(blockIndex 72), (blockIndex 157), mark72, mark157, template343, [
       (EN.Certificate.SharedKeys.v32061, maskMove375), (EN.Certificate.SharedKeys.v32215,
       maskMove952)]⟩,
     ⟨(blockIndex 72), (blockIndex 158), mark72, mark158, template343, [
       (EN.Certificate.SharedKeys.v32067, maskMove375), (EN.Certificate.SharedKeys.v32232,
       maskMove952)]⟩,
     ⟨(blockIndex 72), (blockIndex 159), mark72, mark159, template343, [
       (EN.Certificate.SharedKeys.v32072, maskMove375), (EN.Certificate.SharedKeys.v32239,
       maskMove952)]⟩,
     ⟨(blockIndex 72), (blockIndex 160), mark72, mark160, template344, [
       (EN.Certificate.SharedKeys.v32113, maskMove380), (EN.Certificate.SharedKeys.v32311,
       maskMove954)]⟩,
     ⟨(blockIndex 72), (blockIndex 161), mark72, mark161, template344, [
       (EN.Certificate.SharedKeys.v32117, maskMove380), (EN.Certificate.SharedKeys.v32316,
       maskMove954)]⟩,
     ⟨(blockIndex 72), (blockIndex 162), mark72, mark162, template344, [
       (EN.Certificate.SharedKeys.v32087, maskMove380), (EN.Certificate.SharedKeys.v32271,
       maskMove954)]⟩,
     ⟨(blockIndex 72), (blockIndex 163), mark72, mark163, template344, [
       (EN.Certificate.SharedKeys.v32119, maskMove380), (EN.Certificate.SharedKeys.v32319,
       maskMove954)]⟩,
     ⟨(blockIndex 72), (blockIndex 164), mark72, mark164, template344, [
       (EN.Certificate.SharedKeys.v32118, maskMove380), (EN.Certificate.SharedKeys.v32318,
       maskMove954)]⟩,
     ⟨(blockIndex 72), (blockIndex 165), mark72, mark165, template344, [
       (EN.Certificate.SharedKeys.v32095, maskMove380), (EN.Certificate.SharedKeys.v32281,
       maskMove954)]⟩,
     ⟨(blockIndex 72), (blockIndex 166), mark72, mark166, template344, [
       (EN.Certificate.SharedKeys.v32102, maskMove380), (EN.Certificate.SharedKeys.v32298,
       maskMove954)]⟩,
     ⟨(blockIndex 72), (blockIndex 167), mark72, mark167, template344, [
       (EN.Certificate.SharedKeys.v32108, maskMove380), (EN.Certificate.SharedKeys.v32305,
       maskMove954)]⟩,
     ⟨(blockIndex 72), (blockIndex 168), mark72, mark168, template345, [
       (EN.Certificate.SharedKeys.v27416, maskMove497), (EN.Certificate.SharedKeys.v31293,
       maskMove1068)]⟩] (by checked_rfl)

end Representatives8192

namespace Representatives8224


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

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
    [⟨(blockIndex 72), (blockIndex 169), mark72, mark169, template345, [
      (EN.Certificate.SharedKeys.v27415, maskMove497), (EN.Certificate.SharedKeys.v31292,
      maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 170), mark72, mark170, template345, [
       (EN.Certificate.SharedKeys.v27407, maskMove497), (EN.Certificate.SharedKeys.v31295,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 171), mark72, mark171, template345, [
       (EN.Certificate.SharedKeys.v27401, maskMove497), (EN.Certificate.SharedKeys.v31294,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 172), mark72, mark172, template345, [
       (EN.Certificate.SharedKeys.v27407, maskMove498), (EN.Certificate.SharedKeys.v31296,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 173), mark72, mark173, template345, [
       (EN.Certificate.SharedKeys.v27416, maskMove498), (EN.Certificate.SharedKeys.v31297,
       maskMove1068)]⟩,
     ⟨(blockIndex 72), (blockIndex 174), mark72, mark174, template346, [
       (EN.Certificate.SharedKeys.v28266, maskMove500), (EN.Certificate.SharedKeys.v31319,
       maskMove1074)]⟩,
     ⟨(blockIndex 72), (blockIndex 175), mark72, mark175, template346, [
       (EN.Certificate.SharedKeys.v28265, maskMove500), (EN.Certificate.SharedKeys.v31325,
       maskMove1074)]⟩,
     ⟨(blockIndex 72), (blockIndex 176), mark72, mark176, template346, [
       (EN.Certificate.SharedKeys.v28257, maskMove500), (EN.Certificate.SharedKeys.v31312,
       maskMove1074)]⟩,
     ⟨(blockIndex 72), (blockIndex 177), mark72, mark177, template346, [
       (EN.Certificate.SharedKeys.v28268, maskMove500), (EN.Certificate.SharedKeys.v31329,
       maskMove1074)]⟩,
     ⟨(blockIndex 72), (blockIndex 178), mark72, mark178, template346, [
       (EN.Certificate.SharedKeys.v28260, maskMove501), (EN.Certificate.SharedKeys.v31328,
       maskMove1074)]⟩,
     ⟨(blockIndex 72), (blockIndex 179), mark72, mark179, template346, [
       (EN.Certificate.SharedKeys.v28269, maskMove500), (EN.Certificate.SharedKeys.v31326,
       maskMove1074)]⟩,
     ⟨(blockIndex 72), (blockIndex 180), mark72, mark180, template346, [
       (EN.Certificate.SharedKeys.v28270, maskMove500), (EN.Certificate.SharedKeys.v31327,
       maskMove1074)]⟩,
     ⟨(blockIndex 72), (blockIndex 181), mark72, mark181, template347, [
       (EN.Certificate.SharedKeys.v27541, maskMove514), (EN.Certificate.SharedKeys.v31628,
       maskMove1081)]⟩,
     ⟨(blockIndex 72), (blockIndex 182), mark72, mark182, template347, [
       (EN.Certificate.SharedKeys.v27540, maskMove514), (EN.Certificate.SharedKeys.v31627,
       maskMove1081)]⟩,
     ⟨(blockIndex 72), (blockIndex 183), mark72, mark183, template347, [
       (EN.Certificate.SharedKeys.v27535, maskMove514), (EN.Certificate.SharedKeys.v31631,
       maskMove1081)]⟩,
     ⟨(blockIndex 72), (blockIndex 184), mark72, mark184, template347, [
       (EN.Certificate.SharedKeys.v27514, maskMove514), (EN.Certificate.SharedKeys.v31630,
       maskMove1081)]⟩,
     ⟨(blockIndex 72), (blockIndex 185), mark72, mark185, template347, [
       (EN.Certificate.SharedKeys.v27522, maskMove514), (EN.Certificate.SharedKeys.v31629,
       maskMove1081)]⟩,
     ⟨(blockIndex 72), (blockIndex 186), mark72, mark186, template347, [
       (EN.Certificate.SharedKeys.v27542, maskMove514), (EN.Certificate.SharedKeys.v31632,
       maskMove1081)]⟩,
     ⟨(blockIndex 72), (blockIndex 187), mark72, mark187, template347, [
       (EN.Certificate.SharedKeys.v27544, maskMove514), (EN.Certificate.SharedKeys.v31633,
       maskMove1081)]⟩,
     ⟨(blockIndex 72), (blockIndex 188), mark72, mark188, template348, [
       (EN.Certificate.SharedKeys.v28353, maskMove516), (EN.Certificate.SharedKeys.v31660,
       maskMove1087)]⟩,
     ⟨(blockIndex 72), (blockIndex 189), mark72, mark189, template348, [
       (EN.Certificate.SharedKeys.v28352, maskMove516), (EN.Certificate.SharedKeys.v31667,
       maskMove1087)]⟩,
     ⟨(blockIndex 72), (blockIndex 190), mark72, mark190, template348, [
       (EN.Certificate.SharedKeys.v28347, maskMove516), (EN.Certificate.SharedKeys.v31652,
       maskMove1087)]⟩,
     ⟨(blockIndex 72), (blockIndex 191), mark72, mark191, template348, [
       (EN.Certificate.SharedKeys.v28341, maskMove516), (EN.Certificate.SharedKeys.v31672,
       maskMove1087)]⟩,
     ⟨(blockIndex 72), (blockIndex 192), mark72, mark192, template348, [
       (EN.Certificate.SharedKeys.v28317, maskMove516), (EN.Certificate.SharedKeys.v31671,
       maskMove1087)]⟩,
     ⟨(blockIndex 72), (blockIndex 193), mark72, mark193, template348, [
       (EN.Certificate.SharedKeys.v28326, maskMove516), (EN.Certificate.SharedKeys.v31668,
       maskMove1087)]⟩,
     ⟨(blockIndex 72), (blockIndex 194), mark72, mark194, template348, [
       (EN.Certificate.SharedKeys.v28354, maskMove516), (EN.Certificate.SharedKeys.v31669,
       maskMove1087)]⟩,
     ⟨(blockIndex 72), (blockIndex 195), mark72, mark195, template348, [
       (EN.Certificate.SharedKeys.v28356, maskMove516), (EN.Certificate.SharedKeys.v31670,
       maskMove1087)]⟩,
     ⟨(blockIndex 72), (blockIndex 196), mark72, mark196, template349, [
       (EN.Certificate.SharedKeys.v32144, maskMove562), (EN.Certificate.SharedKeys.v32355,
       maskMove1121)]⟩,
     ⟨(blockIndex 72), (blockIndex 197), mark72, mark197, template349, [
       (EN.Certificate.SharedKeys.v32148, maskMove561), (EN.Certificate.SharedKeys.v32359,
       maskMove1121)]⟩,
     ⟨(blockIndex 72), (blockIndex 198), mark72, mark198, template349, [
       (EN.Certificate.SharedKeys.v32132, maskMove562), (EN.Certificate.SharedKeys.v32361,
       maskMove1121)]⟩,
     ⟨(blockIndex 72), (blockIndex 199), mark72, mark199, template349, [
       (EN.Certificate.SharedKeys.v32149, maskMove561), (EN.Certificate.SharedKeys.v32360,
       maskMove1121)]⟩,
     ⟨(blockIndex 72), (blockIndex 200), mark72, mark200, template349, [
       (EN.Certificate.SharedKeys.v32139, maskMove561), (EN.Certificate.SharedKeys.v32344,
       maskMove1121)]⟩] (by checked_rfl)

end Representatives8224

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8256


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 201), mark72, mark201, template349, [
      (EN.Certificate.SharedKeys.v32132, maskMove561), (EN.Certificate.SharedKeys.v32336,
      maskMove1121)]⟩,
     ⟨(blockIndex 72), (blockIndex 202), mark72, mark202, template349, [
       (EN.Certificate.SharedKeys.v32144, maskMove561), (EN.Certificate.SharedKeys.v32350,
       maskMove1121)]⟩,
     ⟨(blockIndex 72), (blockIndex 203), mark72, mark203, template350, [
       (EN.Certificate.SharedKeys.v32190, maskMove565), (EN.Certificate.SharedKeys.v32403,
       maskMove1124)]⟩,
     ⟨(blockIndex 72), (blockIndex 204), mark72, mark204, template350, [
       (EN.Certificate.SharedKeys.v32195, maskMove565), (EN.Certificate.SharedKeys.v32407,
       maskMove1124)]⟩,
     ⟨(blockIndex 72), (blockIndex 205), mark72, mark205, template350, [
       (EN.Certificate.SharedKeys.v32160, maskMove565), (EN.Certificate.SharedKeys.v32375,
       maskMove1124)]⟩,
     ⟨(blockIndex 72), (blockIndex 206), mark72, mark206, template350, [
       (EN.Certificate.SharedKeys.v32198, maskMove565), (EN.Certificate.SharedKeys.v32409,
       maskMove1124)]⟩,
     ⟨(blockIndex 72), (blockIndex 207), mark72, mark207, template350, [
       (EN.Certificate.SharedKeys.v32196, maskMove565), (EN.Certificate.SharedKeys.v32408,
       maskMove1124)]⟩,
     ⟨(blockIndex 72), (blockIndex 208), mark72, mark208, template350, [
       (EN.Certificate.SharedKeys.v32177, maskMove565), (EN.Certificate.SharedKeys.v32392,
       maskMove1124)]⟩,
     ⟨(blockIndex 72), (blockIndex 209), mark72, mark209, template350, [
       (EN.Certificate.SharedKeys.v32169, maskMove565), (EN.Certificate.SharedKeys.v32384,
       maskMove1124)]⟩,
     ⟨(blockIndex 72), (blockIndex 210), mark72, mark210, template350, [
       (EN.Certificate.SharedKeys.v32184, maskMove565), (EN.Certificate.SharedKeys.v32398,
       maskMove1124)]⟩,
     ⟨(blockIndex 72), (blockIndex 211), mark72, mark211, template351, [
       (EN.Certificate.SharedKeys.v32245, maskMove572), (EN.Certificate.SharedKeys.v32451,
       maskMove1134)]⟩,
     ⟨(blockIndex 72), (blockIndex 212), mark72, mark212, template351, [
       (EN.Certificate.SharedKeys.v32250, maskMove572), (EN.Certificate.SharedKeys.v32455,
       maskMove1134)]⟩,
     ⟨(blockIndex 72), (blockIndex 213), mark72, mark213, template351, [
       (EN.Certificate.SharedKeys.v32253, maskMove572), (EN.Certificate.SharedKeys.v32457,
       maskMove1134)]⟩,
     ⟨(blockIndex 72), (blockIndex 214), mark72, mark214, template351, [
       (EN.Certificate.SharedKeys.v32251, maskMove572), (EN.Certificate.SharedKeys.v32456,
       maskMove1134)]⟩,
     ⟨(blockIndex 72), (blockIndex 215), mark72, mark215, template351, [
       (EN.Certificate.SharedKeys.v32215, maskMove572), (EN.Certificate.SharedKeys.v32423,
       maskMove1134)]⟩,
     ⟨(blockIndex 72), (blockIndex 216), mark72, mark216, template351, [
       (EN.Certificate.SharedKeys.v32232, maskMove572), (EN.Certificate.SharedKeys.v32440,
       maskMove1134)]⟩,
     ⟨(blockIndex 72), (blockIndex 217), mark72, mark217, template351, [
       (EN.Certificate.SharedKeys.v32224, maskMove572), (EN.Certificate.SharedKeys.v32432,
       maskMove1134)]⟩,
     ⟨(blockIndex 72), (blockIndex 218), mark72, mark218, template351, [
       (EN.Certificate.SharedKeys.v32239, maskMove572), (EN.Certificate.SharedKeys.v32446,
       maskMove1134)]⟩,
     ⟨(blockIndex 72), (blockIndex 219), mark72, mark219, template352, [
       (EN.Certificate.SharedKeys.v32311, maskMove574), (EN.Certificate.SharedKeys.v32509,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 220), mark72, mark220, template352, [
       (EN.Certificate.SharedKeys.v32316, maskMove574), (EN.Certificate.SharedKeys.v32513,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 221), mark72, mark221, template352, [
       (EN.Certificate.SharedKeys.v32271, maskMove574), (EN.Certificate.SharedKeys.v32472,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 222), mark72, mark222, template352, [
       (EN.Certificate.SharedKeys.v32319, maskMove574), (EN.Certificate.SharedKeys.v32515,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 223), mark72, mark223, template352, [
       (EN.Certificate.SharedKeys.v32317, maskMove574), (EN.Certificate.SharedKeys.v32514,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 224), mark72, mark224, template352, [
       (EN.Certificate.SharedKeys.v32281, maskMove574), (EN.Certificate.SharedKeys.v32481,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 225), mark72, mark225, template352, [
       (EN.Certificate.SharedKeys.v32298, maskMove574), (EN.Certificate.SharedKeys.v32498,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 226), mark72, mark226, template352, [
       (EN.Certificate.SharedKeys.v32290, maskMove574), (EN.Certificate.SharedKeys.v32490,
       maskMove1137)]⟩,
     ⟨(blockIndex 72), (blockIndex 227), mark72, mark227, template352, [
       (EN.Certificate.SharedKeys.v32305, maskMove574), (EN.Certificate.SharedKeys.v32504,
       maskMove1137)]⟩,
     ⟨(blockIndex 73), (blockIndex 73), mark73, mark73, template333, [
       (EN.Certificate.SharedKeys.v19400, maskMove214), (EN.Certificate.SharedKeys.v23213,
       maskMove780)]⟩,
     ⟨(blockIndex 73), (blockIndex 74), mark73, mark74, template333, [
       (EN.Certificate.SharedKeys.v19393, maskMove214), (EN.Certificate.SharedKeys.v23210,
       maskMove780)]⟩,
     ⟨(blockIndex 73), (blockIndex 75), mark73, mark75, template333, [
       (EN.Certificate.SharedKeys.v19397, maskMove215), (EN.Certificate.SharedKeys.v23210,
       maskMove783)]⟩,
     ⟨(blockIndex 73), (blockIndex 76), mark73, mark76, template333, [
       (EN.Certificate.SharedKeys.v19401, maskMove215), (EN.Certificate.SharedKeys.v23214,
       maskMove781)]⟩,
     ⟨(blockIndex 73), (blockIndex 77), mark73, mark77, template334, [
       (EN.Certificate.SharedKeys.v19519, maskMove216), (EN.Certificate.SharedKeys.v23253,
       maskMove785)]⟩] (by checked_rfl)

end Representatives8256

namespace Representatives8288


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 78), mark73, mark78, template334, [
      (EN.Certificate.SharedKeys.v19526, maskMove216), (EN.Certificate.SharedKeys.v23259,
      maskMove785)]⟩,
     ⟨(blockIndex 73), (blockIndex 79), mark73, mark79, template334, [
       (EN.Certificate.SharedKeys.v19511, maskMove216), (EN.Certificate.SharedKeys.v23246,
       maskMove785)]⟩,
     ⟨(blockIndex 73), (blockIndex 80), mark73, mark80, template334, [
       (EN.Certificate.SharedKeys.v19544, maskMove216), (EN.Certificate.SharedKeys.v23273,
       maskMove785)]⟩,
     ⟨(blockIndex 73), (blockIndex 81), mark73, mark81, template334, [
       (EN.Certificate.SharedKeys.v19532, maskMove216), (EN.Certificate.SharedKeys.v23269,
       maskMove785)]⟩,
     ⟨(blockIndex 73), (blockIndex 82), mark73, mark82, template334, [
       (EN.Certificate.SharedKeys.v19537, maskMove216), (EN.Certificate.SharedKeys.v23264,
       maskMove785)]⟩,
     ⟨(blockIndex 73), (blockIndex 83), mark73, mark83, template334, [
       (EN.Certificate.SharedKeys.v19545, maskMove216), (EN.Certificate.SharedKeys.v23274,
       maskMove785)]⟩,
     ⟨(blockIndex 73), (blockIndex 84), mark73, mark84, template335, [
       (EN.Certificate.SharedKeys.v24697, maskMove225), (EN.Certificate.SharedKeys.v30400,
       maskMove793)]⟩,
     ⟨(blockIndex 73), (blockIndex 85), mark73, mark85, template335, [
       (EN.Certificate.SharedKeys.v24703, maskMove225), (EN.Certificate.SharedKeys.v30404,
       maskMove793)]⟩,
     ⟨(blockIndex 73), (blockIndex 86), mark73, mark86, template335, [
       (EN.Certificate.SharedKeys.v24701, maskMove225), (EN.Certificate.SharedKeys.v30413,
       maskMove793)]⟩,
     ⟨(blockIndex 73), (blockIndex 87), mark73, mark87, template335, [
       (EN.Certificate.SharedKeys.v24679, maskMove225), (EN.Certificate.SharedKeys.v30408,
       maskMove793)]⟩,
     ⟨(blockIndex 73), (blockIndex 88), mark73, mark88, template335, [
       (EN.Certificate.SharedKeys.v24702, maskMove225), (EN.Certificate.SharedKeys.v30414,
       maskMove793)]⟩,
     ⟨(blockIndex 73), (blockIndex 89), mark73, mark89, template335, [
       (EN.Certificate.SharedKeys.v24692, maskMove225), (EN.Certificate.SharedKeys.v30411,
       maskMove795)]⟩,
     ⟨(blockIndex 73), (blockIndex 90), mark73, mark90, template336, [
       (EN.Certificate.SharedKeys.v25844, maskMove228), (EN.Certificate.SharedKeys.v30430,
       maskMove798)]⟩,
     ⟨(blockIndex 73), (blockIndex 91), mark73, mark91, template336, [
       (EN.Certificate.SharedKeys.v25849, maskMove227), (EN.Certificate.SharedKeys.v30436,
       maskMove798)]⟩,
     ⟨(blockIndex 73), (blockIndex 92), mark73, mark92, template336, [
       (EN.Certificate.SharedKeys.v25842, maskMove227), (EN.Certificate.SharedKeys.v30423,
       maskMove798)]⟩,
     ⟨(blockIndex 73), (blockIndex 93), mark73, mark93, template336, [
       (EN.Certificate.SharedKeys.v25856, maskMove227), (EN.Certificate.SharedKeys.v30453,
       maskMove798)]⟩,
     ⟨(blockIndex 73), (blockIndex 94), mark73, mark94, template336, [
       (EN.Certificate.SharedKeys.v25853, maskMove227), (EN.Certificate.SharedKeys.v30451,
       maskMove798)]⟩,
     ⟨(blockIndex 73), (blockIndex 95), mark73, mark95, template336, [
       (EN.Certificate.SharedKeys.v25860, maskMove227), (EN.Certificate.SharedKeys.v30447,
       maskMove798)]⟩,
     ⟨(blockIndex 73), (blockIndex 96), mark73, mark96, template336, [
       (EN.Certificate.SharedKeys.v25858, maskMove227), (EN.Certificate.SharedKeys.v30443,
       maskMove798)]⟩,
     ⟨(blockIndex 73), (blockIndex 97), mark73, mark97, template337, [
       (EN.Certificate.SharedKeys.v26501, maskMove238), (EN.Certificate.SharedKeys.v30869,
       maskMove807)]⟩,
     ⟨(blockIndex 73), (blockIndex 98), mark73, mark98, template337, [
       (EN.Certificate.SharedKeys.v26509, maskMove238), (EN.Certificate.SharedKeys.v30874,
       maskMove807)]⟩,
     ⟨(blockIndex 73), (blockIndex 99), mark73, mark99, template337, [
       (EN.Certificate.SharedKeys.v26527, maskMove238), (EN.Certificate.SharedKeys.v30887,
       maskMove807)]⟩,
     ⟨(blockIndex 73), (blockIndex 100), mark73, mark100, template337, [
       (EN.Certificate.SharedKeys.v26516, maskMove238), (EN.Certificate.SharedKeys.v30882,
       maskMove807)]⟩,
     ⟨(blockIndex 73), (blockIndex 101), mark73, mark101, template337, [
       (EN.Certificate.SharedKeys.v26522, maskMove238), (EN.Certificate.SharedKeys.v30878,
       maskMove807)]⟩,
     ⟨(blockIndex 73), (blockIndex 102), mark73, mark102, template337, [
       (EN.Certificate.SharedKeys.v26531, maskMove238), (EN.Certificate.SharedKeys.v30888,
       maskMove807)]⟩,
     ⟨(blockIndex 73), (blockIndex 103), mark73, mark103, template337, [
       (EN.Certificate.SharedKeys.v26529, maskMove238), (EN.Certificate.SharedKeys.v30885,
       maskMove809)]⟩,
     ⟨(blockIndex 73), (blockIndex 104), mark73, mark104, template338, [
       (EN.Certificate.SharedKeys.v26732, maskMove241), (EN.Certificate.SharedKeys.v30906,
       maskMove812)]⟩,
     ⟨(blockIndex 73), (blockIndex 105), mark73, mark105, template338, [
       (EN.Certificate.SharedKeys.v26740, maskMove241), (EN.Certificate.SharedKeys.v30913,
       maskMove812)]⟩,
     ⟨(blockIndex 73), (blockIndex 106), mark73, mark106, template338, [
       (EN.Certificate.SharedKeys.v26723, maskMove241), (EN.Certificate.SharedKeys.v30898,
       maskMove812)]⟩,
     ⟨(blockIndex 73), (blockIndex 107), mark73, mark107, template338, [
       (EN.Certificate.SharedKeys.v26758, maskMove241), (EN.Certificate.SharedKeys.v30936,
       maskMove812)]⟩,
     ⟨(blockIndex 73), (blockIndex 108), mark73, mark108, template338, [
       (EN.Certificate.SharedKeys.v26747, maskMove241), (EN.Certificate.SharedKeys.v30934,
       maskMove812)]⟩,
     ⟨(blockIndex 73), (blockIndex 109), mark73, mark109, template338, [
       (EN.Certificate.SharedKeys.v26753, maskMove241), (EN.Certificate.SharedKeys.v30919,
       maskMove812)]⟩] (by checked_rfl)

end Representatives8288

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8320


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 110), mark73, mark110, template338, [
      (EN.Certificate.SharedKeys.v26762, maskMove241), (EN.Certificate.SharedKeys.v30930,
      maskMove812)]⟩,
     ⟨(blockIndex 73), (blockIndex 111), mark73, mark111, template338, [
       (EN.Certificate.SharedKeys.v26760, maskMove241), (EN.Certificate.SharedKeys.v30926,
       maskMove812)]⟩,
     ⟨(blockIndex 73), (blockIndex 121), mark73, mark121, template339, [
       (EN.Certificate.SharedKeys.v25133, maskMove335), (EN.Certificate.SharedKeys.v28273,
       maskMove918)]⟩,
     ⟨(blockIndex 73), (blockIndex 122), mark73, mark122, template339, [
       (EN.Certificate.SharedKeys.v25129, maskMove335), (EN.Certificate.SharedKeys.v28268,
       maskMove918)]⟩,
     ⟨(blockIndex 73), (blockIndex 123), mark73, mark123, template339, [
       (EN.Certificate.SharedKeys.v25129, maskMove336), (EN.Certificate.SharedKeys.v28261,
       maskMove918)]⟩,
     ⟨(blockIndex 73), (blockIndex 126), mark73, mark126, template339, [
       (EN.Certificate.SharedKeys.v25135, maskMove338), (EN.Certificate.SharedKeys.v28276,
       maskMove919)]⟩,
     ⟨(blockIndex 73), (blockIndex 133), mark73, mark133, template340, [
       (EN.Certificate.SharedKeys.v25174, maskMove348), (EN.Certificate.SharedKeys.v28342,
       maskMove926)]⟩,
     ⟨(blockIndex 73), (blockIndex 134), mark73, mark134, template340, [
       (EN.Certificate.SharedKeys.v25173, maskMove348), (EN.Certificate.SharedKeys.v28341,
       maskMove926)]⟩,
     ⟨(blockIndex 73), (blockIndex 135), mark73, mark135, template340, [
       (EN.Certificate.SharedKeys.v25172, maskMove348), (EN.Certificate.SharedKeys.v28340,
       maskMove926)]⟩,
     ⟨(blockIndex 73), (blockIndex 136), mark73, mark136, template340, [
       (EN.Certificate.SharedKeys.v25171, maskMove348), (EN.Certificate.SharedKeys.v28339,
       maskMove926)]⟩,
     ⟨(blockIndex 73), (blockIndex 137), mark73, mark137, template340, [
       (EN.Certificate.SharedKeys.v25158, maskMove348), (EN.Certificate.SharedKeys.v28332,
       maskMove926)]⟩,
     ⟨(blockIndex 73), (blockIndex 138), mark73, mark138, template340, [
       (EN.Certificate.SharedKeys.v25165, maskMove348), (EN.Certificate.SharedKeys.v28324,
       maskMove926)]⟩,
     ⟨(blockIndex 73), (blockIndex 139), mark73, mark139, template340, [
       (EN.Certificate.SharedKeys.v25176, maskMove348), (EN.Certificate.SharedKeys.v28345,
       maskMove926)]⟩,
     ⟨(blockIndex 73), (blockIndex 140), mark73, mark140, template341, [
       (EN.Certificate.SharedKeys.v23483, maskMove359), (EN.Certificate.SharedKeys.v32130,
       maskMove941)]⟩,
     ⟨(blockIndex 73), (blockIndex 141), mark73, mark141, template341, [
       (EN.Certificate.SharedKeys.v23484, maskMove359), (EN.Certificate.SharedKeys.v32132,
       maskMove941)]⟩,
     ⟨(blockIndex 73), (blockIndex 142), mark73, mark142, template341, [
       (EN.Certificate.SharedKeys.v23482, maskMove359), (EN.Certificate.SharedKeys.v32128,
       maskMove941)]⟩,
     ⟨(blockIndex 73), (blockIndex 143), mark73, mark143, template341, [
       (EN.Certificate.SharedKeys.v23485, maskMove359), (EN.Certificate.SharedKeys.v32136,
       maskMove941)]⟩,
     ⟨(blockIndex 73), (blockIndex 144), mark73, mark144, template341, [
       (EN.Certificate.SharedKeys.v23483, maskMove361), (EN.Certificate.SharedKeys.v32129,
       maskMove941)]⟩,
     ⟨(blockIndex 73), (blockIndex 145), mark73, mark145, template341, [
       (EN.Certificate.SharedKeys.v23484, maskMove361), (EN.Certificate.SharedKeys.v32131,
       maskMove941)]⟩,
     ⟨(blockIndex 73), (blockIndex 146), mark73, mark146, template342, [
       (EN.Certificate.SharedKeys.v32043, maskMove365), (EN.Certificate.SharedKeys.v32193,
       maskMove944)]⟩,
     ⟨(blockIndex 73), (blockIndex 147), mark73, mark147, template342, [
       (EN.Certificate.SharedKeys.v32048, maskMove365), (EN.Certificate.SharedKeys.v32198,
       maskMove944)]⟩,
     ⟨(blockIndex 73), (blockIndex 148), mark73, mark148, template342, [
       (EN.Certificate.SharedKeys.v32036, maskMove365), (EN.Certificate.SharedKeys.v32163,
       maskMove944)]⟩,
     ⟨(blockIndex 73), (blockIndex 149), mark73, mark149, template342, [
       (EN.Certificate.SharedKeys.v32054, maskMove365), (EN.Certificate.SharedKeys.v32207,
       maskMove944)]⟩,
     ⟨(blockIndex 73), (blockIndex 150), mark73, mark150, template342, [
       (EN.Certificate.SharedKeys.v32052, maskMove365), (EN.Certificate.SharedKeys.v32205,
       maskMove944)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), mark73, mark151, template342, [
       (EN.Certificate.SharedKeys.v32043, maskMove367), (EN.Certificate.SharedKeys.v32180,
       maskMove944)]⟩,
     ⟨(blockIndex 73), (blockIndex 152), mark73, mark152, template342, [
       (EN.Certificate.SharedKeys.v32048, maskMove367), (EN.Certificate.SharedKeys.v32187,
       maskMove944)]⟩,
     ⟨(blockIndex 73), (blockIndex 153), mark73, mark153, template343, [
       (EN.Certificate.SharedKeys.v32059, maskMove377), (EN.Certificate.SharedKeys.v32248,
       maskMove952)]⟩,
     ⟨(blockIndex 73), (blockIndex 154), mark73, mark154, template343, [
       (EN.Certificate.SharedKeys.v32061, maskMove377), (EN.Certificate.SharedKeys.v32253,
       maskMove952)]⟩,
     ⟨(blockIndex 73), (blockIndex 155), mark73, mark155, template343, [
       (EN.Certificate.SharedKeys.v32057, maskMove377), (EN.Certificate.SharedKeys.v32262,
       maskMove952)]⟩,
     ⟨(blockIndex 73), (blockIndex 156), mark73, mark156, template343, [
       (EN.Certificate.SharedKeys.v32062, maskMove377), (EN.Certificate.SharedKeys.v32260,
       maskMove952)]⟩,
     ⟨(blockIndex 73), (blockIndex 157), mark73, mark157, template343, [
       (EN.Certificate.SharedKeys.v32063, maskMove375), (EN.Certificate.SharedKeys.v32218,
       maskMove952)]⟩,
     ⟨(blockIndex 73), (blockIndex 158), mark73, mark158, template343, [
       (EN.Certificate.SharedKeys.v32058, maskMove377), (EN.Certificate.SharedKeys.v32235,
       maskMove952)]⟩] (by checked_rfl)

end Representatives8320

namespace Representatives8352


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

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
    [⟨(blockIndex 73), (blockIndex 159), mark73, mark159, template343, [
      (EN.Certificate.SharedKeys.v32060, maskMove377), (EN.Certificate.SharedKeys.v32242,
      maskMove952)]⟩,
     ⟨(blockIndex 73), (blockIndex 160), mark73, mark160, template344, [
       (EN.Certificate.SharedKeys.v32115, maskMove380), (EN.Certificate.SharedKeys.v32314,
       maskMove954)]⟩,
     ⟨(blockIndex 73), (blockIndex 161), mark73, mark161, template344, [
       (EN.Certificate.SharedKeys.v32119, maskMove380), (EN.Certificate.SharedKeys.v32319,
       maskMove954)]⟩,
     ⟨(blockIndex 73), (blockIndex 162), mark73, mark162, template344, [
       (EN.Certificate.SharedKeys.v32089, maskMove380), (EN.Certificate.SharedKeys.v32274,
       maskMove954)]⟩,
     ⟨(blockIndex 73), (blockIndex 163), mark73, mark163, template344, [
       (EN.Certificate.SharedKeys.v32125, maskMove380), (EN.Certificate.SharedKeys.v32328,
       maskMove954)]⟩,
     ⟨(blockIndex 73), (blockIndex 164), mark73, mark164, template344, [
       (EN.Certificate.SharedKeys.v32123, maskMove380), (EN.Certificate.SharedKeys.v32326,
       maskMove954)]⟩,
     ⟨(blockIndex 73), (blockIndex 165), mark73, mark165, template344, [
       (EN.Certificate.SharedKeys.v32097, maskMove380), (EN.Certificate.SharedKeys.v32284,
       maskMove954)]⟩,
     ⟨(blockIndex 73), (blockIndex 166), mark73, mark166, template344, [
       (EN.Certificate.SharedKeys.v32104, maskMove380), (EN.Certificate.SharedKeys.v32301,
       maskMove954)]⟩,
     ⟨(blockIndex 73), (blockIndex 167), mark73, mark167, template344, [
       (EN.Certificate.SharedKeys.v32110, maskMove380), (EN.Certificate.SharedKeys.v32308,
       maskMove954)]⟩,
     ⟨(blockIndex 73), (blockIndex 168), mark73, mark168, template345, [
       (EN.Certificate.SharedKeys.v27408, maskMove497), (EN.Certificate.SharedKeys.v31297,
       maskMove1070)]⟩,
     ⟨(blockIndex 73), (blockIndex 169), mark73, mark169, template345, [
       (EN.Certificate.SharedKeys.v27407, maskMove497), (EN.Certificate.SharedKeys.v31295,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 170), mark73, mark170, template345, [
       (EN.Certificate.SharedKeys.v27403, maskMove497), (EN.Certificate.SharedKeys.v31306,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 171), mark73, mark171, template345, [
       (EN.Certificate.SharedKeys.v27399, maskMove497), (EN.Certificate.SharedKeys.v31301,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 172), mark73, mark172, template345, [
       (EN.Certificate.SharedKeys.v27405, maskMove497), (EN.Certificate.SharedKeys.v31304,
       maskMove1070)]⟩,
     ⟨(blockIndex 73), (blockIndex 173), mark73, mark173, template345, [
       (EN.Certificate.SharedKeys.v27409, maskMove497), (EN.Certificate.SharedKeys.v31307,
       maskMove1068)]⟩,
     ⟨(blockIndex 73), (blockIndex 174), mark73, mark174, template346, [
       (EN.Certificate.SharedKeys.v28273, maskMove500), (EN.Certificate.SharedKeys.v31323,
       maskMove1074)]⟩,
     ⟨(blockIndex 73), (blockIndex 175), mark73, mark175, template346, [
       (EN.Certificate.SharedKeys.v28268, maskMove500), (EN.Certificate.SharedKeys.v31329,
       maskMove1074)]⟩,
     ⟨(blockIndex 73), (blockIndex 176), mark73, mark176, template346, [
       (EN.Certificate.SharedKeys.v28261, maskMove500), (EN.Certificate.SharedKeys.v31316,
       maskMove1074)]⟩,
     ⟨(blockIndex 73), (blockIndex 177), mark73, mark177, template346, [
       (EN.Certificate.SharedKeys.v28272, maskMove501), (EN.Certificate.SharedKeys.v31346,
       maskMove1074)]⟩,
     ⟨(blockIndex 73), (blockIndex 178), mark73, mark178, template346, [
       (EN.Certificate.SharedKeys.v28258, maskMove501), (EN.Certificate.SharedKeys.v31344,
       maskMove1074)]⟩,
     ⟨(blockIndex 73), (blockIndex 179), mark73, mark179, template346, [
       (EN.Certificate.SharedKeys.v28274, maskMove501), (EN.Certificate.SharedKeys.v31336,
       maskMove1074)]⟩,
     ⟨(blockIndex 73), (blockIndex 180), mark73, mark180, template346, [
       (EN.Certificate.SharedKeys.v28276, maskMove501), (EN.Certificate.SharedKeys.v31340,
       maskMove1074)]⟩,
     ⟨(blockIndex 73), (blockIndex 181), mark73, mark181, template347, [
       (EN.Certificate.SharedKeys.v27536, maskMove514), (EN.Certificate.SharedKeys.v31633,
       maskMove1083)]⟩,
     ⟨(blockIndex 73), (blockIndex 182), mark73, mark182, template347, [
       (EN.Certificate.SharedKeys.v27535, maskMove514), (EN.Certificate.SharedKeys.v31631,
       maskMove1081)]⟩,
     ⟨(blockIndex 73), (blockIndex 183), mark73, mark183, template347, [
       (EN.Certificate.SharedKeys.v27534, maskMove514), (EN.Certificate.SharedKeys.v31646,
       maskMove1081)]⟩,
     ⟨(blockIndex 73), (blockIndex 184), mark73, mark184, template347, [
       (EN.Certificate.SharedKeys.v27513, maskMove514), (EN.Certificate.SharedKeys.v31641,
       maskMove1081)]⟩,
     ⟨(blockIndex 73), (blockIndex 185), mark73, mark185, template347, [
       (EN.Certificate.SharedKeys.v27521, maskMove514), (EN.Certificate.SharedKeys.v31637,
       maskMove1081)]⟩,
     ⟨(blockIndex 73), (blockIndex 186), mark73, mark186, template347, [
       (EN.Certificate.SharedKeys.v27537, maskMove514), (EN.Certificate.SharedKeys.v31644,
       maskMove1083)]⟩,
     ⟨(blockIndex 73), (blockIndex 187), mark73, mark187, template347, [
       (EN.Certificate.SharedKeys.v27539, maskMove514), (EN.Certificate.SharedKeys.v31647,
       maskMove1081)]⟩,
     ⟨(blockIndex 73), (blockIndex 188), mark73, mark188, template348, [
       (EN.Certificate.SharedKeys.v28342, maskMove516), (EN.Certificate.SharedKeys.v31665,
       maskMove1087)]⟩,
     ⟨(blockIndex 73), (blockIndex 189), mark73, mark189, template348, [
       (EN.Certificate.SharedKeys.v28341, maskMove516), (EN.Certificate.SharedKeys.v31672,
       maskMove1087)]⟩,
     ⟨(blockIndex 73), (blockIndex 190), mark73, mark190, template348, [
       (EN.Certificate.SharedKeys.v28340, maskMove516), (EN.Certificate.SharedKeys.v31657,
       maskMove1087)]⟩] (by checked_rfl)

end Representatives8352

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8384


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 191), mark73, mark191, template348, [
      (EN.Certificate.SharedKeys.v28339, maskMove516), (EN.Certificate.SharedKeys.v31695,
      maskMove1087)]⟩,
     ⟨(blockIndex 73), (blockIndex 192), mark73, mark192, template348, [
       (EN.Certificate.SharedKeys.v28315, maskMove516), (EN.Certificate.SharedKeys.v31693,
       maskMove1087)]⟩,
     ⟨(blockIndex 73), (blockIndex 193), mark73, mark193, template348, [
       (EN.Certificate.SharedKeys.v28324, maskMove516), (EN.Certificate.SharedKeys.v31678,
       maskMove1087)]⟩,
     ⟨(blockIndex 73), (blockIndex 194), mark73, mark194, template348, [
       (EN.Certificate.SharedKeys.v28343, maskMove516), (EN.Certificate.SharedKeys.v31685,
       maskMove1087)]⟩,
     ⟨(blockIndex 73), (blockIndex 195), mark73, mark195, template348, [
       (EN.Certificate.SharedKeys.v28345, maskMove516), (EN.Certificate.SharedKeys.v31689,
       maskMove1087)]⟩,
     ⟨(blockIndex 73), (blockIndex 196), mark73, mark196, template349, [
       (EN.Certificate.SharedKeys.v32130, maskMove562), (EN.Certificate.SharedKeys.v32357,
       maskMove1121)]⟩,
     ⟨(blockIndex 73), (blockIndex 197), mark73, mark197, template349, [
       (EN.Certificate.SharedKeys.v32132, maskMove562), (EN.Certificate.SharedKeys.v32361,
       maskMove1121)]⟩,
     ⟨(blockIndex 73), (blockIndex 198), mark73, mark198, template349, [
       (EN.Certificate.SharedKeys.v32128, maskMove562), (EN.Certificate.SharedKeys.v32367,
       maskMove1121)]⟩,
     ⟨(blockIndex 73), (blockIndex 199), mark73, mark199, template349, [
       (EN.Certificate.SharedKeys.v32133, maskMove562), (EN.Certificate.SharedKeys.v32365,
       maskMove1121)]⟩,
     ⟨(blockIndex 73), (blockIndex 200), mark73, mark200, template349, [
       (EN.Certificate.SharedKeys.v32129, maskMove562), (EN.Certificate.SharedKeys.v32346,
       maskMove1121)]⟩,
     ⟨(blockIndex 73), (blockIndex 201), mark73, mark201, template349, [
       (EN.Certificate.SharedKeys.v32135, maskMove561), (EN.Certificate.SharedKeys.v32339,
       maskMove1121)]⟩,
     ⟨(blockIndex 73), (blockIndex 202), mark73, mark202, template349, [
       (EN.Certificate.SharedKeys.v32131, maskMove562), (EN.Certificate.SharedKeys.v32352,
       maskMove1121)]⟩,
     ⟨(blockIndex 73), (blockIndex 203), mark73, mark203, template350, [
       (EN.Certificate.SharedKeys.v32193, maskMove565), (EN.Certificate.SharedKeys.v32405,
       maskMove1124)]⟩,
     ⟨(blockIndex 73), (blockIndex 204), mark73, mark204, template350, [
       (EN.Certificate.SharedKeys.v32198, maskMove565), (EN.Certificate.SharedKeys.v32409,
       maskMove1124)]⟩,
     ⟨(blockIndex 73), (blockIndex 205), mark73, mark205, template350, [
       (EN.Certificate.SharedKeys.v32163, maskMove565), (EN.Certificate.SharedKeys.v32377,
       maskMove1124)]⟩,
     ⟨(blockIndex 73), (blockIndex 206), mark73, mark206, template350, [
       (EN.Certificate.SharedKeys.v32207, maskMove565), (EN.Certificate.SharedKeys.v32415,
       maskMove1124)]⟩,
     ⟨(blockIndex 73), (blockIndex 207), mark73, mark207, template350, [
       (EN.Certificate.SharedKeys.v32202, maskMove565), (EN.Certificate.SharedKeys.v32413,
       maskMove1124)]⟩,
     ⟨(blockIndex 73), (blockIndex 208), mark73, mark208, template350, [
       (EN.Certificate.SharedKeys.v32180, maskMove565), (EN.Certificate.SharedKeys.v32394,
       maskMove1124)]⟩,
     ⟨(blockIndex 73), (blockIndex 209), mark73, mark209, template350, [
       (EN.Certificate.SharedKeys.v32172, maskMove565), (EN.Certificate.SharedKeys.v32387,
       maskMove1124)]⟩,
     ⟨(blockIndex 73), (blockIndex 210), mark73, mark210, template350, [
       (EN.Certificate.SharedKeys.v32187, maskMove565), (EN.Certificate.SharedKeys.v32400,
       maskMove1124)]⟩,
     ⟨(blockIndex 73), (blockIndex 211), mark73, mark211, template351, [
       (EN.Certificate.SharedKeys.v32248, maskMove572), (EN.Certificate.SharedKeys.v32453,
       maskMove1134)]⟩,
     ⟨(blockIndex 73), (blockIndex 212), mark73, mark212, template351, [
       (EN.Certificate.SharedKeys.v32253, maskMove572), (EN.Certificate.SharedKeys.v32457,
       maskMove1134)]⟩,
     ⟨(blockIndex 73), (blockIndex 213), mark73, mark213, template351, [
       (EN.Certificate.SharedKeys.v32262, maskMove572), (EN.Certificate.SharedKeys.v32463,
       maskMove1134)]⟩,
     ⟨(blockIndex 73), (blockIndex 214), mark73, mark214, template351, [
       (EN.Certificate.SharedKeys.v32257, maskMove572), (EN.Certificate.SharedKeys.v32461,
       maskMove1134)]⟩,
     ⟨(blockIndex 73), (blockIndex 215), mark73, mark215, template351, [
       (EN.Certificate.SharedKeys.v32218, maskMove572), (EN.Certificate.SharedKeys.v32425,
       maskMove1134)]⟩,
     ⟨(blockIndex 73), (blockIndex 216), mark73, mark216, template351, [
       (EN.Certificate.SharedKeys.v32235, maskMove572), (EN.Certificate.SharedKeys.v32442,
       maskMove1134)]⟩,
     ⟨(blockIndex 73), (blockIndex 217), mark73, mark217, template351, [
       (EN.Certificate.SharedKeys.v32227, maskMove572), (EN.Certificate.SharedKeys.v32435,
       maskMove1134)]⟩,
     ⟨(blockIndex 73), (blockIndex 218), mark73, mark218, template351, [
       (EN.Certificate.SharedKeys.v32242, maskMove572), (EN.Certificate.SharedKeys.v32448,
       maskMove1134)]⟩,
     ⟨(blockIndex 73), (blockIndex 219), mark73, mark219, template352, [
       (EN.Certificate.SharedKeys.v32314, maskMove574), (EN.Certificate.SharedKeys.v32511,
       maskMove1137)]⟩,
     ⟨(blockIndex 73), (blockIndex 220), mark73, mark220, template352, [
       (EN.Certificate.SharedKeys.v32319, maskMove574), (EN.Certificate.SharedKeys.v32515,
       maskMove1137)]⟩,
     ⟨(blockIndex 73), (blockIndex 221), mark73, mark221, template352, [
       (EN.Certificate.SharedKeys.v32274, maskMove574), (EN.Certificate.SharedKeys.v32474,
       maskMove1137)]⟩,
     ⟨(blockIndex 73), (blockIndex 222), mark73, mark222, template352, [
       (EN.Certificate.SharedKeys.v32328, maskMove574), (EN.Certificate.SharedKeys.v32521,
       maskMove1137)]⟩] (by checked_rfl)

end Representatives8384

namespace Representatives8416


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 223), mark73, mark223, template352, [
      (EN.Certificate.SharedKeys.v32323, maskMove574), (EN.Certificate.SharedKeys.v32519,
      maskMove1137)]⟩,
     ⟨(blockIndex 73), (blockIndex 224), mark73, mark224, template352, [
       (EN.Certificate.SharedKeys.v32284, maskMove574), (EN.Certificate.SharedKeys.v32483,
       maskMove1137)]⟩,
     ⟨(blockIndex 73), (blockIndex 225), mark73, mark225, template352, [
       (EN.Certificate.SharedKeys.v32301, maskMove574), (EN.Certificate.SharedKeys.v32500,
       maskMove1137)]⟩,
     ⟨(blockIndex 73), (blockIndex 226), mark73, mark226, template352, [
       (EN.Certificate.SharedKeys.v32293, maskMove574), (EN.Certificate.SharedKeys.v32493,
       maskMove1137)]⟩,
     ⟨(blockIndex 73), (blockIndex 227), mark73, mark227, template352, [
       (EN.Certificate.SharedKeys.v32308, maskMove574), (EN.Certificate.SharedKeys.v32506,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), mark74, mark74, template333, [
       (EN.Certificate.SharedKeys.v19391, maskMove214), (EN.Certificate.SharedKeys.v23208,
       maskMove780)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), mark74, mark75, template333, [
       (EN.Certificate.SharedKeys.v19392, maskMove215), (EN.Certificate.SharedKeys.v23209,
       maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), mark74, mark76, template333, [
       (EN.Certificate.SharedKeys.v19394, maskMove215), (EN.Certificate.SharedKeys.v23211,
       maskMove781)]⟩,
     ⟨(blockIndex 74), (blockIndex 77), mark74, mark77, template334, [
       (EN.Certificate.SharedKeys.v19516, maskMove216), (EN.Certificate.SharedKeys.v23252,
       maskMove785)]⟩,
     ⟨(blockIndex 74), (blockIndex 78), mark74, mark78, template334, [
       (EN.Certificate.SharedKeys.v19523, maskMove216), (EN.Certificate.SharedKeys.v23258,
       maskMove785)]⟩,
     ⟨(blockIndex 74), (blockIndex 79), mark74, mark79, template334, [
       (EN.Certificate.SharedKeys.v19508, maskMove216), (EN.Certificate.SharedKeys.v23245,
       maskMove785)]⟩,
     ⟨(blockIndex 74), (blockIndex 80), mark74, mark80, template334, [
       (EN.Certificate.SharedKeys.v19532, maskMove216), (EN.Certificate.SharedKeys.v23269,
       maskMove785)]⟩,
     ⟨(blockIndex 74), (blockIndex 81), mark74, mark81, template334, [
       (EN.Certificate.SharedKeys.v19529, maskMove216), (EN.Certificate.SharedKeys.v23267,
       maskMove785)]⟩,
     ⟨(blockIndex 74), (blockIndex 82), mark74, mark82, template334, [
       (EN.Certificate.SharedKeys.v19530, maskMove216), (EN.Certificate.SharedKeys.v23263,
       maskMove785)]⟩,
     ⟨(blockIndex 74), (blockIndex 83), mark74, mark83, template334, [
       (EN.Certificate.SharedKeys.v19533, maskMove216), (EN.Certificate.SharedKeys.v23270,
       maskMove785)]⟩,
     ⟨(blockIndex 74), (blockIndex 84), mark74, mark84, template335, [
       (EN.Certificate.SharedKeys.v24678, maskMove225), (EN.Certificate.SharedKeys.v30399,
       maskMove793)]⟩,
     ⟨(blockIndex 74), (blockIndex 85), mark74, mark85, template335, [
       (EN.Certificate.SharedKeys.v24681, maskMove225), (EN.Certificate.SharedKeys.v30403,
       maskMove793)]⟩,
     ⟨(blockIndex 74), (blockIndex 86), mark74, mark86, template335, [
       (EN.Certificate.SharedKeys.v24679, maskMove225), (EN.Certificate.SharedKeys.v30408,
       maskMove793)]⟩,
     ⟨(blockIndex 74), (blockIndex 87), mark74, mark87, template335, [
       (EN.Certificate.SharedKeys.v24675, maskMove225), (EN.Certificate.SharedKeys.v30406,
       maskMove793)]⟩,
     ⟨(blockIndex 74), (blockIndex 88), mark74, mark88, template335, [
       (EN.Certificate.SharedKeys.v24680, maskMove225), (EN.Certificate.SharedKeys.v30411,
       maskMove793)]⟩,
     ⟨(blockIndex 74), (blockIndex 89), mark74, mark89, template335, [
       (EN.Certificate.SharedKeys.v24677, maskMove225), (EN.Certificate.SharedKeys.v30409,
       maskMove793)]⟩,
     ⟨(blockIndex 74), (blockIndex 90), mark74, mark90, template336, [
       (EN.Certificate.SharedKeys.v25841, maskMove228), (EN.Certificate.SharedKeys.v30429,
       maskMove798)]⟩,
     ⟨(blockIndex 74), (blockIndex 91), mark74, mark91, template336, [
       (EN.Certificate.SharedKeys.v25848, maskMove227), (EN.Certificate.SharedKeys.v30435,
       maskMove798)]⟩,
     ⟨(blockIndex 74), (blockIndex 92), mark74, mark92, template336, [
       (EN.Certificate.SharedKeys.v25841, maskMove227), (EN.Certificate.SharedKeys.v30422,
       maskMove798)]⟩,
     ⟨(blockIndex 74), (blockIndex 93), mark74, mark93, template336, [
       (EN.Certificate.SharedKeys.v25853, maskMove227), (EN.Certificate.SharedKeys.v30451,
       maskMove798)]⟩,
     ⟨(blockIndex 74), (blockIndex 94), mark74, mark94, template336, [
       (EN.Certificate.SharedKeys.v25852, maskMove227), (EN.Certificate.SharedKeys.v30449,
       maskMove798)]⟩,
     ⟨(blockIndex 74), (blockIndex 95), mark74, mark95, template336, [
       (EN.Certificate.SharedKeys.v25855, maskMove227), (EN.Certificate.SharedKeys.v30446,
       maskMove798)]⟩,
     ⟨(blockIndex 74), (blockIndex 96), mark74, mark96, template336, [
       (EN.Certificate.SharedKeys.v25853, maskMove228), (EN.Certificate.SharedKeys.v30441,
       maskMove798)]⟩,
     ⟨(blockIndex 74), (blockIndex 97), mark74, mark97, template337, [
       (EN.Certificate.SharedKeys.v26499, maskMove238), (EN.Certificate.SharedKeys.v30868,
       maskMove807)]⟩,
     ⟨(blockIndex 74), (blockIndex 98), mark74, mark98, template337, [
       (EN.Certificate.SharedKeys.v26507, maskMove238), (EN.Certificate.SharedKeys.v30873,
       maskMove807)]⟩,
     ⟨(blockIndex 74), (blockIndex 99), mark74, mark99, template337, [
       (EN.Certificate.SharedKeys.v26516, maskMove238), (EN.Certificate.SharedKeys.v30882,
       maskMove807)]⟩,
     ⟨(blockIndex 74), (blockIndex 100), mark74, mark100, template337, [
       (EN.Certificate.SharedKeys.v26514, maskMove238), (EN.Certificate.SharedKeys.v30880,
       maskMove807)]⟩] (by checked_rfl)

end Representatives8416

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8448


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 101), mark74, mark101, template337, [
      (EN.Certificate.SharedKeys.v26515, maskMove238), (EN.Certificate.SharedKeys.v30877,
      maskMove807)]⟩,
     ⟨(blockIndex 74), (blockIndex 102), mark74, mark102, template337, [
       (EN.Certificate.SharedKeys.v26520, maskMove238), (EN.Certificate.SharedKeys.v30885,
       maskMove807)]⟩,
     ⟨(blockIndex 74), (blockIndex 103), mark74, mark103, template337, [
       (EN.Certificate.SharedKeys.v26518, maskMove238), (EN.Certificate.SharedKeys.v30883,
       maskMove807)]⟩,
     ⟨(blockIndex 74), (blockIndex 104), mark74, mark104, template338, [
       (EN.Certificate.SharedKeys.v26730, maskMove241), (EN.Certificate.SharedKeys.v30905,
       maskMove812)]⟩,
     ⟨(blockIndex 74), (blockIndex 105), mark74, mark105, template338, [
       (EN.Certificate.SharedKeys.v26738, maskMove241), (EN.Certificate.SharedKeys.v30912,
       maskMove812)]⟩,
     ⟨(blockIndex 74), (blockIndex 106), mark74, mark106, template338, [
       (EN.Certificate.SharedKeys.v26721, maskMove241), (EN.Certificate.SharedKeys.v30897,
       maskMove812)]⟩,
     ⟨(blockIndex 74), (blockIndex 107), mark74, mark107, template338, [
       (EN.Certificate.SharedKeys.v26747, maskMove241), (EN.Certificate.SharedKeys.v30934,
       maskMove812)]⟩,
     ⟨(blockIndex 74), (blockIndex 108), mark74, mark108, template338, [
       (EN.Certificate.SharedKeys.v26745, maskMove241), (EN.Certificate.SharedKeys.v30932,
       maskMove812)]⟩,
     ⟨(blockIndex 74), (blockIndex 109), mark74, mark109, template338, [
       (EN.Certificate.SharedKeys.v26746, maskMove241), (EN.Certificate.SharedKeys.v30918,
       maskMove812)]⟩,
     ⟨(blockIndex 74), (blockIndex 110), mark74, mark110, template338, [
       (EN.Certificate.SharedKeys.v26751, maskMove241), (EN.Certificate.SharedKeys.v30929,
       maskMove812)]⟩,
     ⟨(blockIndex 74), (blockIndex 111), mark74, mark111, template338, [
       (EN.Certificate.SharedKeys.v26749, maskMove241), (EN.Certificate.SharedKeys.v30924,
       maskMove812)]⟩,
     ⟨(blockIndex 74), (blockIndex 122), mark74, mark122, template339, [
       (EN.Certificate.SharedKeys.v25128, maskMove335), (EN.Certificate.SharedKeys.v28267,
       maskMove918)]⟩,
     ⟨(blockIndex 74), (blockIndex 123), mark74, mark123, template339, [
       (EN.Certificate.SharedKeys.v25128, maskMove336), (EN.Certificate.SharedKeys.v28260,
       maskMove918)]⟩,
     ⟨(blockIndex 74), (blockIndex 126), mark74, mark126, template339, [
       (EN.Certificate.SharedKeys.v25131, maskMove338), (EN.Certificate.SharedKeys.v28271,
       maskMove919)]⟩,
     ⟨(blockIndex 74), (blockIndex 133), mark74, mark133, template340, [
       (EN.Certificate.SharedKeys.v25161, maskMove348), (EN.Certificate.SharedKeys.v28335,
       maskMove926)]⟩,
     ⟨(blockIndex 74), (blockIndex 134), mark74, mark134, template340, [
       (EN.Certificate.SharedKeys.v25160, maskMove348), (EN.Certificate.SharedKeys.v28334,
       maskMove926)]⟩,
     ⟨(blockIndex 74), (blockIndex 135), mark74, mark135, template340, [
       (EN.Certificate.SharedKeys.v25159, maskMove348), (EN.Certificate.SharedKeys.v28333,
       maskMove926)]⟩,
     ⟨(blockIndex 74), (blockIndex 136), mark74, mark136, template340, [
       (EN.Certificate.SharedKeys.v25158, maskMove348), (EN.Certificate.SharedKeys.v28332,
       maskMove926)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), mark74, mark137, template340, [
       (EN.Certificate.SharedKeys.v25155, maskMove348), (EN.Certificate.SharedKeys.v28331,
       maskMove926)]⟩,
     ⟨(blockIndex 74), (blockIndex 138), mark74, mark138, template340, [
       (EN.Certificate.SharedKeys.v25156, maskMove348), (EN.Certificate.SharedKeys.v28323,
       maskMove926)]⟩,
     ⟨(blockIndex 74), (blockIndex 139), mark74, mark139, template340, [
       (EN.Certificate.SharedKeys.v25163, maskMove348), (EN.Certificate.SharedKeys.v28338,
       maskMove926)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), mark74, mark140, template341, [
       (EN.Certificate.SharedKeys.v23491, maskMove359), (EN.Certificate.SharedKeys.v32147,
       maskMove941)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), mark74, mark141, template341, [
       (EN.Certificate.SharedKeys.v23495, maskMove359), (EN.Certificate.SharedKeys.v32150,
       maskMove940)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), mark74, mark142, template341, [
       (EN.Certificate.SharedKeys.v23485, maskMove359), (EN.Certificate.SharedKeys.v32136,
       maskMove941)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), mark74, mark143, template341, [
       (EN.Certificate.SharedKeys.v23497, maskMove359), (EN.Certificate.SharedKeys.v32153,
       maskMove940)]⟩,
     ⟨(blockIndex 74), (blockIndex 144), mark74, mark144, template341, [
       (EN.Certificate.SharedKeys.v23491, maskMove361), (EN.Certificate.SharedKeys.v32141,
       maskMove940)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), mark74, mark145, template341, [
       (EN.Certificate.SharedKeys.v23495, maskMove361), (EN.Certificate.SharedKeys.v32146,
       maskMove940)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), mark74, mark146, template342, [
       (EN.Certificate.SharedKeys.v32042, maskMove365), (EN.Certificate.SharedKeys.v32192,
       maskMove944)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), mark74, mark147, template342, [
       (EN.Certificate.SharedKeys.v32047, maskMove365), (EN.Certificate.SharedKeys.v32197,
       maskMove944)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), mark74, mark148, template342, [
       (EN.Certificate.SharedKeys.v32035, maskMove365), (EN.Certificate.SharedKeys.v32162,
       maskMove944)]⟩,
     ⟨(blockIndex 74), (blockIndex 149), mark74, mark149, template342, [
       (EN.Certificate.SharedKeys.v32052, maskMove365), (EN.Certificate.SharedKeys.v32205,
       maskMove944)]⟩,
     ⟨(blockIndex 74), (blockIndex 150), mark74, mark150, template342, [
       (EN.Certificate.SharedKeys.v32050, maskMove365), (EN.Certificate.SharedKeys.v32204,
       maskMove944)]⟩] (by checked_rfl)

end Representatives8448

namespace Representatives8480


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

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
    [⟨(blockIndex 74), (blockIndex 151), mark74, mark151, template342, [
      (EN.Certificate.SharedKeys.v32042, maskMove367), (EN.Certificate.SharedKeys.v32179,
      maskMove944)]⟩,
     ⟨(blockIndex 74), (blockIndex 152), mark74, mark152, template342, [
       (EN.Certificate.SharedKeys.v32047, maskMove367), (EN.Certificate.SharedKeys.v32186,
       maskMove944)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), mark74, mark153, template343, [
       (EN.Certificate.SharedKeys.v32073, maskMove377), (EN.Certificate.SharedKeys.v32247,
       maskMove952)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), mark74, mark154, template343, [
       (EN.Certificate.SharedKeys.v32076, maskMove375), (EN.Certificate.SharedKeys.v32252,
       maskMove952)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), mark74, mark155, template343, [
       (EN.Certificate.SharedKeys.v32062, maskMove377), (EN.Certificate.SharedKeys.v32260,
       maskMove952)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), mark74, mark156, template343, [
       (EN.Certificate.SharedKeys.v32078, maskMove375), (EN.Certificate.SharedKeys.v32259,
       maskMove952)]⟩,
     ⟨(blockIndex 74), (blockIndex 157), mark74, mark157, template343, [
       (EN.Certificate.SharedKeys.v32062, maskMove375), (EN.Certificate.SharedKeys.v32217,
       maskMove952)]⟩,
     ⟨(blockIndex 74), (blockIndex 158), mark74, mark158, template343, [
       (EN.Certificate.SharedKeys.v32068, maskMove375), (EN.Certificate.SharedKeys.v32234,
       maskMove952)]⟩,
     ⟨(blockIndex 74), (blockIndex 159), mark74, mark159, template343, [
       (EN.Certificate.SharedKeys.v32073, maskMove375), (EN.Certificate.SharedKeys.v32241,
       maskMove952)]⟩,
     ⟨(blockIndex 74), (blockIndex 160), mark74, mark160, template344, [
       (EN.Certificate.SharedKeys.v32114, maskMove380), (EN.Certificate.SharedKeys.v32313,
       maskMove954)]⟩,
     ⟨(blockIndex 74), (blockIndex 161), mark74, mark161, template344, [
       (EN.Certificate.SharedKeys.v32118, maskMove380), (EN.Certificate.SharedKeys.v32318,
       maskMove954)]⟩,
     ⟨(blockIndex 74), (blockIndex 162), mark74, mark162, template344, [
       (EN.Certificate.SharedKeys.v32088, maskMove380), (EN.Certificate.SharedKeys.v32273,
       maskMove954)]⟩,
     ⟨(blockIndex 74), (blockIndex 163), mark74, mark163, template344, [
       (EN.Certificate.SharedKeys.v32123, maskMove380), (EN.Certificate.SharedKeys.v32326,
       maskMove954)]⟩,
     ⟨(blockIndex 74), (blockIndex 164), mark74, mark164, template344, [
       (EN.Certificate.SharedKeys.v32121, maskMove380), (EN.Certificate.SharedKeys.v32325,
       maskMove954)]⟩,
     ⟨(blockIndex 74), (blockIndex 165), mark74, mark165, template344, [
       (EN.Certificate.SharedKeys.v32096, maskMove380), (EN.Certificate.SharedKeys.v32283,
       maskMove954)]⟩,
     ⟨(blockIndex 74), (blockIndex 166), mark74, mark166, template344, [
       (EN.Certificate.SharedKeys.v32103, maskMove380), (EN.Certificate.SharedKeys.v32300,
       maskMove954)]⟩,
     ⟨(blockIndex 74), (blockIndex 167), mark74, mark167, template344, [
       (EN.Certificate.SharedKeys.v32109, maskMove380), (EN.Certificate.SharedKeys.v32307,
       maskMove954)]⟩,
     ⟨(blockIndex 74), (blockIndex 168), mark74, mark168, template345, [
       (EN.Certificate.SharedKeys.v27402, maskMove497), (EN.Certificate.SharedKeys.v31296,
       maskMove1070)]⟩,
     ⟨(blockIndex 74), (blockIndex 169), mark74, mark169, template345, [
       (EN.Certificate.SharedKeys.v27401, maskMove497), (EN.Certificate.SharedKeys.v31294,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 170), mark74, mark170, template345, [
       (EN.Certificate.SharedKeys.v27399, maskMove497), (EN.Certificate.SharedKeys.v31301,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 171), mark74, mark171, template345, [
       (EN.Certificate.SharedKeys.v27398, maskMove497), (EN.Certificate.SharedKeys.v31299,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 172), mark74, mark172, template345, [
       (EN.Certificate.SharedKeys.v27399, maskMove498), (EN.Certificate.SharedKeys.v31302,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 173), mark74, mark173, template345, [
       (EN.Certificate.SharedKeys.v27402, maskMove498), (EN.Certificate.SharedKeys.v31304,
       maskMove1068)]⟩,
     ⟨(blockIndex 74), (blockIndex 174), mark74, mark174, template346, [
       (EN.Certificate.SharedKeys.v28261, maskMove501), (EN.Certificate.SharedKeys.v31322,
       maskMove1074)]⟩,
     ⟨(blockIndex 74), (blockIndex 175), mark74, mark175, template346, [
       (EN.Certificate.SharedKeys.v28260, maskMove501), (EN.Certificate.SharedKeys.v31328,
       maskMove1074)]⟩,
     ⟨(blockIndex 74), (blockIndex 176), mark74, mark176, template346, [
       (EN.Certificate.SharedKeys.v28259, maskMove500), (EN.Certificate.SharedKeys.v31315,
       maskMove1074)]⟩,
     ⟨(blockIndex 74), (blockIndex 177), mark74, mark177, template346, [
       (EN.Certificate.SharedKeys.v28258, maskMove501), (EN.Certificate.SharedKeys.v31344,
       maskMove1074)]⟩,
     ⟨(blockIndex 74), (blockIndex 178), mark74, mark178, template346, [
       (EN.Certificate.SharedKeys.v28256, maskMove501), (EN.Certificate.SharedKeys.v31342,
       maskMove1074)]⟩,
     ⟨(blockIndex 74), (blockIndex 179), mark74, mark179, template346, [
       (EN.Certificate.SharedKeys.v28262, maskMove501), (EN.Certificate.SharedKeys.v31334,
       maskMove1074)]⟩,
     ⟨(blockIndex 74), (blockIndex 180), mark74, mark180, template346, [
       (EN.Certificate.SharedKeys.v28264, maskMove501), (EN.Certificate.SharedKeys.v31339,
       maskMove1074)]⟩,
     ⟨(blockIndex 74), (blockIndex 181), mark74, mark181, template347, [
       (EN.Certificate.SharedKeys.v27515, maskMove514), (EN.Certificate.SharedKeys.v31632,
       maskMove1083)]⟩,
     ⟨(blockIndex 74), (blockIndex 182), mark74, mark182, template347, [
       (EN.Certificate.SharedKeys.v27514, maskMove514), (EN.Certificate.SharedKeys.v31630,
       maskMove1081)]⟩] (by checked_rfl)

end Representatives8480

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8512


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 183), mark74, mark183, template347, [
      (EN.Certificate.SharedKeys.v27513, maskMove514), (EN.Certificate.SharedKeys.v31641,
      maskMove1081)]⟩,
     ⟨(blockIndex 74), (blockIndex 184), mark74, mark184, template347, [
       (EN.Certificate.SharedKeys.v27510, maskMove514), (EN.Certificate.SharedKeys.v31639,
       maskMove1081)]⟩,
     ⟨(blockIndex 74), (blockIndex 185), mark74, mark185, template347, [
       (EN.Certificate.SharedKeys.v27511, maskMove514), (EN.Certificate.SharedKeys.v31636,
       maskMove1081)]⟩,
     ⟨(blockIndex 74), (blockIndex 186), mark74, mark186, template347, [
       (EN.Certificate.SharedKeys.v27516, maskMove514), (EN.Certificate.SharedKeys.v31642,
       maskMove1081)]⟩,
     ⟨(blockIndex 74), (blockIndex 187), mark74, mark187, template347, [
       (EN.Certificate.SharedKeys.v27518, maskMove514), (EN.Certificate.SharedKeys.v31644,
       maskMove1081)]⟩,
     ⟨(blockIndex 74), (blockIndex 188), mark74, mark188, template348, [
       (EN.Certificate.SharedKeys.v28318, maskMove516), (EN.Certificate.SharedKeys.v31664,
       maskMove1087)]⟩,
     ⟨(blockIndex 74), (blockIndex 189), mark74, mark189, template348, [
       (EN.Certificate.SharedKeys.v28317, maskMove516), (EN.Certificate.SharedKeys.v31671,
       maskMove1087)]⟩,
     ⟨(blockIndex 74), (blockIndex 190), mark74, mark190, template348, [
       (EN.Certificate.SharedKeys.v28316, maskMove516), (EN.Certificate.SharedKeys.v31656,
       maskMove1087)]⟩,
     ⟨(blockIndex 74), (blockIndex 191), mark74, mark191, template348, [
       (EN.Certificate.SharedKeys.v28315, maskMove516), (EN.Certificate.SharedKeys.v31693,
       maskMove1087)]⟩,
     ⟨(blockIndex 74), (blockIndex 192), mark74, mark192, template348, [
       (EN.Certificate.SharedKeys.v28312, maskMove516), (EN.Certificate.SharedKeys.v31691,
       maskMove1087)]⟩,
     ⟨(blockIndex 74), (blockIndex 193), mark74, mark193, template348, [
       (EN.Certificate.SharedKeys.v28313, maskMove516), (EN.Certificate.SharedKeys.v31677,
       maskMove1087)]⟩,
     ⟨(blockIndex 74), (blockIndex 194), mark74, mark194, template348, [
       (EN.Certificate.SharedKeys.v28319, maskMove516), (EN.Certificate.SharedKeys.v31683,
       maskMove1087)]⟩,
     ⟨(blockIndex 74), (blockIndex 195), mark74, mark195, template348, [
       (EN.Certificate.SharedKeys.v28321, maskMove516), (EN.Certificate.SharedKeys.v31688,
       maskMove1087)]⟩,
     ⟨(blockIndex 74), (blockIndex 196), mark74, mark196, template349, [
       (EN.Certificate.SharedKeys.v32145, maskMove562), (EN.Certificate.SharedKeys.v32356,
       maskMove1121)]⟩,
     ⟨(blockIndex 74), (blockIndex 197), mark74, mark197, template349, [
       (EN.Certificate.SharedKeys.v32149, maskMove561), (EN.Certificate.SharedKeys.v32360,
       maskMove1121)]⟩,
     ⟨(blockIndex 74), (blockIndex 198), mark74, mark198, template349, [
       (EN.Certificate.SharedKeys.v32133, maskMove562), (EN.Certificate.SharedKeys.v32365,
       maskMove1121)]⟩,
     ⟨(blockIndex 74), (blockIndex 199), mark74, mark199, template349, [
       (EN.Certificate.SharedKeys.v32151, maskMove561), (EN.Certificate.SharedKeys.v32363,
       maskMove1121)]⟩,
     ⟨(blockIndex 74), (blockIndex 200), mark74, mark200, template349, [
       (EN.Certificate.SharedKeys.v32140, maskMove561), (EN.Certificate.SharedKeys.v32345,
       maskMove1121)]⟩,
     ⟨(blockIndex 74), (blockIndex 201), mark74, mark201, template349, [
       (EN.Certificate.SharedKeys.v32133, maskMove561), (EN.Certificate.SharedKeys.v32337,
       maskMove1121)]⟩,
     ⟨(blockIndex 74), (blockIndex 202), mark74, mark202, template349, [
       (EN.Certificate.SharedKeys.v32145, maskMove561), (EN.Certificate.SharedKeys.v32351,
       maskMove1121)]⟩,
     ⟨(blockIndex 74), (blockIndex 203), mark74, mark203, template350, [
       (EN.Certificate.SharedKeys.v32191, maskMove565), (EN.Certificate.SharedKeys.v32404,
       maskMove1124)]⟩,
     ⟨(blockIndex 74), (blockIndex 204), mark74, mark204, template350, [
       (EN.Certificate.SharedKeys.v32196, maskMove565), (EN.Certificate.SharedKeys.v32408,
       maskMove1124)]⟩,
     ⟨(blockIndex 74), (blockIndex 205), mark74, mark205, template350, [
       (EN.Certificate.SharedKeys.v32161, maskMove565), (EN.Certificate.SharedKeys.v32376,
       maskMove1124)]⟩,
     ⟨(blockIndex 74), (blockIndex 206), mark74, mark206, template350, [
       (EN.Certificate.SharedKeys.v32202, maskMove565), (EN.Certificate.SharedKeys.v32413,
       maskMove1124)]⟩,
     ⟨(blockIndex 74), (blockIndex 207), mark74, mark207, template350, [
       (EN.Certificate.SharedKeys.v32200, maskMove565), (EN.Certificate.SharedKeys.v32411,
       maskMove1124)]⟩,
     ⟨(blockIndex 74), (blockIndex 208), mark74, mark208, template350, [
       (EN.Certificate.SharedKeys.v32178, maskMove565), (EN.Certificate.SharedKeys.v32393,
       maskMove1124)]⟩,
     ⟨(blockIndex 74), (blockIndex 209), mark74, mark209, template350, [
       (EN.Certificate.SharedKeys.v32170, maskMove565), (EN.Certificate.SharedKeys.v32385,
       maskMove1124)]⟩,
     ⟨(blockIndex 74), (blockIndex 210), mark74, mark210, template350, [
       (EN.Certificate.SharedKeys.v32185, maskMove565), (EN.Certificate.SharedKeys.v32399,
       maskMove1124)]⟩,
     ⟨(blockIndex 74), (blockIndex 211), mark74, mark211, template351, [
       (EN.Certificate.SharedKeys.v32246, maskMove572), (EN.Certificate.SharedKeys.v32452,
       maskMove1134)]⟩,
     ⟨(blockIndex 74), (blockIndex 212), mark74, mark212, template351, [
       (EN.Certificate.SharedKeys.v32251, maskMove572), (EN.Certificate.SharedKeys.v32456,
       maskMove1134)]⟩,
     ⟨(blockIndex 74), (blockIndex 213), mark74, mark213, template351, [
       (EN.Certificate.SharedKeys.v32257, maskMove572), (EN.Certificate.SharedKeys.v32461,
       maskMove1134)]⟩,
     ⟨(blockIndex 74), (blockIndex 214), mark74, mark214, template351, [
       (EN.Certificate.SharedKeys.v32255, maskMove572), (EN.Certificate.SharedKeys.v32459,
       maskMove1134)]⟩] (by checked_rfl)

end Representatives8512

namespace Representatives8544


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 215), mark74, mark215, template351, [
      (EN.Certificate.SharedKeys.v32216, maskMove572), (EN.Certificate.SharedKeys.v32424,
      maskMove1134)]⟩,
     ⟨(blockIndex 74), (blockIndex 216), mark74, mark216, template351, [
       (EN.Certificate.SharedKeys.v32233, maskMove572), (EN.Certificate.SharedKeys.v32441,
       maskMove1134)]⟩,
     ⟨(blockIndex 74), (blockIndex 217), mark74, mark217, template351, [
       (EN.Certificate.SharedKeys.v32225, maskMove572), (EN.Certificate.SharedKeys.v32433,
       maskMove1134)]⟩,
     ⟨(blockIndex 74), (blockIndex 218), mark74, mark218, template351, [
       (EN.Certificate.SharedKeys.v32240, maskMove572), (EN.Certificate.SharedKeys.v32447,
       maskMove1134)]⟩,
     ⟨(blockIndex 74), (blockIndex 219), mark74, mark219, template352, [
       (EN.Certificate.SharedKeys.v32312, maskMove574), (EN.Certificate.SharedKeys.v32510,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 220), mark74, mark220, template352, [
       (EN.Certificate.SharedKeys.v32317, maskMove574), (EN.Certificate.SharedKeys.v32514,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 221), mark74, mark221, template352, [
       (EN.Certificate.SharedKeys.v32272, maskMove574), (EN.Certificate.SharedKeys.v32473,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 222), mark74, mark222, template352, [
       (EN.Certificate.SharedKeys.v32323, maskMove574), (EN.Certificate.SharedKeys.v32519,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 223), mark74, mark223, template352, [
       (EN.Certificate.SharedKeys.v32321, maskMove574), (EN.Certificate.SharedKeys.v32517,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 224), mark74, mark224, template352, [
       (EN.Certificate.SharedKeys.v32282, maskMove574), (EN.Certificate.SharedKeys.v32482,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 225), mark74, mark225, template352, [
       (EN.Certificate.SharedKeys.v32299, maskMove574), (EN.Certificate.SharedKeys.v32499,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 226), mark74, mark226, template352, [
       (EN.Certificate.SharedKeys.v32291, maskMove574), (EN.Certificate.SharedKeys.v32491,
       maskMove1137)]⟩,
     ⟨(blockIndex 74), (blockIndex 227), mark74, mark227, template352, [
       (EN.Certificate.SharedKeys.v32306, maskMove574), (EN.Certificate.SharedKeys.v32505,
       maskMove1137)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), mark75, mark75, template333, [
       (EN.Certificate.SharedKeys.v19396, maskMove214), (EN.Certificate.SharedKeys.v23209,
       maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 76), mark75, mark76, template333, [
       (EN.Certificate.SharedKeys.v19399, maskMove214), (EN.Certificate.SharedKeys.v23212,
       maskMove782)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), mark75, mark77, template334, [
       (EN.Certificate.SharedKeys.v19518, maskMove216), (EN.Certificate.SharedKeys.v23252,
       maskMove786)]⟩,
     ⟨(blockIndex 75), (blockIndex 78), mark75, mark78, template334, [
       (EN.Certificate.SharedKeys.v19525, maskMove216), (EN.Certificate.SharedKeys.v23258,
       maskMove786)]⟩,
     ⟨(blockIndex 75), (blockIndex 79), mark75, mark79, template334, [
       (EN.Certificate.SharedKeys.v19510, maskMove216), (EN.Certificate.SharedKeys.v23245,
       maskMove786)]⟩,
     ⟨(blockIndex 75), (blockIndex 80), mark75, mark80, template334, [
       (EN.Certificate.SharedKeys.v19541, maskMove216), (EN.Certificate.SharedKeys.v23269,
       maskMove786)]⟩,
     ⟨(blockIndex 75), (blockIndex 81), mark75, mark81, template334, [
       (EN.Certificate.SharedKeys.v19531, maskMove216), (EN.Certificate.SharedKeys.v23268,
       maskMove785)]⟩,
     ⟨(blockIndex 75), (blockIndex 82), mark75, mark82, template334, [
       (EN.Certificate.SharedKeys.v19536, maskMove216), (EN.Certificate.SharedKeys.v23263,
       maskMove786)]⟩,
     ⟨(blockIndex 75), (blockIndex 83), mark75, mark83, template334, [
       (EN.Certificate.SharedKeys.v19542, maskMove216), (EN.Certificate.SharedKeys.v23271,
       maskMove786)]⟩,
     ⟨(blockIndex 75), (blockIndex 84), mark75, mark84, template335, [
       (EN.Certificate.SharedKeys.v24700, maskMove225), (EN.Certificate.SharedKeys.v30399,
       maskMove794)]⟩,
     ⟨(blockIndex 75), (blockIndex 85), mark75, mark85, template335, [
       (EN.Certificate.SharedKeys.v24709, maskMove225), (EN.Certificate.SharedKeys.v30403,
       maskMove794)]⟩,
     ⟨(blockIndex 75), (blockIndex 86), mark75, mark86, template335, [
       (EN.Certificate.SharedKeys.v24704, maskMove225), (EN.Certificate.SharedKeys.v30408,
       maskMove794)]⟩,
     ⟨(blockIndex 75), (blockIndex 87), mark75, mark87, template335, [
       (EN.Certificate.SharedKeys.v24682, maskMove225), (EN.Certificate.SharedKeys.v30407,
       maskMove793)]⟩,
     ⟨(blockIndex 75), (blockIndex 88), mark75, mark88, template335, [
       (EN.Certificate.SharedKeys.v24707, maskMove225), (EN.Certificate.SharedKeys.v30411,
       maskMove794)]⟩,
     ⟨(blockIndex 75), (blockIndex 89), mark75, mark89, template335, [
       (EN.Certificate.SharedKeys.v24695, maskMove225), (EN.Certificate.SharedKeys.v30410,
       maskMove794)]⟩,
     ⟨(blockIndex 75), (blockIndex 90), mark75, mark90, template336, [
       (EN.Certificate.SharedKeys.v25845, maskMove228), (EN.Certificate.SharedKeys.v30429,
       maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 91), mark75, mark91, template336, [
       (EN.Certificate.SharedKeys.v25850, maskMove227), (EN.Certificate.SharedKeys.v30435,
       maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 92), mark75, mark92, template336, [
       (EN.Certificate.SharedKeys.v25843, maskMove227), (EN.Certificate.SharedKeys.v30422,
       maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 93), mark75, mark93, template336, [
       (EN.Certificate.SharedKeys.v25857, maskMove227), (EN.Certificate.SharedKeys.v30451,
       maskMove799)]⟩] (by checked_rfl)

end Representatives8544

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8576


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 94), mark75, mark94, template336, [
      (EN.Certificate.SharedKeys.v25854, maskMove227), (EN.Certificate.SharedKeys.v30450,
      maskMove798)]⟩,
     ⟨(blockIndex 75), (blockIndex 95), mark75, mark95, template336, [
       (EN.Certificate.SharedKeys.v25863, maskMove227), (EN.Certificate.SharedKeys.v30446,
       maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 96), mark75, mark96, template336, [
       (EN.Certificate.SharedKeys.v25859, maskMove228), (EN.Certificate.SharedKeys.v30442,
       maskMove798)]⟩,
     ⟨(blockIndex 75), (blockIndex 97), mark75, mark97, template337, [
       (EN.Certificate.SharedKeys.v26502, maskMove238), (EN.Certificate.SharedKeys.v30868,
       maskMove808)]⟩,
     ⟨(blockIndex 75), (blockIndex 98), mark75, mark98, template337, [
       (EN.Certificate.SharedKeys.v26510, maskMove238), (EN.Certificate.SharedKeys.v30873,
       maskMove808)]⟩,
     ⟨(blockIndex 75), (blockIndex 99), mark75, mark99, template337, [
       (EN.Certificate.SharedKeys.v26528, maskMove238), (EN.Certificate.SharedKeys.v30882,
       maskMove808)]⟩,
     ⟨(blockIndex 75), (blockIndex 100), mark75, mark100, template337, [
       (EN.Certificate.SharedKeys.v26517, maskMove238), (EN.Certificate.SharedKeys.v30881,
       maskMove807)]⟩,
     ⟨(blockIndex 75), (blockIndex 101), mark75, mark101, template337, [
       (EN.Certificate.SharedKeys.v26523, maskMove238), (EN.Certificate.SharedKeys.v30877,
       maskMove808)]⟩,
     ⟨(blockIndex 75), (blockIndex 102), mark75, mark102, template337, [
       (EN.Certificate.SharedKeys.v26535, maskMove238), (EN.Certificate.SharedKeys.v30885,
       maskMove808)]⟩,
     ⟨(blockIndex 75), (blockIndex 103), mark75, mark103, template337, [
       (EN.Certificate.SharedKeys.v26533, maskMove238), (EN.Certificate.SharedKeys.v30884,
       maskMove808)]⟩,
     ⟨(blockIndex 75), (blockIndex 104), mark75, mark104, template338, [
       (EN.Certificate.SharedKeys.v26733, maskMove241), (EN.Certificate.SharedKeys.v30905,
       maskMove813)]⟩,
     ⟨(blockIndex 75), (blockIndex 105), mark75, mark105, template338, [
       (EN.Certificate.SharedKeys.v26741, maskMove241), (EN.Certificate.SharedKeys.v30912,
       maskMove813)]⟩,
     ⟨(blockIndex 75), (blockIndex 106), mark75, mark106, template338, [
       (EN.Certificate.SharedKeys.v26724, maskMove241), (EN.Certificate.SharedKeys.v30897,
       maskMove813)]⟩,
     ⟨(blockIndex 75), (blockIndex 107), mark75, mark107, template338, [
       (EN.Certificate.SharedKeys.v26759, maskMove241), (EN.Certificate.SharedKeys.v30934,
       maskMove813)]⟩,
     ⟨(blockIndex 75), (blockIndex 108), mark75, mark108, template338, [
       (EN.Certificate.SharedKeys.v26748, maskMove241), (EN.Certificate.SharedKeys.v30933,
       maskMove812)]⟩,
     ⟨(blockIndex 75), (blockIndex 109), mark75, mark109, template338, [
       (EN.Certificate.SharedKeys.v26754, maskMove241), (EN.Certificate.SharedKeys.v30918,
       maskMove813)]⟩,
     ⟨(blockIndex 75), (blockIndex 110), mark75, mark110, template338, [
       (EN.Certificate.SharedKeys.v26766, maskMove241), (EN.Certificate.SharedKeys.v30929,
       maskMove813)]⟩,
     ⟨(blockIndex 75), (blockIndex 111), mark75, mark111, template338, [
       (EN.Certificate.SharedKeys.v26764, maskMove241), (EN.Certificate.SharedKeys.v30925,
       maskMove812)]⟩,
     ⟨(blockIndex 75), (blockIndex 123), mark75, mark123, template339, [
       (EN.Certificate.SharedKeys.v25128, maskMove337), (EN.Certificate.SharedKeys.v28259,
       maskMove918)]⟩,
     ⟨(blockIndex 75), (blockIndex 126), mark75, mark126, template339, [
       (EN.Certificate.SharedKeys.v25131, maskMove339), (EN.Certificate.SharedKeys.v28264,
       maskMove919)]⟩,
     ⟨(blockIndex 75), (blockIndex 133), mark75, mark133, template340, [
       (EN.Certificate.SharedKeys.v25161, maskMove349), (EN.Certificate.SharedKeys.v28318,
       maskMove926)]⟩,
     ⟨(blockIndex 75), (blockIndex 134), mark75, mark134, template340, [
       (EN.Certificate.SharedKeys.v25160, maskMove349), (EN.Certificate.SharedKeys.v28317,
       maskMove926)]⟩,
     ⟨(blockIndex 75), (blockIndex 135), mark75, mark135, template340, [
       (EN.Certificate.SharedKeys.v25159, maskMove349), (EN.Certificate.SharedKeys.v28316,
       maskMove926)]⟩,
     ⟨(blockIndex 75), (blockIndex 136), mark75, mark136, template340, [
       (EN.Certificate.SharedKeys.v25158, maskMove349), (EN.Certificate.SharedKeys.v28315,
       maskMove926)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), mark75, mark137, template340, [
       (EN.Certificate.SharedKeys.v25157, maskMove348), (EN.Certificate.SharedKeys.v28314,
       maskMove926)]⟩,
     ⟨(blockIndex 75), (blockIndex 138), mark75, mark138, template340, [
       (EN.Certificate.SharedKeys.v25156, maskMove349), (EN.Certificate.SharedKeys.v28313,
       maskMove926)]⟩,
     ⟨(blockIndex 75), (blockIndex 139), mark75, mark139, template340, [
       (EN.Certificate.SharedKeys.v25163, maskMove349), (EN.Certificate.SharedKeys.v28321,
       maskMove926)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), mark75, mark140, template341, [
       (EN.Certificate.SharedKeys.v23491, maskMove360), (EN.Certificate.SharedKeys.v32145,
       maskMove941)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), mark75, mark141, template341, [
       (EN.Certificate.SharedKeys.v23495, maskMove360), (EN.Certificate.SharedKeys.v32149,
       maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), mark75, mark142, template341, [
       (EN.Certificate.SharedKeys.v23485, maskMove360), (EN.Certificate.SharedKeys.v32133,
       maskMove941)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), mark75, mark143, template341, [
       (EN.Certificate.SharedKeys.v23498, maskMove359), (EN.Certificate.SharedKeys.v32152,
       maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), mark75, mark144, template341, [
       (EN.Certificate.SharedKeys.v23491, maskMove362), (EN.Certificate.SharedKeys.v32140,
       maskMove940)]⟩] (by checked_rfl)

end Representatives8576

namespace Representatives8608


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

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
    [⟨(blockIndex 75), (blockIndex 145), mark75, mark145, template341, [
      (EN.Certificate.SharedKeys.v23495, maskMove362), (EN.Certificate.SharedKeys.v32145,
      maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), mark75, mark146, template342, [
       (EN.Certificate.SharedKeys.v32042, maskMove366), (EN.Certificate.SharedKeys.v32191,
       maskMove944)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), mark75, mark147, template342, [
       (EN.Certificate.SharedKeys.v32047, maskMove366), (EN.Certificate.SharedKeys.v32196,
       maskMove944)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), mark75, mark148, template342, [
       (EN.Certificate.SharedKeys.v32035, maskMove366), (EN.Certificate.SharedKeys.v32161,
       maskMove944)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), mark75, mark149, template342, [
       (EN.Certificate.SharedKeys.v32052, maskMove366), (EN.Certificate.SharedKeys.v32202,
       maskMove944)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), mark75, mark150, template342, [
       (EN.Certificate.SharedKeys.v32051, maskMove365), (EN.Certificate.SharedKeys.v32201,
       maskMove944)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), mark75, mark151, template342, [
       (EN.Certificate.SharedKeys.v32042, maskMove368), (EN.Certificate.SharedKeys.v32178,
       maskMove944)]⟩,
     ⟨(blockIndex 75), (blockIndex 152), mark75, mark152, template342, [
       (EN.Certificate.SharedKeys.v32047, maskMove368), (EN.Certificate.SharedKeys.v32185,
       maskMove944)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), mark75, mark153, template343, [
       (EN.Certificate.SharedKeys.v32073, maskMove378), (EN.Certificate.SharedKeys.v32246,
       maskMove952)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), mark75, mark154, template343, [
       (EN.Certificate.SharedKeys.v32076, maskMove376), (EN.Certificate.SharedKeys.v32251,
       maskMove952)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), mark75, mark155, template343, [
       (EN.Certificate.SharedKeys.v32062, maskMove378), (EN.Certificate.SharedKeys.v32257,
       maskMove952)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), mark75, mark156, template343, [
       (EN.Certificate.SharedKeys.v32079, maskMove375), (EN.Certificate.SharedKeys.v32256,
       maskMove952)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), mark75, mark157, template343, [
       (EN.Certificate.SharedKeys.v32062, maskMove376), (EN.Certificate.SharedKeys.v32216,
       maskMove952)]⟩,
     ⟨(blockIndex 75), (blockIndex 158), mark75, mark158, template343, [
       (EN.Certificate.SharedKeys.v32068, maskMove376), (EN.Certificate.SharedKeys.v32233,
       maskMove952)]⟩,
     ⟨(blockIndex 75), (blockIndex 159), mark75, mark159, template343, [
       (EN.Certificate.SharedKeys.v32073, maskMove376), (EN.Certificate.SharedKeys.v32240,
       maskMove952)]⟩,
     ⟨(blockIndex 75), (blockIndex 160), mark75, mark160, template344, [
       (EN.Certificate.SharedKeys.v32114, maskMove381), (EN.Certificate.SharedKeys.v32312,
       maskMove954)]⟩,
     ⟨(blockIndex 75), (blockIndex 161), mark75, mark161, template344, [
       (EN.Certificate.SharedKeys.v32118, maskMove381), (EN.Certificate.SharedKeys.v32317,
       maskMove954)]⟩,
     ⟨(blockIndex 75), (blockIndex 162), mark75, mark162, template344, [
       (EN.Certificate.SharedKeys.v32088, maskMove381), (EN.Certificate.SharedKeys.v32272,
       maskMove954)]⟩,
     ⟨(blockIndex 75), (blockIndex 163), mark75, mark163, template344, [
       (EN.Certificate.SharedKeys.v32123, maskMove381), (EN.Certificate.SharedKeys.v32323,
       maskMove954)]⟩,
     ⟨(blockIndex 75), (blockIndex 164), mark75, mark164, template344, [
       (EN.Certificate.SharedKeys.v32122, maskMove380), (EN.Certificate.SharedKeys.v32322,
       maskMove954)]⟩,
     ⟨(blockIndex 75), (blockIndex 165), mark75, mark165, template344, [
       (EN.Certificate.SharedKeys.v32096, maskMove381), (EN.Certificate.SharedKeys.v32282,
       maskMove954)]⟩,
     ⟨(blockIndex 75), (blockIndex 166), mark75, mark166, template344, [
       (EN.Certificate.SharedKeys.v32103, maskMove381), (EN.Certificate.SharedKeys.v32299,
       maskMove954)]⟩,
     ⟨(blockIndex 75), (blockIndex 167), mark75, mark167, template344, [
       (EN.Certificate.SharedKeys.v32109, maskMove381), (EN.Certificate.SharedKeys.v32306,
       maskMove954)]⟩,
     ⟨(blockIndex 75), (blockIndex 168), mark75, mark168, template345, [
       (EN.Certificate.SharedKeys.v27413, maskMove497), (EN.Certificate.SharedKeys.v31296,
       maskMove1071)]⟩,
     ⟨(blockIndex 75), (blockIndex 169), mark75, mark169, template345, [
       (EN.Certificate.SharedKeys.v27412, maskMove497), (EN.Certificate.SharedKeys.v31294,
       maskMove1069)]⟩,
     ⟨(blockIndex 75), (blockIndex 170), mark75, mark170, template345, [
       (EN.Certificate.SharedKeys.v27404, maskMove497), (EN.Certificate.SharedKeys.v31301,
       maskMove1069)]⟩,
     ⟨(blockIndex 75), (blockIndex 171), mark75, mark171, template345, [
       (EN.Certificate.SharedKeys.v27400, maskMove497), (EN.Certificate.SharedKeys.v31300,
       maskMove1068)]⟩,
     ⟨(blockIndex 75), (blockIndex 172), mark75, mark172, template345, [
       (EN.Certificate.SharedKeys.v27406, maskMove498), (EN.Certificate.SharedKeys.v31303,
       maskMove1069)]⟩,
     ⟨(blockIndex 75), (blockIndex 173), mark75, mark173, template345, [
       (EN.Certificate.SharedKeys.v27414, maskMove497), (EN.Certificate.SharedKeys.v31304,
       maskMove1069)]⟩,
     ⟨(blockIndex 75), (blockIndex 174), mark75, mark174, template346, [
       (EN.Certificate.SharedKeys.v28268, maskMove501), (EN.Certificate.SharedKeys.v31322,
       maskMove1075)]⟩,
     ⟨(blockIndex 75), (blockIndex 175), mark75, mark175, template346, [
       (EN.Certificate.SharedKeys.v28267, maskMove500), (EN.Certificate.SharedKeys.v31328,
       maskMove1075)]⟩,
     ⟨(blockIndex 75), (blockIndex 176), mark75, mark176, template346, [
       (EN.Certificate.SharedKeys.v28260, maskMove500), (EN.Certificate.SharedKeys.v31315,
       maskMove1075)]⟩] (by checked_rfl)

end Representatives8608

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8640


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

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
    [⟨(blockIndex 75), (blockIndex 177), mark75, mark177, template346, [
      (EN.Certificate.SharedKeys.v28266, maskMove501), (EN.Certificate.SharedKeys.v31344,
      maskMove1075)]⟩,
     ⟨(blockIndex 75), (blockIndex 178), mark75, mark178, template346, [
       (EN.Certificate.SharedKeys.v28257, maskMove501), (EN.Certificate.SharedKeys.v31343,
       maskMove1074)]⟩,
     ⟨(blockIndex 75), (blockIndex 179), mark75, mark179, template346, [
       (EN.Certificate.SharedKeys.v28269, maskMove501), (EN.Certificate.SharedKeys.v31335,
       maskMove1074)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), mark75, mark180, template346, [
       (EN.Certificate.SharedKeys.v28271, maskMove501), (EN.Certificate.SharedKeys.v31339,
       maskMove1075)]⟩,
     ⟨(blockIndex 75), (blockIndex 181), mark75, mark181, template347, [
       (EN.Certificate.SharedKeys.v27530, maskMove514), (EN.Certificate.SharedKeys.v31632,
       maskMove1084)]⟩,
     ⟨(blockIndex 75), (blockIndex 182), mark75, mark182, template347, [
       (EN.Certificate.SharedKeys.v27529, maskMove514), (EN.Certificate.SharedKeys.v31630,
       maskMove1082)]⟩,
     ⟨(blockIndex 75), (blockIndex 183), mark75, mark183, template347, [
       (EN.Certificate.SharedKeys.v27528, maskMove514), (EN.Certificate.SharedKeys.v31641,
       maskMove1082)]⟩,
     ⟨(blockIndex 75), (blockIndex 184), mark75, mark184, template347, [
       (EN.Certificate.SharedKeys.v27512, maskMove514), (EN.Certificate.SharedKeys.v31640,
       maskMove1081)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), mark75, mark185, template347, [
       (EN.Certificate.SharedKeys.v27520, maskMove514), (EN.Certificate.SharedKeys.v31636,
       maskMove1082)]⟩,
     ⟨(blockIndex 75), (blockIndex 186), mark75, mark186, template347, [
       (EN.Certificate.SharedKeys.v27531, maskMove514), (EN.Certificate.SharedKeys.v31643,
       maskMove1082)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), mark75, mark187, template347, [
       (EN.Certificate.SharedKeys.v27533, maskMove514), (EN.Certificate.SharedKeys.v31644,
       maskMove1082)]⟩,
     ⟨(blockIndex 75), (blockIndex 188), mark75, mark188, template348, [
       (EN.Certificate.SharedKeys.v28335, maskMove516), (EN.Certificate.SharedKeys.v31664,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 189), mark75, mark189, template348, [
       (EN.Certificate.SharedKeys.v28334, maskMove516), (EN.Certificate.SharedKeys.v31671,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 190), mark75, mark190, template348, [
       (EN.Certificate.SharedKeys.v28333, maskMove516), (EN.Certificate.SharedKeys.v31656,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 191), mark75, mark191, template348, [
       (EN.Certificate.SharedKeys.v28332, maskMove516), (EN.Certificate.SharedKeys.v31693,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 192), mark75, mark192, template348, [
       (EN.Certificate.SharedKeys.v28314, maskMove516), (EN.Certificate.SharedKeys.v31692,
       maskMove1087)]⟩,
     ⟨(blockIndex 75), (blockIndex 193), mark75, mark193, template348, [
       (EN.Certificate.SharedKeys.v28323, maskMove516), (EN.Certificate.SharedKeys.v31677,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 194), mark75, mark194, template348, [
       (EN.Certificate.SharedKeys.v28336, maskMove516), (EN.Certificate.SharedKeys.v31684,
       maskMove1087)]⟩,
     ⟨(blockIndex 75), (blockIndex 195), mark75, mark195, template348, [
       (EN.Certificate.SharedKeys.v28338, maskMove516), (EN.Certificate.SharedKeys.v31688,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 196), mark75, mark196, template349, [
       (EN.Certificate.SharedKeys.v32147, maskMove562), (EN.Certificate.SharedKeys.v32356,
       maskMove1122)]⟩,
     ⟨(blockIndex 75), (blockIndex 197), mark75, mark197, template349, [
       (EN.Certificate.SharedKeys.v32150, maskMove561), (EN.Certificate.SharedKeys.v32360,
       maskMove1122)]⟩,
     ⟨(blockIndex 75), (blockIndex 198), mark75, mark198, template349, [
       (EN.Certificate.SharedKeys.v32136, maskMove562), (EN.Certificate.SharedKeys.v32365,
       maskMove1122)]⟩,
     ⟨(blockIndex 75), (blockIndex 199), mark75, mark199, template349, [
       (EN.Certificate.SharedKeys.v32152, maskMove561), (EN.Certificate.SharedKeys.v32364,
       maskMove1121)]⟩,
     ⟨(blockIndex 75), (blockIndex 200), mark75, mark200, template349, [
       (EN.Certificate.SharedKeys.v32141, maskMove561), (EN.Certificate.SharedKeys.v32345,
       maskMove1122)]⟩,
     ⟨(blockIndex 75), (blockIndex 201), mark75, mark201, template349, [
       (EN.Certificate.SharedKeys.v32134, maskMove561), (EN.Certificate.SharedKeys.v32338,
       maskMove1121)]⟩,
     ⟨(blockIndex 75), (blockIndex 202), mark75, mark202, template349, [
       (EN.Certificate.SharedKeys.v32146, maskMove561), (EN.Certificate.SharedKeys.v32351,
       maskMove1122)]⟩,
     ⟨(blockIndex 75), (blockIndex 203), mark75, mark203, template350, [
       (EN.Certificate.SharedKeys.v32192, maskMove565), (EN.Certificate.SharedKeys.v32404,
       maskMove1125)]⟩,
     ⟨(blockIndex 75), (blockIndex 204), mark75, mark204, template350, [
       (EN.Certificate.SharedKeys.v32197, maskMove565), (EN.Certificate.SharedKeys.v32408,
       maskMove1125)]⟩,
     ⟨(blockIndex 75), (blockIndex 205), mark75, mark205, template350, [
       (EN.Certificate.SharedKeys.v32162, maskMove565), (EN.Certificate.SharedKeys.v32376,
       maskMove1125)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), mark75, mark206, template350, [
       (EN.Certificate.SharedKeys.v32205, maskMove565), (EN.Certificate.SharedKeys.v32413,
       maskMove1125)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), mark75, mark207, template350, [
       (EN.Certificate.SharedKeys.v32201, maskMove565), (EN.Certificate.SharedKeys.v32412,
       maskMove1124)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), mark75, mark208, template350, [
       (EN.Certificate.SharedKeys.v32179, maskMove565), (EN.Certificate.SharedKeys.v32393,
       maskMove1125)]⟩] (by checked_rfl)

end Representatives8640

namespace Representatives8672


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 209), mark75, mark209, template350, [
      (EN.Certificate.SharedKeys.v32171, maskMove565), (EN.Certificate.SharedKeys.v32386,
      maskMove1124)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), mark75, mark210, template350, [
       (EN.Certificate.SharedKeys.v32186, maskMove565), (EN.Certificate.SharedKeys.v32399,
       maskMove1125)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), mark75, mark211, template351, [
       (EN.Certificate.SharedKeys.v32247, maskMove572), (EN.Certificate.SharedKeys.v32452,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), mark75, mark212, template351, [
       (EN.Certificate.SharedKeys.v32252, maskMove572), (EN.Certificate.SharedKeys.v32456,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), mark75, mark213, template351, [
       (EN.Certificate.SharedKeys.v32260, maskMove572), (EN.Certificate.SharedKeys.v32461,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 214), mark75, mark214, template351, [
       (EN.Certificate.SharedKeys.v32256, maskMove572), (EN.Certificate.SharedKeys.v32460,
       maskMove1134)]⟩,
     ⟨(blockIndex 75), (blockIndex 215), mark75, mark215, template351, [
       (EN.Certificate.SharedKeys.v32217, maskMove572), (EN.Certificate.SharedKeys.v32424,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 216), mark75, mark216, template351, [
       (EN.Certificate.SharedKeys.v32234, maskMove572), (EN.Certificate.SharedKeys.v32441,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), mark75, mark217, template351, [
       (EN.Certificate.SharedKeys.v32226, maskMove572), (EN.Certificate.SharedKeys.v32434,
       maskMove1134)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), mark75, mark218, template351, [
       (EN.Certificate.SharedKeys.v32241, maskMove572), (EN.Certificate.SharedKeys.v32447,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), mark75, mark219, template352, [
       (EN.Certificate.SharedKeys.v32313, maskMove574), (EN.Certificate.SharedKeys.v32510,
       maskMove1138)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), mark75, mark220, template352, [
       (EN.Certificate.SharedKeys.v32318, maskMove574), (EN.Certificate.SharedKeys.v32514,
       maskMove1138)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), mark75, mark221, template352, [
       (EN.Certificate.SharedKeys.v32273, maskMove574), (EN.Certificate.SharedKeys.v32473,
       maskMove1138)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), mark75, mark222, template352, [
       (EN.Certificate.SharedKeys.v32326, maskMove574), (EN.Certificate.SharedKeys.v32519,
       maskMove1138)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), mark75, mark223, template352, [
       (EN.Certificate.SharedKeys.v32322, maskMove574), (EN.Certificate.SharedKeys.v32518,
       maskMove1137)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), mark75, mark224, template352, [
       (EN.Certificate.SharedKeys.v32283, maskMove574), (EN.Certificate.SharedKeys.v32482,
       maskMove1138)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), mark75, mark225, template352, [
       (EN.Certificate.SharedKeys.v32300, maskMove574), (EN.Certificate.SharedKeys.v32499,
       maskMove1138)]⟩,
     ⟨(blockIndex 75), (blockIndex 226), mark75, mark226, template352, [
       (EN.Certificate.SharedKeys.v32292, maskMove574), (EN.Certificate.SharedKeys.v32492,
       maskMove1137)]⟩,
     ⟨(blockIndex 75), (blockIndex 227), mark75, mark227, template352, [
       (EN.Certificate.SharedKeys.v32307, maskMove574), (EN.Certificate.SharedKeys.v32505,
       maskMove1138)]⟩,
     ⟨(blockIndex 76), (blockIndex 76), mark76, mark76, template333, [
       (EN.Certificate.SharedKeys.v19403, maskMove214), (EN.Certificate.SharedKeys.v23216,
       maskMove780)]⟩,
     ⟨(blockIndex 76), (blockIndex 77), mark76, mark77, template334, [
       (EN.Certificate.SharedKeys.v19521, maskMove216), (EN.Certificate.SharedKeys.v23255,
       maskMove785)]⟩,
     ⟨(blockIndex 76), (blockIndex 78), mark76, mark78, template334, [
       (EN.Certificate.SharedKeys.v19528, maskMove216), (EN.Certificate.SharedKeys.v23261,
       maskMove785)]⟩,
     ⟨(blockIndex 76), (blockIndex 79), mark76, mark79, template334, [
       (EN.Certificate.SharedKeys.v19513, maskMove216), (EN.Certificate.SharedKeys.v23248,
       maskMove785)]⟩,
     ⟨(blockIndex 76), (blockIndex 80), mark76, mark80, template334, [
       (EN.Certificate.SharedKeys.v19546, maskMove216), (EN.Certificate.SharedKeys.v23275,
       maskMove785)]⟩,
     ⟨(blockIndex 76), (blockIndex 81), mark76, mark81, template334, [
       (EN.Certificate.SharedKeys.v19534, maskMove216), (EN.Certificate.SharedKeys.v23272,
       maskMove785)]⟩,
     ⟨(blockIndex 76), (blockIndex 82), mark76, mark82, template334, [
       (EN.Certificate.SharedKeys.v19539, maskMove216), (EN.Certificate.SharedKeys.v23266,
       maskMove785)]⟩,
     ⟨(blockIndex 76), (blockIndex 83), mark76, mark83, template334, [
       (EN.Certificate.SharedKeys.v19548, maskMove216), (EN.Certificate.SharedKeys.v23278,
       maskMove785)]⟩,
     ⟨(blockIndex 76), (blockIndex 84), mark76, mark84, template335, [
       (EN.Certificate.SharedKeys.v24685, maskMove225), (EN.Certificate.SharedKeys.v30401,
       maskMove793)]⟩,
     ⟨(blockIndex 76), (blockIndex 85), mark76, mark85, template335, [
       (EN.Certificate.SharedKeys.v24688, maskMove225), (EN.Certificate.SharedKeys.v30405,
       maskMove793)]⟩,
     ⟨(blockIndex 76), (blockIndex 86), mark76, mark86, template335, [
       (EN.Certificate.SharedKeys.v24686, maskMove225), (EN.Certificate.SharedKeys.v30415,
       maskMove793)]⟩,
     ⟨(blockIndex 76), (blockIndex 87), mark76, mark87, template335, [
       (EN.Certificate.SharedKeys.v24676, maskMove225), (EN.Certificate.SharedKeys.v30412,
       maskMove793)]⟩,
     ⟨(blockIndex 76), (blockIndex 88), mark76, mark88, template335, [
       (EN.Certificate.SharedKeys.v24687, maskMove225), (EN.Certificate.SharedKeys.v30415,
       maskMove795)]⟩] (by checked_rfl)

end Representatives8672

end EN.Certificate.ReplayFlagActions.Block325
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8704


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 89), mark76, mark89, template335, [
      (EN.Certificate.SharedKeys.v24684, maskMove225), (EN.Certificate.SharedKeys.v30412,
      maskMove795)]⟩,
     ⟨(blockIndex 76), (blockIndex 90), mark76, mark90, template336, [
       (EN.Certificate.SharedKeys.v25843, maskMove228), (EN.Certificate.SharedKeys.v30431,
       maskMove798)]⟩,
     ⟨(blockIndex 76), (blockIndex 91), mark76, mark91, template336, [
       (EN.Certificate.SharedKeys.v25850, maskMove228), (EN.Certificate.SharedKeys.v30437,
       maskMove798)]⟩,
     ⟨(blockIndex 76), (blockIndex 92), mark76, mark92, template336, [
       (EN.Certificate.SharedKeys.v25845, maskMove227), (EN.Certificate.SharedKeys.v30424,
       maskMove798)]⟩,
     ⟨(blockIndex 76), (blockIndex 93), mark76, mark93, template336, [
       (EN.Certificate.SharedKeys.v25859, maskMove227), (EN.Certificate.SharedKeys.v30454,
       maskMove798)]⟩,
     ⟨(blockIndex 76), (blockIndex 94), mark76, mark94, template336, [
       (EN.Certificate.SharedKeys.v25854, maskMove228), (EN.Certificate.SharedKeys.v30452,
       maskMove798)]⟩,
     ⟨(blockIndex 76), (blockIndex 95), mark76, mark95, template336, [
       (EN.Certificate.SharedKeys.v25863, maskMove228), (EN.Certificate.SharedKeys.v30448,
       maskMove798)]⟩,
     ⟨(blockIndex 76), (blockIndex 96), mark76, mark96, template336, [
       (EN.Certificate.SharedKeys.v25857, maskMove228), (EN.Certificate.SharedKeys.v30444,
       maskMove798)]⟩,
     ⟨(blockIndex 76), (blockIndex 97), mark76, mark97, template337, [
       (EN.Certificate.SharedKeys.v26504, maskMove238), (EN.Certificate.SharedKeys.v30870,
       maskMove807)]⟩,
     ⟨(blockIndex 76), (blockIndex 98), mark76, mark98, template337, [
       (EN.Certificate.SharedKeys.v26512, maskMove238), (EN.Certificate.SharedKeys.v30875,
       maskMove807)]⟩,
     ⟨(blockIndex 76), (blockIndex 99), mark76, mark99, template337, [
       (EN.Certificate.SharedKeys.v26530, maskMove238), (EN.Certificate.SharedKeys.v30889,
       maskMove807)]⟩,
     ⟨(blockIndex 76), (blockIndex 100), mark76, mark100, template337, [
       (EN.Certificate.SharedKeys.v26519, maskMove238), (EN.Certificate.SharedKeys.v30886,
       maskMove807)]⟩,
     ⟨(blockIndex 76), (blockIndex 101), mark76, mark101, template337, [
       (EN.Certificate.SharedKeys.v26525, maskMove238), (EN.Certificate.SharedKeys.v30879,
       maskMove807)]⟩,
     ⟨(blockIndex 76), (blockIndex 102), mark76, mark102, template337, [
       (EN.Certificate.SharedKeys.v26540, maskMove238), (EN.Certificate.SharedKeys.v30889,
       maskMove809)]⟩,
     ⟨(blockIndex 76), (blockIndex 103), mark76, mark103, template337, [
       (EN.Certificate.SharedKeys.v26537, maskMove238), (EN.Certificate.SharedKeys.v30886,
       maskMove809)]⟩,
     ⟨(blockIndex 76), (blockIndex 104), mark76, mark104, template338, [
       (EN.Certificate.SharedKeys.v26735, maskMove241), (EN.Certificate.SharedKeys.v30907,
       maskMove812)]⟩,
     ⟨(blockIndex 76), (blockIndex 105), mark76, mark105, template338, [
       (EN.Certificate.SharedKeys.v26743, maskMove241), (EN.Certificate.SharedKeys.v30914,
       maskMove812)]⟩,
     ⟨(blockIndex 76), (blockIndex 106), mark76, mark106, template338, [
       (EN.Certificate.SharedKeys.v26726, maskMove241), (EN.Certificate.SharedKeys.v30899,
       maskMove812)]⟩,
     ⟨(blockIndex 76), (blockIndex 107), mark76, mark107, template338, [
       (EN.Certificate.SharedKeys.v26761, maskMove241), (EN.Certificate.SharedKeys.v30937,
       maskMove812)]⟩,
     ⟨(blockIndex 76), (blockIndex 108), mark76, mark108, template338, [
       (EN.Certificate.SharedKeys.v26750, maskMove241), (EN.Certificate.SharedKeys.v30935,
       maskMove812)]⟩,
     ⟨(blockIndex 76), (blockIndex 109), mark76, mark109, template338, [
       (EN.Certificate.SharedKeys.v26756, maskMove241), (EN.Certificate.SharedKeys.v30920,
       maskMove812)]⟩,
     ⟨(blockIndex 76), (blockIndex 110), mark76, mark110, template338, [
       (EN.Certificate.SharedKeys.v26771, maskMove241), (EN.Certificate.SharedKeys.v30931,
       maskMove812)]⟩,
     ⟨(blockIndex 76), (blockIndex 111), mark76, mark111, template338, [
       (EN.Certificate.SharedKeys.v26768, maskMove241), (EN.Certificate.SharedKeys.v30927,
       maskMove812)]⟩,
     ⟨(blockIndex 76), (blockIndex 126), mark76, mark126, template339, [
       (EN.Certificate.SharedKeys.v25137, maskMove335), (EN.Certificate.SharedKeys.v28280,
       maskMove918)]⟩,
     ⟨(blockIndex 76), (blockIndex 133), mark76, mark133, template340, [
       (EN.Certificate.SharedKeys.v25187, maskMove348), (EN.Certificate.SharedKeys.v28359,
       maskMove926)]⟩,
     ⟨(blockIndex 76), (blockIndex 134), mark76, mark134, template340, [
       (EN.Certificate.SharedKeys.v25184, maskMove348), (EN.Certificate.SharedKeys.v28355,
       maskMove926)]⟩,
     ⟨(blockIndex 76), (blockIndex 135), mark76, mark135, template340, [
       (EN.Certificate.SharedKeys.v25180, maskMove348), (EN.Certificate.SharedKeys.v28350,
       maskMove926)]⟩,
     ⟨(blockIndex 76), (blockIndex 136), mark76, mark136, template340, [
       (EN.Certificate.SharedKeys.v25175, maskMove348), (EN.Certificate.SharedKeys.v28344,
       maskMove926)]⟩,
     ⟨(blockIndex 76), (blockIndex 137), mark76, mark137, template340, [
       (EN.Certificate.SharedKeys.v25162, maskMove348), (EN.Certificate.SharedKeys.v28337,
       maskMove926)]⟩,
     ⟨(blockIndex 76), (blockIndex 138), mark76, mark138, template340, [
       (EN.Certificate.SharedKeys.v25169, maskMove348), (EN.Certificate.SharedKeys.v28329,
       maskMove926)]⟩,
     ⟨(blockIndex 76), (blockIndex 139), mark76, mark139, template340, [
       (EN.Certificate.SharedKeys.v25190, maskMove348), (EN.Certificate.SharedKeys.v28365,
       maskMove926)]⟩,
     ⟨(blockIndex 76), (blockIndex 140), mark76, mark140, template341, [
       (EN.Certificate.SharedKeys.v23492, maskMove359), (EN.Certificate.SharedKeys.v32146,
       maskMove941)]⟩] (by checked_rfl)

end Representatives8704

namespace Representatives8736


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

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
    [⟨(blockIndex 76), (blockIndex 141), mark76, mark141, template341, [
      (EN.Certificate.SharedKeys.v23496, maskMove359), (EN.Certificate.SharedKeys.v32150,
      maskMove941)]⟩,
     ⟨(blockIndex 76), (blockIndex 142), mark76, mark142, template341, [
       (EN.Certificate.SharedKeys.v23486, maskMove359), (EN.Certificate.SharedKeys.v32134,
       maskMove941)]⟩,
     ⟨(blockIndex 76), (blockIndex 143), mark76, mark143, template341, [
       (EN.Certificate.SharedKeys.v23499, maskMove359), (EN.Certificate.SharedKeys.v32154,
       maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 144), mark76, mark144, template341, [
       (EN.Certificate.SharedKeys.v23492, maskMove361), (EN.Certificate.SharedKeys.v32141,
       maskMove941)]⟩,
     ⟨(blockIndex 76), (blockIndex 145), mark76, mark145, template341, [
       (EN.Certificate.SharedKeys.v23496, maskMove361), (EN.Certificate.SharedKeys.v32147,
       maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 146), mark76, mark146, template342, [
       (EN.Certificate.SharedKeys.v32044, maskMove365), (EN.Certificate.SharedKeys.v32194,
       maskMove944)]⟩,
     ⟨(blockIndex 76), (blockIndex 147), mark76, mark147, template342, [
       (EN.Certificate.SharedKeys.v32049, maskMove365), (EN.Certificate.SharedKeys.v32199,
       maskMove944)]⟩,
     ⟨(blockIndex 76), (blockIndex 148), mark76, mark148, template342, [
       (EN.Certificate.SharedKeys.v32037, maskMove365), (EN.Certificate.SharedKeys.v32164,
       maskMove944)]⟩,
     ⟨(blockIndex 76), (blockIndex 149), mark76, mark149, template342, [
       (EN.Certificate.SharedKeys.v32055, maskMove365), (EN.Certificate.SharedKeys.v32208,
       maskMove944)]⟩,
     ⟨(blockIndex 76), (blockIndex 150), mark76, mark150, template342, [
       (EN.Certificate.SharedKeys.v32053, maskMove365), (EN.Certificate.SharedKeys.v32206,
       maskMove944)]⟩,
     ⟨(blockIndex 76), (blockIndex 151), mark76, mark151, template342, [
       (EN.Certificate.SharedKeys.v32044, maskMove367), (EN.Certificate.SharedKeys.v32181,
       maskMove944)]⟩,
     ⟨(blockIndex 76), (blockIndex 152), mark76, mark152, template342, [
       (EN.Certificate.SharedKeys.v32049, maskMove367), (EN.Certificate.SharedKeys.v32188,
       maskMove944)]⟩,
     ⟨(blockIndex 76), (blockIndex 153), mark76, mark153, template343, [
       (EN.Certificate.SharedKeys.v32074, maskMove377), (EN.Certificate.SharedKeys.v32249,
       maskMove952)]⟩,
     ⟨(blockIndex 76), (blockIndex 154), mark76, mark154, template343, [
       (EN.Certificate.SharedKeys.v32077, maskMove375), (EN.Certificate.SharedKeys.v32254,
       maskMove952)]⟩,
     ⟨(blockIndex 76), (blockIndex 155), mark76, mark155, template343, [
       (EN.Certificate.SharedKeys.v32064, maskMove377), (EN.Certificate.SharedKeys.v32263,
       maskMove952)]⟩,
     ⟨(blockIndex 76), (blockIndex 156), mark76, mark156, template343, [
       (EN.Certificate.SharedKeys.v32080, maskMove375), (EN.Certificate.SharedKeys.v32261,
       maskMove952)]⟩,
     ⟨(blockIndex 76), (blockIndex 157), mark76, mark157, template343, [
       (EN.Certificate.SharedKeys.v32064, maskMove375), (EN.Certificate.SharedKeys.v32219,
       maskMove952)]⟩,
     ⟨(blockIndex 76), (blockIndex 158), mark76, mark158, template343, [
       (EN.Certificate.SharedKeys.v32069, maskMove375), (EN.Certificate.SharedKeys.v32236,
       maskMove952)]⟩,
     ⟨(blockIndex 76), (blockIndex 159), mark76, mark159, template343, [
       (EN.Certificate.SharedKeys.v32074, maskMove375), (EN.Certificate.SharedKeys.v32243,
       maskMove952)]⟩,
     ⟨(blockIndex 76), (blockIndex 160), mark76, mark160, template344, [
       (EN.Certificate.SharedKeys.v32116, maskMove380), (EN.Certificate.SharedKeys.v32315,
       maskMove954)]⟩,
     ⟨(blockIndex 76), (blockIndex 161), mark76, mark161, template344, [
       (EN.Certificate.SharedKeys.v32120, maskMove380), (EN.Certificate.SharedKeys.v32320,
       maskMove954)]⟩,
     ⟨(blockIndex 76), (blockIndex 162), mark76, mark162, template344, [
       (EN.Certificate.SharedKeys.v32090, maskMove380), (EN.Certificate.SharedKeys.v32275,
       maskMove954)]⟩,
     ⟨(blockIndex 76), (blockIndex 163), mark76, mark163, template344, [
       (EN.Certificate.SharedKeys.v32126, maskMove380), (EN.Certificate.SharedKeys.v32329,
       maskMove954)]⟩,
     ⟨(blockIndex 76), (blockIndex 164), mark76, mark164, template344, [
       (EN.Certificate.SharedKeys.v32124, maskMove380), (EN.Certificate.SharedKeys.v32327,
       maskMove954)]⟩,
     ⟨(blockIndex 76), (blockIndex 165), mark76, mark165, template344, [
       (EN.Certificate.SharedKeys.v32098, maskMove380), (EN.Certificate.SharedKeys.v32285,
       maskMove954)]⟩,
     ⟨(blockIndex 76), (blockIndex 166), mark76, mark166, template344, [
       (EN.Certificate.SharedKeys.v32105, maskMove380), (EN.Certificate.SharedKeys.v32302,
       maskMove954)]⟩,
     ⟨(blockIndex 76), (blockIndex 167), mark76, mark167, template344, [
       (EN.Certificate.SharedKeys.v32111, maskMove380), (EN.Certificate.SharedKeys.v32309,
       maskMove954)]⟩,
     ⟨(blockIndex 76), (blockIndex 168), mark76, mark168, template345, [
       (EN.Certificate.SharedKeys.v27414, maskMove498), (EN.Certificate.SharedKeys.v31298,
       maskMove1070)]⟩,
     ⟨(blockIndex 76), (blockIndex 169), mark76, mark169, template345, [
       (EN.Certificate.SharedKeys.v27412, maskMove498), (EN.Certificate.SharedKeys.v31298,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 170), mark76, mark170, template345, [
       (EN.Certificate.SharedKeys.v27406, maskMove497), (EN.Certificate.SharedKeys.v31308,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 171), mark76, mark171, template345, [
       (EN.Certificate.SharedKeys.v27400, maskMove498), (EN.Certificate.SharedKeys.v31305,
       maskMove1068)]⟩,
     ⟨(blockIndex 76), (blockIndex 172), mark76, mark172, template345, [
       (EN.Certificate.SharedKeys.v27404, maskMove498), (EN.Certificate.SharedKeys.v31305,
       maskMove1070)]⟩] (by checked_rfl)

end Representatives8736

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8768


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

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
    [⟨(blockIndex 76), (blockIndex 173), mark76, mark173, template345, [
      (EN.Certificate.SharedKeys.v27413, maskMove498), (EN.Certificate.SharedKeys.v31308,
      maskMove1070)]⟩,
     ⟨(blockIndex 76), (blockIndex 174), mark76, mark174, template346, [
       (EN.Certificate.SharedKeys.v28276, maskMove500), (EN.Certificate.SharedKeys.v31324,
       maskMove1074)]⟩,
     ⟨(blockIndex 76), (blockIndex 175), mark76, mark175, template346, [
       (EN.Certificate.SharedKeys.v28271, maskMove500), (EN.Certificate.SharedKeys.v31330,
       maskMove1074)]⟩,
     ⟨(blockIndex 76), (blockIndex 176), mark76, mark176, template346, [
       (EN.Certificate.SharedKeys.v28264, maskMove500), (EN.Certificate.SharedKeys.v31317,
       maskMove1074)]⟩,
     ⟨(blockIndex 76), (blockIndex 177), mark76, mark177, template346, [
       (EN.Certificate.SharedKeys.v28275, maskMove501), (EN.Certificate.SharedKeys.v31347,
       maskMove1074)]⟩,
     ⟨(blockIndex 76), (blockIndex 178), mark76, mark178, template346, [
       (EN.Certificate.SharedKeys.v28263, maskMove501), (EN.Certificate.SharedKeys.v31345,
       maskMove1074)]⟩,
     ⟨(blockIndex 76), (blockIndex 179), mark76, mark179, template346, [
       (EN.Certificate.SharedKeys.v28278, maskMove501), (EN.Certificate.SharedKeys.v31337,
       maskMove1074)]⟩,
     ⟨(blockIndex 76), (blockIndex 180), mark76, mark180, template346, [
       (EN.Certificate.SharedKeys.v28280, maskMove500), (EN.Certificate.SharedKeys.v31341,
       maskMove1074)]⟩,
     ⟨(blockIndex 76), (blockIndex 181), mark76, mark181, template347, [
       (EN.Certificate.SharedKeys.v27547, maskMove514), (EN.Certificate.SharedKeys.v31634,
       maskMove1083)]⟩,
     ⟨(blockIndex 76), (blockIndex 182), mark76, mark182, template347, [
       (EN.Certificate.SharedKeys.v27543, maskMove514), (EN.Certificate.SharedKeys.v31634,
       maskMove1081)]⟩,
     ⟨(blockIndex 76), (blockIndex 183), mark76, mark183, template347, [
       (EN.Certificate.SharedKeys.v27538, maskMove514), (EN.Certificate.SharedKeys.v31648,
       maskMove1081)]⟩,
     ⟨(blockIndex 76), (blockIndex 184), mark76, mark184, template347, [
       (EN.Certificate.SharedKeys.v27517, maskMove514), (EN.Certificate.SharedKeys.v31645,
       maskMove1081)]⟩,
     ⟨(blockIndex 76), (blockIndex 185), mark76, mark185, template347, [
       (EN.Certificate.SharedKeys.v27525, maskMove514), (EN.Certificate.SharedKeys.v31638,
       maskMove1081)]⟩,
     ⟨(blockIndex 76), (blockIndex 186), mark76, mark186, template347, [
       (EN.Certificate.SharedKeys.v27550, maskMove514), (EN.Certificate.SharedKeys.v31645,
       maskMove1083)]⟩,
     ⟨(blockIndex 76), (blockIndex 187), mark76, mark187, template347, [
       (EN.Certificate.SharedKeys.v27553, maskMove514), (EN.Certificate.SharedKeys.v31648,
       maskMove1083)]⟩,
     ⟨(blockIndex 76), (blockIndex 188), mark76, mark188, template348, [
       (EN.Certificate.SharedKeys.v28359, maskMove516), (EN.Certificate.SharedKeys.v31666,
       maskMove1087)]⟩,
     ⟨(blockIndex 76), (blockIndex 189), mark76, mark189, template348, [
       (EN.Certificate.SharedKeys.v28355, maskMove516), (EN.Certificate.SharedKeys.v31673,
       maskMove1087)]⟩,
     ⟨(blockIndex 76), (blockIndex 190), mark76, mark190, template348, [
       (EN.Certificate.SharedKeys.v28350, maskMove516), (EN.Certificate.SharedKeys.v31658,
       maskMove1087)]⟩,
     ⟨(blockIndex 76), (blockIndex 191), mark76, mark191, template348, [
       (EN.Certificate.SharedKeys.v28344, maskMove516), (EN.Certificate.SharedKeys.v31696,
       maskMove1087)]⟩,
     ⟨(blockIndex 76), (blockIndex 192), mark76, mark192, template348, [
       (EN.Certificate.SharedKeys.v28320, maskMove516), (EN.Certificate.SharedKeys.v31694,
       maskMove1087)]⟩,
     ⟨(blockIndex 76), (blockIndex 193), mark76, mark193, template348, [
       (EN.Certificate.SharedKeys.v28329, maskMove516), (EN.Certificate.SharedKeys.v31679,
       maskMove1087)]⟩,
     ⟨(blockIndex 76), (blockIndex 194), mark76, mark194, template348, [
       (EN.Certificate.SharedKeys.v28362, maskMove516), (EN.Certificate.SharedKeys.v31686,
       maskMove1087)]⟩,
     ⟨(blockIndex 76), (blockIndex 195), mark76, mark195, template348, [
       (EN.Certificate.SharedKeys.v28365, maskMove516), (EN.Certificate.SharedKeys.v31690,
       maskMove1087)]⟩,
     ⟨(blockIndex 76), (blockIndex 196), mark76, mark196, template349, [
       (EN.Certificate.SharedKeys.v32146, maskMove562), (EN.Certificate.SharedKeys.v32358,
       maskMove1121)]⟩,
     ⟨(blockIndex 76), (blockIndex 197), mark76, mark197, template349, [
       (EN.Certificate.SharedKeys.v32150, maskMove562), (EN.Certificate.SharedKeys.v32362,
       maskMove1121)]⟩,
     ⟨(blockIndex 76), (blockIndex 198), mark76, mark198, template349, [
       (EN.Certificate.SharedKeys.v32134, maskMove562), (EN.Certificate.SharedKeys.v32368,
       maskMove1121)]⟩,
     ⟨(blockIndex 76), (blockIndex 199), mark76, mark199, template349, [
       (EN.Certificate.SharedKeys.v32152, maskMove562), (EN.Certificate.SharedKeys.v32366,
       maskMove1121)]⟩,
     ⟨(blockIndex 76), (blockIndex 200), mark76, mark200, template349, [
       (EN.Certificate.SharedKeys.v32141, maskMove562), (EN.Certificate.SharedKeys.v32347,
       maskMove1121)]⟩,
     ⟨(blockIndex 76), (blockIndex 201), mark76, mark201, template349, [
       (EN.Certificate.SharedKeys.v32136, maskMove561), (EN.Certificate.SharedKeys.v32340,
       maskMove1121)]⟩,
     ⟨(blockIndex 76), (blockIndex 202), mark76, mark202, template349, [
       (EN.Certificate.SharedKeys.v32147, maskMove561), (EN.Certificate.SharedKeys.v32353,
       maskMove1121)]⟩,
     ⟨(blockIndex 76), (blockIndex 203), mark76, mark203, template350, [
       (EN.Certificate.SharedKeys.v32194, maskMove565), (EN.Certificate.SharedKeys.v32406,
       maskMove1124)]⟩,
     ⟨(blockIndex 76), (blockIndex 204), mark76, mark204, template350, [
       (EN.Certificate.SharedKeys.v32199, maskMove565), (EN.Certificate.SharedKeys.v32410,
       maskMove1124)]⟩] (by checked_rfl)

end Representatives8768

namespace Representatives8800


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 205), mark76, mark205, template350, [
      (EN.Certificate.SharedKeys.v32164, maskMove565), (EN.Certificate.SharedKeys.v32378,
      maskMove1124)]⟩,
     ⟨(blockIndex 76), (blockIndex 206), mark76, mark206, template350, [
       (EN.Certificate.SharedKeys.v32208, maskMove565), (EN.Certificate.SharedKeys.v32416,
       maskMove1124)]⟩,
     ⟨(blockIndex 76), (blockIndex 207), mark76, mark207, template350, [
       (EN.Certificate.SharedKeys.v32203, maskMove565), (EN.Certificate.SharedKeys.v32414,
       maskMove1124)]⟩,
     ⟨(blockIndex 76), (blockIndex 208), mark76, mark208, template350, [
       (EN.Certificate.SharedKeys.v32181, maskMove565), (EN.Certificate.SharedKeys.v32395,
       maskMove1124)]⟩,
     ⟨(blockIndex 76), (blockIndex 209), mark76, mark209, template350, [
       (EN.Certificate.SharedKeys.v32173, maskMove565), (EN.Certificate.SharedKeys.v32388,
       maskMove1124)]⟩,
     ⟨(blockIndex 76), (blockIndex 210), mark76, mark210, template350, [
       (EN.Certificate.SharedKeys.v32188, maskMove565), (EN.Certificate.SharedKeys.v32401,
       maskMove1124)]⟩,
     ⟨(blockIndex 76), (blockIndex 211), mark76, mark211, template351, [
       (EN.Certificate.SharedKeys.v32249, maskMove572), (EN.Certificate.SharedKeys.v32454,
       maskMove1134)]⟩,
     ⟨(blockIndex 76), (blockIndex 212), mark76, mark212, template351, [
       (EN.Certificate.SharedKeys.v32254, maskMove572), (EN.Certificate.SharedKeys.v32458,
       maskMove1134)]⟩,
     ⟨(blockIndex 76), (blockIndex 213), mark76, mark213, template351, [
       (EN.Certificate.SharedKeys.v32263, maskMove572), (EN.Certificate.SharedKeys.v32464,
       maskMove1134)]⟩,
     ⟨(blockIndex 76), (blockIndex 214), mark76, mark214, template351, [
       (EN.Certificate.SharedKeys.v32258, maskMove572), (EN.Certificate.SharedKeys.v32462,
       maskMove1134)]⟩,
     ⟨(blockIndex 76), (blockIndex 215), mark76, mark215, template351, [
       (EN.Certificate.SharedKeys.v32219, maskMove572), (EN.Certificate.SharedKeys.v32426,
       maskMove1134)]⟩,
     ⟨(blockIndex 76), (blockIndex 216), mark76, mark216, template351, [
       (EN.Certificate.SharedKeys.v32236, maskMove572), (EN.Certificate.SharedKeys.v32443,
       maskMove1134)]⟩,
     ⟨(blockIndex 76), (blockIndex 217), mark76, mark217, template351, [
       (EN.Certificate.SharedKeys.v32228, maskMove572), (EN.Certificate.SharedKeys.v32436,
       maskMove1134)]⟩,
     ⟨(blockIndex 76), (blockIndex 218), mark76, mark218, template351, [
       (EN.Certificate.SharedKeys.v32243, maskMove572), (EN.Certificate.SharedKeys.v32449,
       maskMove1134)]⟩,
     ⟨(blockIndex 76), (blockIndex 219), mark76, mark219, template352, [
       (EN.Certificate.SharedKeys.v32315, maskMove574), (EN.Certificate.SharedKeys.v32512,
       maskMove1137)]⟩,
     ⟨(blockIndex 76), (blockIndex 220), mark76, mark220, template352, [
       (EN.Certificate.SharedKeys.v32320, maskMove574), (EN.Certificate.SharedKeys.v32516,
       maskMove1137)]⟩,
     ⟨(blockIndex 76), (blockIndex 221), mark76, mark221, template352, [
       (EN.Certificate.SharedKeys.v32275, maskMove574), (EN.Certificate.SharedKeys.v32475,
       maskMove1137)]⟩,
     ⟨(blockIndex 76), (blockIndex 222), mark76, mark222, template352, [
       (EN.Certificate.SharedKeys.v32329, maskMove574), (EN.Certificate.SharedKeys.v32522,
       maskMove1137)]⟩,
     ⟨(blockIndex 76), (blockIndex 223), mark76, mark223, template352, [
       (EN.Certificate.SharedKeys.v32324, maskMove574), (EN.Certificate.SharedKeys.v32520,
       maskMove1137)]⟩,
     ⟨(blockIndex 76), (blockIndex 224), mark76, mark224, template352, [
       (EN.Certificate.SharedKeys.v32285, maskMove574), (EN.Certificate.SharedKeys.v32484,
       maskMove1137)]⟩,
     ⟨(blockIndex 76), (blockIndex 225), mark76, mark225, template352, [
       (EN.Certificate.SharedKeys.v32302, maskMove574), (EN.Certificate.SharedKeys.v32501,
       maskMove1137)]⟩,
     ⟨(blockIndex 76), (blockIndex 226), mark76, mark226, template352, [
       (EN.Certificate.SharedKeys.v32294, maskMove574), (EN.Certificate.SharedKeys.v32494,
       maskMove1137)]⟩,
     ⟨(blockIndex 76), (blockIndex 227), mark76, mark227, template352, [
       (EN.Certificate.SharedKeys.v32309, maskMove574), (EN.Certificate.SharedKeys.v32507,
       maskMove1137)]⟩,
     ⟨(blockIndex 77), (blockIndex 77), mark77, mark77, template353, [
       (EN.Certificate.SharedKeys.v19736, maskMove217), (EN.Certificate.SharedKeys.v23339,
       maskMove787)]⟩,
     ⟨(blockIndex 77), (blockIndex 78), mark77, mark78, template353, [
       (EN.Certificate.SharedKeys.v19737, maskMove217), (EN.Certificate.SharedKeys.v23340,
       maskMove787)]⟩,
     ⟨(blockIndex 77), (blockIndex 79), mark77, mark79, template353, [
       (EN.Certificate.SharedKeys.v19728, maskMove218), (EN.Certificate.SharedKeys.v23330,
       maskMove788)]⟩,
     ⟨(blockIndex 77), (blockIndex 80), mark77, mark80, template353, [
       (EN.Certificate.SharedKeys.v19740, maskMove217), (EN.Certificate.SharedKeys.v23343,
       maskMove787)]⟩,
     ⟨(blockIndex 77), (blockIndex 81), mark77, mark81, template353, [
       (EN.Certificate.SharedKeys.v19738, maskMove217), (EN.Certificate.SharedKeys.v23342,
       maskMove787)]⟩,
     ⟨(blockIndex 77), (blockIndex 82), mark77, mark82, template353, [
       (EN.Certificate.SharedKeys.v19739, maskMove218), (EN.Certificate.SharedKeys.v23341,
       maskMove788)]⟩,
     ⟨(blockIndex 77), (blockIndex 83), mark77, mark83, template353, [
       (EN.Certificate.SharedKeys.v19741, maskMove218), (EN.Certificate.SharedKeys.v23345,
       maskMove788)]⟩,
     ⟨(blockIndex 77), (blockIndex 84), mark77, mark84, template354, [
       (EN.Certificate.SharedKeys.v26061, maskMove226), (EN.Certificate.SharedKeys.v30492,
       maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 85), mark77, mark85, template354, [
       (EN.Certificate.SharedKeys.v26063, maskMove226), (EN.Certificate.SharedKeys.v30493,
       maskMove796)]⟩] (by checked_rfl)

end Representatives8800

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8832


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 86), mark77, mark86, template354, [
      (EN.Certificate.SharedKeys.v26067, maskMove226), (EN.Certificate.SharedKeys.v30496,
      maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 87), mark77, mark87, template354, [
       (EN.Certificate.SharedKeys.v26064, maskMove226), (EN.Certificate.SharedKeys.v30495,
       maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 88), mark77, mark88, template354, [
       (EN.Certificate.SharedKeys.v26069, maskMove226), (EN.Certificate.SharedKeys.v30496,
       maskMove797)]⟩,
     ⟨(blockIndex 77), (blockIndex 89), mark77, mark89, template354, [
       (EN.Certificate.SharedKeys.v26065, maskMove226), (EN.Certificate.SharedKeys.v30495,
       maskMove797)]⟩,
     ⟨(blockIndex 77), (blockIndex 90), mark77, mark90, template355, [
       (EN.Certificate.SharedKeys.v26282, maskMove230), (EN.Certificate.SharedKeys.v30540,
       maskMove800)]⟩,
     ⟨(blockIndex 77), (blockIndex 91), mark77, mark91, template355, [
       (EN.Certificate.SharedKeys.v26285, maskMove230), (EN.Certificate.SharedKeys.v30541,
       maskMove800)]⟩,
     ⟨(blockIndex 77), (blockIndex 92), mark77, mark92, template355, [
       (EN.Certificate.SharedKeys.v26283, maskMove229), (EN.Certificate.SharedKeys.v30521,
       maskMove800)]⟩,
     ⟨(blockIndex 77), (blockIndex 93), mark77, mark93, template355, [
       (EN.Certificate.SharedKeys.v26289, maskMove230), (EN.Certificate.SharedKeys.v30547,
       maskMove800)]⟩,
     ⟨(blockIndex 77), (blockIndex 94), mark77, mark94, template355, [
       (EN.Certificate.SharedKeys.v26286, maskMove230), (EN.Certificate.SharedKeys.v30546,
       maskMove800)]⟩,
     ⟨(blockIndex 77), (blockIndex 95), mark77, mark95, template355, [
       (EN.Certificate.SharedKeys.v26291, maskMove230), (EN.Certificate.SharedKeys.v30544,
       maskMove800)]⟩,
     ⟨(blockIndex 77), (blockIndex 96), mark77, mark96, template355, [
       (EN.Certificate.SharedKeys.v26287, maskMove230), (EN.Certificate.SharedKeys.v30543,
       maskMove800)]⟩,
     ⟨(blockIndex 77), (blockIndex 97), mark77, mark97, template356, [
       (EN.Certificate.SharedKeys.v26983, maskMove239), (EN.Certificate.SharedKeys.v30983,
       maskMove810)]⟩,
     ⟨(blockIndex 77), (blockIndex 98), mark77, mark98, template356, [
       (EN.Certificate.SharedKeys.v26985, maskMove239), (EN.Certificate.SharedKeys.v30984,
       maskMove810)]⟩,
     ⟨(blockIndex 77), (blockIndex 99), mark77, mark99, template356, [
       (EN.Certificate.SharedKeys.v26988, maskMove239), (EN.Certificate.SharedKeys.v30988,
       maskMove810)]⟩,
     ⟨(blockIndex 77), (blockIndex 100), mark77, mark100, template356, [
       (EN.Certificate.SharedKeys.v26986, maskMove239), (EN.Certificate.SharedKeys.v30987,
       maskMove810)]⟩,
     ⟨(blockIndex 77), (blockIndex 101), mark77, mark101, template356, [
       (EN.Certificate.SharedKeys.v26987, maskMove239), (EN.Certificate.SharedKeys.v30985,
       maskMove810)]⟩,
     ⟨(blockIndex 77), (blockIndex 102), mark77, mark102, template356, [
       (EN.Certificate.SharedKeys.v26992, maskMove239), (EN.Certificate.SharedKeys.v30988,
       maskMove811)]⟩,
     ⟨(blockIndex 77), (blockIndex 103), mark77, mark103, template356, [
       (EN.Certificate.SharedKeys.v26990, maskMove239), (EN.Certificate.SharedKeys.v30987,
       maskMove811)]⟩,
     ⟨(blockIndex 77), (blockIndex 104), mark77, mark104, template357, [
       (EN.Certificate.SharedKeys.v27073, maskMove242), (EN.Certificate.SharedKeys.v31040,
       maskMove814)]⟩,
     ⟨(blockIndex 77), (blockIndex 105), mark77, mark105, template357, [
       (EN.Certificate.SharedKeys.v27074, maskMove242), (EN.Certificate.SharedKeys.v31041,
       maskMove814)]⟩,
     ⟨(blockIndex 77), (blockIndex 106), mark77, mark106, template357, [
       (EN.Certificate.SharedKeys.v27054, maskMove242), (EN.Certificate.SharedKeys.v31019,
       maskMove814)]⟩,
     ⟨(blockIndex 77), (blockIndex 107), mark77, mark107, template357, [
       (EN.Certificate.SharedKeys.v27078, maskMove242), (EN.Certificate.SharedKeys.v31048,
       maskMove814)]⟩,
     ⟨(blockIndex 77), (blockIndex 108), mark77, mark108, template357, [
       (EN.Certificate.SharedKeys.v27076, maskMove242), (EN.Certificate.SharedKeys.v31047,
       maskMove814)]⟩,
     ⟨(blockIndex 77), (blockIndex 109), mark77, mark109, template357, [
       (EN.Certificate.SharedKeys.v27075, maskMove242), (EN.Certificate.SharedKeys.v31042,
       maskMove814)]⟩,
     ⟨(blockIndex 77), (blockIndex 110), mark77, mark110, template357, [
       (EN.Certificate.SharedKeys.v27080, maskMove242), (EN.Certificate.SharedKeys.v31045,
       maskMove814)]⟩,
     ⟨(blockIndex 77), (blockIndex 111), mark77, mark111, template357, [
       (EN.Certificate.SharedKeys.v27079, maskMove242), (EN.Certificate.SharedKeys.v31044,
       maskMove814)]⟩,
     ⟨(blockIndex 77), (blockIndex 133), mark77, mark133, template358, [
       (EN.Certificate.SharedKeys.v25386, maskMove350), (EN.Certificate.SharedKeys.v29030,
       maskMove927)]⟩,
     ⟨(blockIndex 77), (blockIndex 134), mark77, mark134, template358, [
       (EN.Certificate.SharedKeys.v25381, maskMove350), (EN.Certificate.SharedKeys.v29024,
       maskMove927)]⟩,
     ⟨(blockIndex 77), (blockIndex 135), mark77, mark135, template358, [
       (EN.Certificate.SharedKeys.v25365, maskMove350), (EN.Certificate.SharedKeys.v29006,
       maskMove927)]⟩,
     ⟨(blockIndex 77), (blockIndex 136), mark77, mark136, template358, [
       (EN.Certificate.SharedKeys.v25387, maskMove350), (EN.Certificate.SharedKeys.v29031,
       maskMove927)]⟩,
     ⟨(blockIndex 77), (blockIndex 137), mark77, mark137, template358, [
       (EN.Certificate.SharedKeys.v25383, maskMove351), (EN.Certificate.SharedKeys.v29026,
       maskMove928)]⟩,
     ⟨(blockIndex 77), (blockIndex 138), mark77, mark138, template358, [
       (EN.Certificate.SharedKeys.v25377, maskMove351), (EN.Certificate.SharedKeys.v29019,
       maskMove928)]⟩] (by checked_rfl)

end Representatives8832

namespace Representatives8864


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 139), mark77, mark139, template358, [
      (EN.Certificate.SharedKeys.v25388, maskMove350), (EN.Certificate.SharedKeys.v29033,
      maskMove927)]⟩,
     ⟨(blockIndex 77), (blockIndex 140), mark77, mark140, template359, [
       (EN.Certificate.SharedKeys.v32137, maskMove364), (EN.Certificate.SharedKeys.v33095,
       maskMove942)]⟩,
     ⟨(blockIndex 77), (blockIndex 141), mark77, mark141, template359, [
       (EN.Certificate.SharedKeys.v32138, maskMove363), (EN.Certificate.SharedKeys.v33096,
       maskMove942)]⟩,
     ⟨(blockIndex 77), (blockIndex 142), mark77, mark142, template359, [
       (EN.Certificate.SharedKeys.v32129, maskMove364), (EN.Certificate.SharedKeys.v33101,
       maskMove942)]⟩,
     ⟨(blockIndex 77), (blockIndex 143), mark77, mark143, template359, [
       (EN.Certificate.SharedKeys.v32141, maskMove363), (EN.Certificate.SharedKeys.v33100,
       maskMove942)]⟩,
     ⟨(blockIndex 77), (blockIndex 144), mark77, mark144, template359, [
       (EN.Certificate.SharedKeys.v32138, maskMove364), (EN.Certificate.SharedKeys.v33097,
       maskMove942)]⟩,
     ⟨(blockIndex 77), (blockIndex 145), mark77, mark145, template359, [
       (EN.Certificate.SharedKeys.v32139, maskMove364), (EN.Certificate.SharedKeys.v33098,
       maskMove942)]⟩,
     ⟨(blockIndex 77), (blockIndex 146), mark77, mark146, template360, [
       (EN.Certificate.SharedKeys.v32174, maskMove369), (EN.Certificate.SharedKeys.v33137,
       maskMove945)]⟩,
     ⟨(blockIndex 77), (blockIndex 147), mark77, mark147, template360, [
       (EN.Certificate.SharedKeys.v32175, maskMove369), (EN.Certificate.SharedKeys.v33138,
       maskMove945)]⟩,
     ⟨(blockIndex 77), (blockIndex 148), mark77, mark148, template360, [
       (EN.Certificate.SharedKeys.v32157, maskMove369), (EN.Certificate.SharedKeys.v33121,
       maskMove945)]⟩,
     ⟨(blockIndex 77), (blockIndex 149), mark77, mark149, template360, [
       (EN.Certificate.SharedKeys.v32180, maskMove369), (EN.Certificate.SharedKeys.v33143,
       maskMove945)]⟩,
     ⟨(blockIndex 77), (blockIndex 150), mark77, mark150, template360, [
       (EN.Certificate.SharedKeys.v32179, maskMove369), (EN.Certificate.SharedKeys.v33142,
       maskMove945)]⟩,
     ⟨(blockIndex 77), (blockIndex 151), mark77, mark151, template360, [
       (EN.Certificate.SharedKeys.v32176, maskMove369), (EN.Certificate.SharedKeys.v33139,
       maskMove945)]⟩,
     ⟨(blockIndex 77), (blockIndex 152), mark77, mark152, template360, [
       (EN.Certificate.SharedKeys.v32177, maskMove369), (EN.Certificate.SharedKeys.v33140,
       maskMove945)]⟩,
     ⟨(blockIndex 77), (blockIndex 153), mark77, mark153, template361, [
       (EN.Certificate.SharedKeys.v32597, maskMove379), (EN.Certificate.SharedKeys.v33206,
       maskMove953)]⟩,
     ⟨(blockIndex 77), (blockIndex 154), mark77, mark154, template361, [
       (EN.Certificate.SharedKeys.v32598, maskMove379), (EN.Certificate.SharedKeys.v33207,
       maskMove953)]⟩,
     ⟨(blockIndex 77), (blockIndex 155), mark77, mark155, template361, [
       (EN.Certificate.SharedKeys.v32604, maskMove379), (EN.Certificate.SharedKeys.v33210,
       maskMove953)]⟩,
     ⟨(blockIndex 77), (blockIndex 156), mark77, mark156, template361, [
       (EN.Certificate.SharedKeys.v32603, maskMove379), (EN.Certificate.SharedKeys.v33209,
       maskMove953)]⟩,
     ⟨(blockIndex 77), (blockIndex 157), mark77, mark157, template361, [
       (EN.Certificate.SharedKeys.v32599, maskMove379), (EN.Certificate.SharedKeys.v33166,
       maskMove953)]⟩,
     ⟨(blockIndex 77), (blockIndex 158), mark77, mark158, template361, [
       (EN.Certificate.SharedKeys.v32600, maskMove379), (EN.Certificate.SharedKeys.v33185,
       maskMove953)]⟩,
     ⟨(blockIndex 77), (blockIndex 159), mark77, mark159, template361, [
       (EN.Certificate.SharedKeys.v32601, maskMove379), (EN.Certificate.SharedKeys.v33193,
       maskMove953)]⟩,
     ⟨(blockIndex 77), (blockIndex 160), mark77, mark160, template362, [
       (EN.Certificate.SharedKeys.v32663, maskMove382), (EN.Certificate.SharedKeys.v33284,
       maskMove955)]⟩,
     ⟨(blockIndex 77), (blockIndex 161), mark77, mark161, template362, [
       (EN.Certificate.SharedKeys.v32664, maskMove382), (EN.Certificate.SharedKeys.v33285,
       maskMove955)]⟩,
     ⟨(blockIndex 77), (blockIndex 162), mark77, mark162, template362, [
       (EN.Certificate.SharedKeys.v32644, maskMove382), (EN.Certificate.SharedKeys.v33233,
       maskMove955)]⟩,
     ⟨(blockIndex 77), (blockIndex 163), mark77, mark163, template362, [
       (EN.Certificate.SharedKeys.v32670, maskMove382), (EN.Certificate.SharedKeys.v33288,
       maskMove955)]⟩,
     ⟨(blockIndex 77), (blockIndex 164), mark77, mark164, template362, [
       (EN.Certificate.SharedKeys.v32669, maskMove382), (EN.Certificate.SharedKeys.v33287,
       maskMove955)]⟩,
     ⟨(blockIndex 77), (blockIndex 165), mark77, mark165, template362, [
       (EN.Certificate.SharedKeys.v32665, maskMove382), (EN.Certificate.SharedKeys.v33244,
       maskMove955)]⟩,
     ⟨(blockIndex 77), (blockIndex 166), mark77, mark166, template362, [
       (EN.Certificate.SharedKeys.v32666, maskMove382), (EN.Certificate.SharedKeys.v33263,
       maskMove955)]⟩,
     ⟨(blockIndex 77), (blockIndex 167), mark77, mark167, template362, [
       (EN.Certificate.SharedKeys.v32667, maskMove382), (EN.Certificate.SharedKeys.v33271,
       maskMove955)]⟩,
     ⟨(blockIndex 77), (blockIndex 168), mark77, mark168, template363, [
       (EN.Certificate.SharedKeys.v28450, maskMove499), (EN.Certificate.SharedKeys.v31382,
       maskMove1073)]⟩,
     ⟨(blockIndex 77), (blockIndex 169), mark77, mark169, template363, [
       (EN.Certificate.SharedKeys.v28443, maskMove499), (EN.Certificate.SharedKeys.v31383,
       maskMove1072)]⟩,
     ⟨(blockIndex 77), (blockIndex 170), mark77, mark170, template363, [
       (EN.Certificate.SharedKeys.v28453, maskMove499), (EN.Certificate.SharedKeys.v31389,
       maskMove1073)]⟩] (by checked_rfl)

end Representatives8864

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8896


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 171), mark77, mark171, template363, [
      (EN.Certificate.SharedKeys.v28451, maskMove499), (EN.Certificate.SharedKeys.v31388,
      maskMove1073)]⟩,
     ⟨(blockIndex 77), (blockIndex 172), mark77, mark172, template363, [
       (EN.Certificate.SharedKeys.v28454, maskMove499), (EN.Certificate.SharedKeys.v31385,
       maskMove1073)]⟩,
     ⟨(blockIndex 77), (blockIndex 173), mark77, mark173, template363, [
       (EN.Certificate.SharedKeys.v28455, maskMove499), (EN.Certificate.SharedKeys.v31386,
       maskMove1073)]⟩,
     ⟨(blockIndex 77), (blockIndex 174), mark77, mark174, template364, [
       (EN.Certificate.SharedKeys.v28560, maskMove502), (EN.Certificate.SharedKeys.v31428,
       maskMove1076)]⟩,
     ⟨(blockIndex 77), (blockIndex 175), mark77, mark175, template364, [
       (EN.Certificate.SharedKeys.v28553, maskMove502), (EN.Certificate.SharedKeys.v31429,
       maskMove1076)]⟩,
     ⟨(blockIndex 77), (blockIndex 176), mark77, mark176, template364, [
       (EN.Certificate.SharedKeys.v28536, maskMove502), (EN.Certificate.SharedKeys.v31409,
       maskMove1076)]⟩,
     ⟨(blockIndex 77), (blockIndex 177), mark77, mark177, template364, [
       (EN.Certificate.SharedKeys.v28563, maskMove502), (EN.Certificate.SharedKeys.v31435,
       maskMove1076)]⟩,
     ⟨(blockIndex 77), (blockIndex 178), mark77, mark178, template364, [
       (EN.Certificate.SharedKeys.v28561, maskMove502), (EN.Certificate.SharedKeys.v31434,
       maskMove1076)]⟩,
     ⟨(blockIndex 77), (blockIndex 179), mark77, mark179, template364, [
       (EN.Certificate.SharedKeys.v28564, maskMove502), (EN.Certificate.SharedKeys.v31431,
       maskMove1076)]⟩,
     ⟨(blockIndex 77), (blockIndex 180), mark77, mark180, template364, [
       (EN.Certificate.SharedKeys.v28565, maskMove502), (EN.Certificate.SharedKeys.v31432,
       maskMove1076)]⟩,
     ⟨(blockIndex 77), (blockIndex 181), mark77, mark181, template365, [
       (EN.Certificate.SharedKeys.v29101, maskMove515), (EN.Certificate.SharedKeys.v31738,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 182), mark77, mark182, template365, [
       (EN.Certificate.SharedKeys.v29093, maskMove515), (EN.Certificate.SharedKeys.v31739,
       maskMove1085)]⟩,
     ⟨(blockIndex 77), (blockIndex 183), mark77, mark183, template365, [
       (EN.Certificate.SharedKeys.v29105, maskMove515), (EN.Certificate.SharedKeys.v31746,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 184), mark77, mark184, template365, [
       (EN.Certificate.SharedKeys.v29103, maskMove515), (EN.Certificate.SharedKeys.v31745,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 185), mark77, mark185, template365, [
       (EN.Certificate.SharedKeys.v29102, maskMove515), (EN.Certificate.SharedKeys.v31740,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 186), mark77, mark186, template365, [
       (EN.Certificate.SharedKeys.v29106, maskMove515), (EN.Certificate.SharedKeys.v31742,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 187), mark77, mark187, template365, [
       (EN.Certificate.SharedKeys.v29107, maskMove515), (EN.Certificate.SharedKeys.v31743,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 188), mark77, mark188, template366, [
       (EN.Certificate.SharedKeys.v29233, maskMove517), (EN.Certificate.SharedKeys.v31792,
       maskMove1089)]⟩,
     ⟨(blockIndex 77), (blockIndex 189), mark77, mark189, template366, [
       (EN.Certificate.SharedKeys.v29225, maskMove517), (EN.Certificate.SharedKeys.v31793,
       maskMove1089)]⟩,
     ⟨(blockIndex 77), (blockIndex 190), mark77, mark190, template366, [
       (EN.Certificate.SharedKeys.v29206, maskMove517), (EN.Certificate.SharedKeys.v31771,
       maskMove1089)]⟩,
     ⟨(blockIndex 77), (blockIndex 191), mark77, mark191, template366, [
       (EN.Certificate.SharedKeys.v29237, maskMove517), (EN.Certificate.SharedKeys.v31800,
       maskMove1089)]⟩,
     ⟨(blockIndex 77), (blockIndex 192), mark77, mark192, template366, [
       (EN.Certificate.SharedKeys.v29235, maskMove517), (EN.Certificate.SharedKeys.v31799,
       maskMove1089)]⟩,
     ⟨(blockIndex 77), (blockIndex 193), mark77, mark193, template366, [
       (EN.Certificate.SharedKeys.v29234, maskMove517), (EN.Certificate.SharedKeys.v31794,
       maskMove1089)]⟩,
     ⟨(blockIndex 77), (blockIndex 194), mark77, mark194, template366, [
       (EN.Certificate.SharedKeys.v29238, maskMove517), (EN.Certificate.SharedKeys.v31796,
       maskMove1089)]⟩,
     ⟨(blockIndex 77), (blockIndex 195), mark77, mark195, template366, [
       (EN.Certificate.SharedKeys.v29239, maskMove517), (EN.Certificate.SharedKeys.v31797,
       maskMove1089)]⟩,
     ⟨(blockIndex 77), (blockIndex 196), mark77, mark196, template367, [
       (EN.Certificate.SharedKeys.v33315, maskMove563), (EN.Certificate.SharedKeys.v33563,
       maskMove1123)]⟩,
     ⟨(blockIndex 77), (blockIndex 197), mark77, mark197, template367, [
       (EN.Certificate.SharedKeys.v33316, maskMove563), (EN.Certificate.SharedKeys.v33564,
       maskMove1123)]⟩,
     ⟨(blockIndex 77), (blockIndex 198), mark77, mark198, template367, [
       (EN.Certificate.SharedKeys.v33321, maskMove563), (EN.Certificate.SharedKeys.v33567,
       maskMove1123)]⟩,
     ⟨(blockIndex 77), (blockIndex 199), mark77, mark199, template367, [
       (EN.Certificate.SharedKeys.v33319, maskMove563), (EN.Certificate.SharedKeys.v33566,
       maskMove1123)]⟩,
     ⟨(blockIndex 77), (blockIndex 200), mark77, mark200, template367, [
       (EN.Certificate.SharedKeys.v33317, maskMove563), (EN.Certificate.SharedKeys.v33542,
       maskMove1123)]⟩,
     ⟨(blockIndex 77), (blockIndex 201), mark77, mark201, template367, [
       (EN.Certificate.SharedKeys.v33309, maskMove564), (EN.Certificate.SharedKeys.v33533,
       maskMove1123)]⟩,
     ⟨(blockIndex 77), (blockIndex 202), mark77, mark202, template367, [
       (EN.Certificate.SharedKeys.v33318, maskMove563), (EN.Certificate.SharedKeys.v33550,
       maskMove1123)]⟩] (by checked_rfl)

end Representatives8896

namespace Representatives8928


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 203), mark77, mark203, template368, [
      (EN.Certificate.SharedKeys.v33353, maskMove566), (EN.Certificate.SharedKeys.v33641,
      maskMove1126)]⟩,
     ⟨(blockIndex 77), (blockIndex 204), mark77, mark204, template368, [
       (EN.Certificate.SharedKeys.v33354, maskMove566), (EN.Certificate.SharedKeys.v33642,
       maskMove1126)]⟩,
     ⟨(blockIndex 77), (blockIndex 205), mark77, mark205, template368, [
       (EN.Certificate.SharedKeys.v33338, maskMove566), (EN.Certificate.SharedKeys.v33590,
       maskMove1126)]⟩,
     ⟨(blockIndex 77), (blockIndex 206), mark77, mark206, template368, [
       (EN.Certificate.SharedKeys.v33359, maskMove566), (EN.Certificate.SharedKeys.v33645,
       maskMove1126)]⟩,
     ⟨(blockIndex 77), (blockIndex 207), mark77, mark207, template368, [
       (EN.Certificate.SharedKeys.v33357, maskMove566), (EN.Certificate.SharedKeys.v33644,
       maskMove1126)]⟩,
     ⟨(blockIndex 77), (blockIndex 208), mark77, mark208, template368, [
       (EN.Certificate.SharedKeys.v33355, maskMove566), (EN.Certificate.SharedKeys.v33620,
       maskMove1126)]⟩,
     ⟨(blockIndex 77), (blockIndex 209), mark77, mark209, template368, [
       (EN.Certificate.SharedKeys.v33347, maskMove567), (EN.Certificate.SharedKeys.v33611,
       maskMove1126)]⟩,
     ⟨(blockIndex 77), (blockIndex 210), mark77, mark210, template368, [
       (EN.Certificate.SharedKeys.v33356, maskMove566), (EN.Certificate.SharedKeys.v33628,
       maskMove1126)]⟩,
     ⟨(blockIndex 77), (blockIndex 211), mark77, mark211, template369, [
       (EN.Certificate.SharedKeys.v33419, maskMove573), (EN.Certificate.SharedKeys.v33719,
       maskMove1136)]⟩,
     ⟨(blockIndex 77), (blockIndex 212), mark77, mark212, template369, [
       (EN.Certificate.SharedKeys.v33420, maskMove573), (EN.Certificate.SharedKeys.v33720,
       maskMove1136)]⟩,
     ⟨(blockIndex 77), (blockIndex 213), mark77, mark213, template369, [
       (EN.Certificate.SharedKeys.v33423, maskMove573), (EN.Certificate.SharedKeys.v33723,
       maskMove1136)]⟩,
     ⟨(blockIndex 77), (blockIndex 214), mark77, mark214, template369, [
       (EN.Certificate.SharedKeys.v33422, maskMove573), (EN.Certificate.SharedKeys.v33722,
       maskMove1136)]⟩,
     ⟨(blockIndex 77), (blockIndex 215), mark77, mark215, template369, [
       (EN.Certificate.SharedKeys.v33379, maskMove573), (EN.Certificate.SharedKeys.v33668,
       maskMove1136)]⟩,
     ⟨(blockIndex 77), (blockIndex 216), mark77, mark216, template369, [
       (EN.Certificate.SharedKeys.v33398, maskMove573), (EN.Certificate.SharedKeys.v33698,
       maskMove1136)]⟩,
     ⟨(blockIndex 77), (blockIndex 217), mark77, mark217, template369, [
       (EN.Certificate.SharedKeys.v33389, maskMove573), (EN.Certificate.SharedKeys.v33689,
       maskMove1136)]⟩,
     ⟨(blockIndex 77), (blockIndex 218), mark77, mark218, template369, [
       (EN.Certificate.SharedKeys.v33406, maskMove573), (EN.Certificate.SharedKeys.v33706,
       maskMove1136)]⟩,
     ⟨(blockIndex 77), (blockIndex 219), mark77, mark219, template370, [
       (EN.Certificate.SharedKeys.v33497, maskMove575), (EN.Certificate.SharedKeys.v33810,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 220), mark77, mark220, template370, [
       (EN.Certificate.SharedKeys.v33498, maskMove575), (EN.Certificate.SharedKeys.v33811,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 221), mark77, mark221, template370, [
       (EN.Certificate.SharedKeys.v33446, maskMove575), (EN.Certificate.SharedKeys.v33747,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 222), mark77, mark222, template370, [
       (EN.Certificate.SharedKeys.v33501, maskMove575), (EN.Certificate.SharedKeys.v33814,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 223), mark77, mark223, template370, [
       (EN.Certificate.SharedKeys.v33500, maskMove575), (EN.Certificate.SharedKeys.v33813,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 224), mark77, mark224, template370, [
       (EN.Certificate.SharedKeys.v33457, maskMove575), (EN.Certificate.SharedKeys.v33759,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 225), mark77, mark225, template370, [
       (EN.Certificate.SharedKeys.v33476, maskMove575), (EN.Certificate.SharedKeys.v33789,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 226), mark77, mark226, template370, [
       (EN.Certificate.SharedKeys.v33467, maskMove575), (EN.Certificate.SharedKeys.v33780,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 227), mark77, mark227, template370, [
       (EN.Certificate.SharedKeys.v33484, maskMove575), (EN.Certificate.SharedKeys.v33797,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 78), mark78, mark78, template353, [
       (EN.Certificate.SharedKeys.v19742, maskMove217), (EN.Certificate.SharedKeys.v23346,
       maskMove787)]⟩,
     ⟨(blockIndex 78), (blockIndex 79), mark78, mark79, template353, [
       (EN.Certificate.SharedKeys.v19729, maskMove218), (EN.Certificate.SharedKeys.v23331,
       maskMove788)]⟩,
     ⟨(blockIndex 78), (blockIndex 80), mark78, mark80, template353, [
       (EN.Certificate.SharedKeys.v19745, maskMove217), (EN.Certificate.SharedKeys.v23349,
       maskMove787)]⟩,
     ⟨(blockIndex 78), (blockIndex 81), mark78, mark81, template353, [
       (EN.Certificate.SharedKeys.v19743, maskMove217), (EN.Certificate.SharedKeys.v23348,
       maskMove787)]⟩,
     ⟨(blockIndex 78), (blockIndex 82), mark78, mark82, template353, [
       (EN.Certificate.SharedKeys.v19744, maskMove218), (EN.Certificate.SharedKeys.v23347,
       maskMove788)]⟩,
     ⟨(blockIndex 78), (blockIndex 83), mark78, mark83, template353, [
       (EN.Certificate.SharedKeys.v19746, maskMove218), (EN.Certificate.SharedKeys.v23351,
       maskMove788)]⟩,
     ⟨(blockIndex 78), (blockIndex 84), mark78, mark84, template354, [
       (EN.Certificate.SharedKeys.v26063, maskMove226), (EN.Certificate.SharedKeys.v30493,
       maskMove796)]⟩] (by checked_rfl)

end Representatives8928

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives8960


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 85), mark78, mark85, template354, [
      (EN.Certificate.SharedKeys.v26078, maskMove226), (EN.Certificate.SharedKeys.v30498,
      maskMove796)]⟩,
     ⟨(blockIndex 78), (blockIndex 86), mark78, mark86, template354, [
       (EN.Certificate.SharedKeys.v26082, maskMove226), (EN.Certificate.SharedKeys.v30501,
       maskMove796)]⟩,
     ⟨(blockIndex 78), (blockIndex 87), mark78, mark87, template354, [
       (EN.Certificate.SharedKeys.v26079, maskMove226), (EN.Certificate.SharedKeys.v30500,
       maskMove796)]⟩,
     ⟨(blockIndex 78), (blockIndex 88), mark78, mark88, template354, [
       (EN.Certificate.SharedKeys.v26084, maskMove226), (EN.Certificate.SharedKeys.v30501,
       maskMove797)]⟩,
     ⟨(blockIndex 78), (blockIndex 89), mark78, mark89, template354, [
       (EN.Certificate.SharedKeys.v26080, maskMove226), (EN.Certificate.SharedKeys.v30500,
       maskMove797)]⟩,
     ⟨(blockIndex 78), (blockIndex 90), mark78, mark90, template355, [
       (EN.Certificate.SharedKeys.v26285, maskMove230), (EN.Certificate.SharedKeys.v30541,
       maskMove800)]⟩,
     ⟨(blockIndex 78), (blockIndex 91), mark78, mark91, template355, [
       (EN.Certificate.SharedKeys.v26298, maskMove229), (EN.Certificate.SharedKeys.v30549,
       maskMove800)]⟩,
     ⟨(blockIndex 78), (blockIndex 92), mark78, mark92, template355, [
       (EN.Certificate.SharedKeys.v26285, maskMove229), (EN.Certificate.SharedKeys.v30522,
       maskMove800)]⟩,
     ⟨(blockIndex 78), (blockIndex 93), mark78, mark93, template355, [
       (EN.Certificate.SharedKeys.v26300, maskMove229), (EN.Certificate.SharedKeys.v30555,
       maskMove800)]⟩,
     ⟨(blockIndex 78), (blockIndex 94), mark78, mark94, template355, [
       (EN.Certificate.SharedKeys.v26299, maskMove229), (EN.Certificate.SharedKeys.v30554,
       maskMove800)]⟩,
     ⟨(blockIndex 78), (blockIndex 95), mark78, mark95, template355, [
       (EN.Certificate.SharedKeys.v26302, maskMove229), (EN.Certificate.SharedKeys.v30552,
       maskMove800)]⟩,
     ⟨(blockIndex 78), (blockIndex 96), mark78, mark96, template355, [
       (EN.Certificate.SharedKeys.v26300, maskMove230), (EN.Certificate.SharedKeys.v30551,
       maskMove800)]⟩,
     ⟨(blockIndex 78), (blockIndex 97), mark78, mark97, template356, [
       (EN.Certificate.SharedKeys.v26985, maskMove239), (EN.Certificate.SharedKeys.v30984,
       maskMove810)]⟩,
     ⟨(blockIndex 78), (blockIndex 98), mark78, mark98, template356, [
       (EN.Certificate.SharedKeys.v26993, maskMove239), (EN.Certificate.SharedKeys.v30990,
       maskMove810)]⟩,
     ⟨(blockIndex 78), (blockIndex 99), mark78, mark99, template356, [
       (EN.Certificate.SharedKeys.v26995, maskMove239), (EN.Certificate.SharedKeys.v30994,
       maskMove810)]⟩,
     ⟨(blockIndex 78), (blockIndex 100), mark78, mark100, template356, [
       (EN.Certificate.SharedKeys.v26994, maskMove239), (EN.Certificate.SharedKeys.v30993,
       maskMove810)]⟩,
     ⟨(blockIndex 78), (blockIndex 101), mark78, mark101, template356, [
       (EN.Certificate.SharedKeys.v26994, maskMove240), (EN.Certificate.SharedKeys.v30991,
       maskMove810)]⟩,
     ⟨(blockIndex 78), (blockIndex 102), mark78, mark102, template356, [
       (EN.Certificate.SharedKeys.v26997, maskMove240), (EN.Certificate.SharedKeys.v30994,
       maskMove811)]⟩,
     ⟨(blockIndex 78), (blockIndex 103), mark78, mark103, template356, [
       (EN.Certificate.SharedKeys.v26996, maskMove239), (EN.Certificate.SharedKeys.v30993,
       maskMove811)]⟩,
     ⟨(blockIndex 78), (blockIndex 104), mark78, mark104, template357, [
       (EN.Certificate.SharedKeys.v27074, maskMove242), (EN.Certificate.SharedKeys.v31041,
       maskMove814)]⟩,
     ⟨(blockIndex 78), (blockIndex 105), mark78, mark105, template357, [
       (EN.Certificate.SharedKeys.v27082, maskMove242), (EN.Certificate.SharedKeys.v31050,
       maskMove814)]⟩,
     ⟨(blockIndex 78), (blockIndex 106), mark78, mark106, template357, [
       (EN.Certificate.SharedKeys.v27055, maskMove242), (EN.Certificate.SharedKeys.v31020,
       maskMove814)]⟩,
     ⟨(blockIndex 78), (blockIndex 107), mark78, mark107, template357, [
       (EN.Certificate.SharedKeys.v27086, maskMove242), (EN.Certificate.SharedKeys.v31057,
       maskMove814)]⟩,
     ⟨(blockIndex 78), (blockIndex 108), mark78, mark108, template357, [
       (EN.Certificate.SharedKeys.v27084, maskMove242), (EN.Certificate.SharedKeys.v31056,
       maskMove814)]⟩,
     ⟨(blockIndex 78), (blockIndex 109), mark78, mark109, template357, [
       (EN.Certificate.SharedKeys.v27083, maskMove242), (EN.Certificate.SharedKeys.v31051,
       maskMove814)]⟩,
     ⟨(blockIndex 78), (blockIndex 110), mark78, mark110, template357, [
       (EN.Certificate.SharedKeys.v27088, maskMove242), (EN.Certificate.SharedKeys.v31054,
       maskMove814)]⟩,
     ⟨(blockIndex 78), (blockIndex 111), mark78, mark111, template357, [
       (EN.Certificate.SharedKeys.v27087, maskMove242), (EN.Certificate.SharedKeys.v31053,
       maskMove814)]⟩,
     ⟨(blockIndex 78), (blockIndex 133), mark78, mark133, template358, [
       (EN.Certificate.SharedKeys.v25381, maskMove350), (EN.Certificate.SharedKeys.v29024,
       maskMove927)]⟩,
     ⟨(blockIndex 78), (blockIndex 134), mark78, mark134, template358, [
       (EN.Certificate.SharedKeys.v25380, maskMove350), (EN.Certificate.SharedKeys.v29023,
       maskMove927)]⟩,
     ⟨(blockIndex 78), (blockIndex 135), mark78, mark135, template358, [
       (EN.Certificate.SharedKeys.v25364, maskMove350), (EN.Certificate.SharedKeys.v29005,
       maskMove927)]⟩,
     ⟨(blockIndex 78), (blockIndex 137), mark78, mark137, template358, [
       (EN.Certificate.SharedKeys.v25382, maskMove350), (EN.Certificate.SharedKeys.v29025,
       maskMove927)]⟩,
     ⟨(blockIndex 78), (blockIndex 138), mark78, mark138, template358, [
       (EN.Certificate.SharedKeys.v25376, maskMove351), (EN.Certificate.SharedKeys.v29018,
       maskMove928)]⟩] (by checked_rfl)

end Representatives8960

namespace Representatives8992


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 139), mark78, mark139, template358, [
      (EN.Certificate.SharedKeys.v25384, maskMove350), (EN.Certificate.SharedKeys.v29028,
      maskMove927)]⟩,
     ⟨(blockIndex 78), (blockIndex 140), mark78, mark140, template359, [
       (EN.Certificate.SharedKeys.v32138, maskMove363), (EN.Certificate.SharedKeys.v33096,
       maskMove942)]⟩,
     ⟨(blockIndex 78), (blockIndex 141), mark78, mark141, template359, [
       (EN.Certificate.SharedKeys.v32142, maskMove363), (EN.Certificate.SharedKeys.v33103,
       maskMove942)]⟩,
     ⟨(blockIndex 78), (blockIndex 142), mark78, mark142, template359, [
       (EN.Certificate.SharedKeys.v32131, maskMove364), (EN.Certificate.SharedKeys.v33107,
       maskMove942)]⟩,
     ⟨(blockIndex 78), (blockIndex 143), mark78, mark143, template359, [
       (EN.Certificate.SharedKeys.v32146, maskMove363), (EN.Certificate.SharedKeys.v33106,
       maskMove942)]⟩,
     ⟨(blockIndex 78), (blockIndex 144), mark78, mark144, template359, [
       (EN.Certificate.SharedKeys.v32143, maskMove364), (EN.Certificate.SharedKeys.v33098,
       maskMove943)]⟩,
     ⟨(blockIndex 78), (blockIndex 145), mark78, mark145, template359, [
       (EN.Certificate.SharedKeys.v32144, maskMove363), (EN.Certificate.SharedKeys.v33104,
       maskMove942)]⟩,
     ⟨(blockIndex 78), (blockIndex 146), mark78, mark146, template360, [
       (EN.Certificate.SharedKeys.v32175, maskMove369), (EN.Certificate.SharedKeys.v33138,
       maskMove945)]⟩,
     ⟨(blockIndex 78), (blockIndex 147), mark78, mark147, template360, [
       (EN.Certificate.SharedKeys.v32182, maskMove369), (EN.Certificate.SharedKeys.v33145,
       maskMove945)]⟩,
     ⟨(blockIndex 78), (blockIndex 148), mark78, mark148, template360, [
       (EN.Certificate.SharedKeys.v32158, maskMove369), (EN.Certificate.SharedKeys.v33122,
       maskMove945)]⟩,
     ⟨(blockIndex 78), (blockIndex 149), mark78, mark149, template360, [
       (EN.Certificate.SharedKeys.v32187, maskMove369), (EN.Certificate.SharedKeys.v33149,
       maskMove945)]⟩,
     ⟨(blockIndex 78), (blockIndex 150), mark78, mark150, template360, [
       (EN.Certificate.SharedKeys.v32186, maskMove369), (EN.Certificate.SharedKeys.v33148,
       maskMove945)]⟩,
     ⟨(blockIndex 78), (blockIndex 151), mark78, mark151, template360, [
       (EN.Certificate.SharedKeys.v32183, maskMove369), (EN.Certificate.SharedKeys.v33140,
       maskMove946)]⟩,
     ⟨(blockIndex 78), (blockIndex 152), mark78, mark152, template360, [
       (EN.Certificate.SharedKeys.v32184, maskMove369), (EN.Certificate.SharedKeys.v33146,
       maskMove945)]⟩,
     ⟨(blockIndex 78), (blockIndex 153), mark78, mark153, template361, [
       (EN.Certificate.SharedKeys.v32598, maskMove379), (EN.Certificate.SharedKeys.v33207,
       maskMove953)]⟩,
     ⟨(blockIndex 78), (blockIndex 154), mark78, mark154, template361, [
       (EN.Certificate.SharedKeys.v32606, maskMove379), (EN.Certificate.SharedKeys.v33212,
       maskMove953)]⟩,
     ⟨(blockIndex 78), (blockIndex 155), mark78, mark155, template361, [
       (EN.Certificate.SharedKeys.v32612, maskMove379), (EN.Certificate.SharedKeys.v33215,
       maskMove953)]⟩,
     ⟨(blockIndex 78), (blockIndex 156), mark78, mark156, template361, [
       (EN.Certificate.SharedKeys.v32611, maskMove379), (EN.Certificate.SharedKeys.v33214,
       maskMove953)]⟩,
     ⟨(blockIndex 78), (blockIndex 157), mark78, mark157, template361, [
       (EN.Certificate.SharedKeys.v32607, maskMove379), (EN.Certificate.SharedKeys.v33167,
       maskMove953)]⟩,
     ⟨(blockIndex 78), (blockIndex 158), mark78, mark158, template361, [
       (EN.Certificate.SharedKeys.v32608, maskMove379), (EN.Certificate.SharedKeys.v33186,
       maskMove953)]⟩,
     ⟨(blockIndex 78), (blockIndex 159), mark78, mark159, template361, [
       (EN.Certificate.SharedKeys.v32609, maskMove379), (EN.Certificate.SharedKeys.v33194,
       maskMove953)]⟩,
     ⟨(blockIndex 78), (blockIndex 160), mark78, mark160, template362, [
       (EN.Certificate.SharedKeys.v32664, maskMove382), (EN.Certificate.SharedKeys.v33285,
       maskMove955)]⟩,
     ⟨(blockIndex 78), (blockIndex 161), mark78, mark161, template362, [
       (EN.Certificate.SharedKeys.v32672, maskMove382), (EN.Certificate.SharedKeys.v33290,
       maskMove955)]⟩,
     ⟨(blockIndex 78), (blockIndex 162), mark78, mark162, template362, [
       (EN.Certificate.SharedKeys.v32645, maskMove382), (EN.Certificate.SharedKeys.v33234,
       maskMove955)]⟩,
     ⟨(blockIndex 78), (blockIndex 163), mark78, mark163, template362, [
       (EN.Certificate.SharedKeys.v32678, maskMove382), (EN.Certificate.SharedKeys.v33293,
       maskMove955)]⟩,
     ⟨(blockIndex 78), (blockIndex 164), mark78, mark164, template362, [
       (EN.Certificate.SharedKeys.v32677, maskMove382), (EN.Certificate.SharedKeys.v33292,
       maskMove955)]⟩,
     ⟨(blockIndex 78), (blockIndex 165), mark78, mark165, template362, [
       (EN.Certificate.SharedKeys.v32673, maskMove382), (EN.Certificate.SharedKeys.v33245,
       maskMove955)]⟩,
     ⟨(blockIndex 78), (blockIndex 166), mark78, mark166, template362, [
       (EN.Certificate.SharedKeys.v32674, maskMove382), (EN.Certificate.SharedKeys.v33264,
       maskMove955)]⟩,
     ⟨(blockIndex 78), (blockIndex 167), mark78, mark167, template362, [
       (EN.Certificate.SharedKeys.v32675, maskMove382), (EN.Certificate.SharedKeys.v33272,
       maskMove955)]⟩,
     ⟨(blockIndex 78), (blockIndex 168), mark78, mark168, template363, [
       (EN.Certificate.SharedKeys.v28443, maskMove499), (EN.Certificate.SharedKeys.v31383,
       maskMove1072)]⟩,
     ⟨(blockIndex 78), (blockIndex 169), mark78, mark169, template363, [
       (EN.Certificate.SharedKeys.v28442, maskMove499), (EN.Certificate.SharedKeys.v31382,
       maskMove1072)]⟩,
     ⟨(blockIndex 78), (blockIndex 170), mark78, mark170, template363, [
       (EN.Certificate.SharedKeys.v28446, maskMove499), (EN.Certificate.SharedKeys.v31386,
       maskMove1072)]⟩] (by checked_rfl)

end Representatives8992

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9024


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 171), mark78, mark171, template363, [
      (EN.Certificate.SharedKeys.v28444, maskMove499), (EN.Certificate.SharedKeys.v31385,
      maskMove1072)]⟩,
     ⟨(blockIndex 78), (blockIndex 172), mark78, mark172, template363, [
       (EN.Certificate.SharedKeys.v28447, maskMove499), (EN.Certificate.SharedKeys.v31388,
       maskMove1072)]⟩,
     ⟨(blockIndex 78), (blockIndex 173), mark78, mark173, template363, [
       (EN.Certificate.SharedKeys.v28448, maskMove499), (EN.Certificate.SharedKeys.v31389,
       maskMove1072)]⟩,
     ⟨(blockIndex 78), (blockIndex 174), mark78, mark174, template364, [
       (EN.Certificate.SharedKeys.v28553, maskMove502), (EN.Certificate.SharedKeys.v31429,
       maskMove1076)]⟩,
     ⟨(blockIndex 78), (blockIndex 175), mark78, mark175, template364, [
       (EN.Certificate.SharedKeys.v28552, maskMove502), (EN.Certificate.SharedKeys.v31437,
       maskMove1076)]⟩,
     ⟨(blockIndex 78), (blockIndex 176), mark78, mark176, template364, [
       (EN.Certificate.SharedKeys.v28535, maskMove502), (EN.Certificate.SharedKeys.v31410,
       maskMove1076)]⟩,
     ⟨(blockIndex 78), (blockIndex 177), mark78, mark177, template364, [
       (EN.Certificate.SharedKeys.v28556, maskMove502), (EN.Certificate.SharedKeys.v31443,
       maskMove1076)]⟩,
     ⟨(blockIndex 78), (blockIndex 178), mark78, mark178, template364, [
       (EN.Certificate.SharedKeys.v28554, maskMove502), (EN.Certificate.SharedKeys.v31442,
       maskMove1076)]⟩,
     ⟨(blockIndex 78), (blockIndex 179), mark78, mark179, template364, [
       (EN.Certificate.SharedKeys.v28557, maskMove502), (EN.Certificate.SharedKeys.v31439,
       maskMove1076)]⟩,
     ⟨(blockIndex 78), (blockIndex 180), mark78, mark180, template364, [
       (EN.Certificate.SharedKeys.v28558, maskMove502), (EN.Certificate.SharedKeys.v31440,
       maskMove1076)]⟩,
     ⟨(blockIndex 78), (blockIndex 181), mark78, mark181, template365, [
       (EN.Certificate.SharedKeys.v29093, maskMove515), (EN.Certificate.SharedKeys.v31739,
       maskMove1085)]⟩,
     ⟨(blockIndex 78), (blockIndex 182), mark78, mark182, template365, [
       (EN.Certificate.SharedKeys.v29092, maskMove515), (EN.Certificate.SharedKeys.v31738,
       maskMove1085)]⟩,
     ⟨(blockIndex 78), (blockIndex 183), mark78, mark183, template365, [
       (EN.Certificate.SharedKeys.v29097, maskMove515), (EN.Certificate.SharedKeys.v31743,
       maskMove1085)]⟩,
     ⟨(blockIndex 78), (blockIndex 184), mark78, mark184, template365, [
       (EN.Certificate.SharedKeys.v29095, maskMove515), (EN.Certificate.SharedKeys.v31742,
       maskMove1085)]⟩,
     ⟨(blockIndex 78), (blockIndex 185), mark78, mark185, template365, [
       (EN.Certificate.SharedKeys.v29094, maskMove515), (EN.Certificate.SharedKeys.v31740,
       maskMove1085)]⟩,
     ⟨(blockIndex 78), (blockIndex 186), mark78, mark186, template365, [
       (EN.Certificate.SharedKeys.v29098, maskMove515), (EN.Certificate.SharedKeys.v31745,
       maskMove1085)]⟩,
     ⟨(blockIndex 78), (blockIndex 187), mark78, mark187, template365, [
       (EN.Certificate.SharedKeys.v29099, maskMove515), (EN.Certificate.SharedKeys.v31746,
       maskMove1085)]⟩,
     ⟨(blockIndex 78), (blockIndex 188), mark78, mark188, template366, [
       (EN.Certificate.SharedKeys.v29225, maskMove517), (EN.Certificate.SharedKeys.v31793,
       maskMove1089)]⟩,
     ⟨(blockIndex 78), (blockIndex 189), mark78, mark189, template366, [
       (EN.Certificate.SharedKeys.v29224, maskMove517), (EN.Certificate.SharedKeys.v31802,
       maskMove1089)]⟩,
     ⟨(blockIndex 78), (blockIndex 190), mark78, mark190, template366, [
       (EN.Certificate.SharedKeys.v29205, maskMove517), (EN.Certificate.SharedKeys.v31772,
       maskMove1089)]⟩,
     ⟨(blockIndex 78), (blockIndex 191), mark78, mark191, template366, [
       (EN.Certificate.SharedKeys.v29229, maskMove517), (EN.Certificate.SharedKeys.v31809,
       maskMove1089)]⟩,
     ⟨(blockIndex 78), (blockIndex 192), mark78, mark192, template366, [
       (EN.Certificate.SharedKeys.v29227, maskMove517), (EN.Certificate.SharedKeys.v31808,
       maskMove1089)]⟩,
     ⟨(blockIndex 78), (blockIndex 193), mark78, mark193, template366, [
       (EN.Certificate.SharedKeys.v29226, maskMove517), (EN.Certificate.SharedKeys.v31803,
       maskMove1089)]⟩,
     ⟨(blockIndex 78), (blockIndex 194), mark78, mark194, template366, [
       (EN.Certificate.SharedKeys.v29230, maskMove517), (EN.Certificate.SharedKeys.v31805,
       maskMove1089)]⟩,
     ⟨(blockIndex 78), (blockIndex 195), mark78, mark195, template366, [
       (EN.Certificate.SharedKeys.v29231, maskMove517), (EN.Certificate.SharedKeys.v31806,
       maskMove1089)]⟩,
     ⟨(blockIndex 78), (blockIndex 196), mark78, mark196, template367, [
       (EN.Certificate.SharedKeys.v33316, maskMove563), (EN.Certificate.SharedKeys.v33564,
       maskMove1123)]⟩,
     ⟨(blockIndex 78), (blockIndex 197), mark78, mark197, template367, [
       (EN.Certificate.SharedKeys.v33323, maskMove563), (EN.Certificate.SharedKeys.v33569,
       maskMove1123)]⟩,
     ⟨(blockIndex 78), (blockIndex 198), mark78, mark198, template367, [
       (EN.Certificate.SharedKeys.v33327, maskMove563), (EN.Certificate.SharedKeys.v33572,
       maskMove1123)]⟩,
     ⟨(blockIndex 78), (blockIndex 199), mark78, mark199, template367, [
       (EN.Certificate.SharedKeys.v33325, maskMove563), (EN.Certificate.SharedKeys.v33571,
       maskMove1123)]⟩,
     ⟨(blockIndex 78), (blockIndex 200), mark78, mark200, template367, [
       (EN.Certificate.SharedKeys.v33318, maskMove564), (EN.Certificate.SharedKeys.v33543,
       maskMove1123)]⟩,
     ⟨(blockIndex 78), (blockIndex 201), mark78, mark201, template367, [
       (EN.Certificate.SharedKeys.v33310, maskMove564), (EN.Certificate.SharedKeys.v33534,
       maskMove1123)]⟩,
     ⟨(blockIndex 78), (blockIndex 202), mark78, mark202, template367, [
       (EN.Certificate.SharedKeys.v33324, maskMove563), (EN.Certificate.SharedKeys.v33551,
       maskMove1123)]⟩] (by checked_rfl)

end Representatives9024

namespace Representatives9056


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 78), (blockIndex 203), mark78, mark203, template368, [
      (EN.Certificate.SharedKeys.v33354, maskMove566), (EN.Certificate.SharedKeys.v33642,
      maskMove1126)]⟩,
     ⟨(blockIndex 78), (blockIndex 204), mark78, mark204, template368, [
       (EN.Certificate.SharedKeys.v33361, maskMove566), (EN.Certificate.SharedKeys.v33647,
       maskMove1126)]⟩,
     ⟨(blockIndex 78), (blockIndex 205), mark78, mark205, template368, [
       (EN.Certificate.SharedKeys.v33339, maskMove566), (EN.Certificate.SharedKeys.v33591,
       maskMove1126)]⟩,
     ⟨(blockIndex 78), (blockIndex 206), mark78, mark206, template368, [
       (EN.Certificate.SharedKeys.v33365, maskMove566), (EN.Certificate.SharedKeys.v33650,
       maskMove1126)]⟩,
     ⟨(blockIndex 78), (blockIndex 207), mark78, mark207, template368, [
       (EN.Certificate.SharedKeys.v33363, maskMove566), (EN.Certificate.SharedKeys.v33649,
       maskMove1126)]⟩,
     ⟨(blockIndex 78), (blockIndex 208), mark78, mark208, template368, [
       (EN.Certificate.SharedKeys.v33356, maskMove567), (EN.Certificate.SharedKeys.v33621,
       maskMove1126)]⟩,
     ⟨(blockIndex 78), (blockIndex 209), mark78, mark209, template368, [
       (EN.Certificate.SharedKeys.v33348, maskMove567), (EN.Certificate.SharedKeys.v33612,
       maskMove1126)]⟩,
     ⟨(blockIndex 78), (blockIndex 210), mark78, mark210, template368, [
       (EN.Certificate.SharedKeys.v33362, maskMove566), (EN.Certificate.SharedKeys.v33629,
       maskMove1126)]⟩,
     ⟨(blockIndex 78), (blockIndex 211), mark78, mark211, template369, [
       (EN.Certificate.SharedKeys.v33420, maskMove573), (EN.Certificate.SharedKeys.v33720,
       maskMove1136)]⟩,
     ⟨(blockIndex 78), (blockIndex 212), mark78, mark212, template369, [
       (EN.Certificate.SharedKeys.v33425, maskMove573), (EN.Certificate.SharedKeys.v33725,
       maskMove1136)]⟩,
     ⟨(blockIndex 78), (blockIndex 213), mark78, mark213, template369, [
       (EN.Certificate.SharedKeys.v33428, maskMove573), (EN.Certificate.SharedKeys.v33728,
       maskMove1136)]⟩,
     ⟨(blockIndex 78), (blockIndex 214), mark78, mark214, template369, [
       (EN.Certificate.SharedKeys.v33427, maskMove573), (EN.Certificate.SharedKeys.v33727,
       maskMove1136)]⟩,
     ⟨(blockIndex 78), (blockIndex 215), mark78, mark215, template369, [
       (EN.Certificate.SharedKeys.v33380, maskMove573), (EN.Certificate.SharedKeys.v33669,
       maskMove1136)]⟩,
     ⟨(blockIndex 78), (blockIndex 216), mark78, mark216, template369, [
       (EN.Certificate.SharedKeys.v33399, maskMove573), (EN.Certificate.SharedKeys.v33699,
       maskMove1136)]⟩,
     ⟨(blockIndex 78), (blockIndex 217), mark78, mark217, template369, [
       (EN.Certificate.SharedKeys.v33390, maskMove573), (EN.Certificate.SharedKeys.v33690,
       maskMove1136)]⟩,
     ⟨(blockIndex 78), (blockIndex 218), mark78, mark218, template369, [
       (EN.Certificate.SharedKeys.v33407, maskMove573), (EN.Certificate.SharedKeys.v33707,
       maskMove1136)]⟩,
     ⟨(blockIndex 78), (blockIndex 219), mark78, mark219, template370, [
       (EN.Certificate.SharedKeys.v33498, maskMove575), (EN.Certificate.SharedKeys.v33811,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 220), mark78, mark220, template370, [
       (EN.Certificate.SharedKeys.v33503, maskMove575), (EN.Certificate.SharedKeys.v33816,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 221), mark78, mark221, template370, [
       (EN.Certificate.SharedKeys.v33447, maskMove575), (EN.Certificate.SharedKeys.v33748,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 222), mark78, mark222, template370, [
       (EN.Certificate.SharedKeys.v33506, maskMove575), (EN.Certificate.SharedKeys.v33819,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 223), mark78, mark223, template370, [
       (EN.Certificate.SharedKeys.v33505, maskMove575), (EN.Certificate.SharedKeys.v33818,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 224), mark78, mark224, template370, [
       (EN.Certificate.SharedKeys.v33458, maskMove575), (EN.Certificate.SharedKeys.v33760,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 225), mark78, mark225, template370, [
       (EN.Certificate.SharedKeys.v33477, maskMove575), (EN.Certificate.SharedKeys.v33790,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 226), mark78, mark226, template370, [
       (EN.Certificate.SharedKeys.v33468, maskMove575), (EN.Certificate.SharedKeys.v33781,
       maskMove1139)]⟩,
     ⟨(blockIndex 78), (blockIndex 227), mark78, mark227, template370, [
       (EN.Certificate.SharedKeys.v33485, maskMove575), (EN.Certificate.SharedKeys.v33798,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 79), mark79, mark79, template353, [
       (EN.Certificate.SharedKeys.v19727, maskMove217), (EN.Certificate.SharedKeys.v23329,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 80), mark79, mark80, template353, [
       (EN.Certificate.SharedKeys.v19733, maskMove217), (EN.Certificate.SharedKeys.v23335,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 81), mark79, mark81, template353, [
       (EN.Certificate.SharedKeys.v19730, maskMove217), (EN.Certificate.SharedKeys.v23334,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 82), mark79, mark82, template353, [
       (EN.Certificate.SharedKeys.v19732, maskMove217), (EN.Certificate.SharedKeys.v23333,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 83), mark79, mark83, template353, [
       (EN.Certificate.SharedKeys.v19735, maskMove217), (EN.Certificate.SharedKeys.v23338,
       maskMove787)]⟩,
     ⟨(blockIndex 79), (blockIndex 84), mark79, mark84, template354, [
       (EN.Certificate.SharedKeys.v26062, maskMove226), (EN.Certificate.SharedKeys.v30486,
       maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 85), mark79, mark85, template354, [
       (EN.Certificate.SharedKeys.v26071, maskMove226), (EN.Certificate.SharedKeys.v30487,
       maskMove796)]⟩] (by checked_rfl)

end Representatives9056

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9088


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 86), mark79, mark86, template354, [
      (EN.Certificate.SharedKeys.v26075, maskMove226), (EN.Certificate.SharedKeys.v30490,
      maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 87), mark79, mark87, template354, [
       (EN.Certificate.SharedKeys.v26072, maskMove226), (EN.Certificate.SharedKeys.v30489,
       maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 88), mark79, mark88, template354, [
       (EN.Certificate.SharedKeys.v26077, maskMove226), (EN.Certificate.SharedKeys.v30490,
       maskMove797)]⟩,
     ⟨(blockIndex 79), (blockIndex 89), mark79, mark89, template354, [
       (EN.Certificate.SharedKeys.v26073, maskMove226), (EN.Certificate.SharedKeys.v30489,
       maskMove797)]⟩,
     ⟨(blockIndex 79), (blockIndex 90), mark79, mark90, template355, [
       (EN.Certificate.SharedKeys.v26284, maskMove230), (EN.Certificate.SharedKeys.v30531,
       maskMove800)]⟩,
     ⟨(blockIndex 79), (blockIndex 91), mark79, mark91, template355, [
       (EN.Certificate.SharedKeys.v26293, maskMove229), (EN.Certificate.SharedKeys.v30532,
       maskMove800)]⟩,
     ⟨(blockIndex 79), (blockIndex 92), mark79, mark92, template355, [
       (EN.Certificate.SharedKeys.v26284, maskMove229), (EN.Certificate.SharedKeys.v30520,
       maskMove800)]⟩,
     ⟨(blockIndex 79), (blockIndex 93), mark79, mark93, template355, [
       (EN.Certificate.SharedKeys.v26295, maskMove229), (EN.Certificate.SharedKeys.v30538,
       maskMove800)]⟩,
     ⟨(blockIndex 79), (blockIndex 94), mark79, mark94, template355, [
       (EN.Certificate.SharedKeys.v26294, maskMove229), (EN.Certificate.SharedKeys.v30537,
       maskMove800)]⟩,
     ⟨(blockIndex 79), (blockIndex 95), mark79, mark95, template355, [
       (EN.Certificate.SharedKeys.v26297, maskMove229), (EN.Certificate.SharedKeys.v30535,
       maskMove800)]⟩,
     ⟨(blockIndex 79), (blockIndex 96), mark79, mark96, template355, [
       (EN.Certificate.SharedKeys.v26295, maskMove230), (EN.Certificate.SharedKeys.v30534,
       maskMove800)]⟩,
     ⟨(blockIndex 79), (blockIndex 97), mark79, mark97, template356, [
       (EN.Certificate.SharedKeys.v26984, maskMove239), (EN.Certificate.SharedKeys.v30976,
       maskMove810)]⟩,
     ⟨(blockIndex 79), (blockIndex 98), mark79, mark98, template356, [
       (EN.Certificate.SharedKeys.v26985, maskMove240), (EN.Certificate.SharedKeys.v30977,
       maskMove810)]⟩,
     ⟨(blockIndex 79), (blockIndex 99), mark79, mark99, template356, [
       (EN.Certificate.SharedKeys.v26989, maskMove240), (EN.Certificate.SharedKeys.v30981,
       maskMove810)]⟩,
     ⟨(blockIndex 79), (blockIndex 100), mark79, mark100, template356, [
       (EN.Certificate.SharedKeys.v26987, maskMove240), (EN.Certificate.SharedKeys.v30980,
       maskMove810)]⟩,
     ⟨(blockIndex 79), (blockIndex 101), mark79, mark101, template356, [
       (EN.Certificate.SharedKeys.v26986, maskMove240), (EN.Certificate.SharedKeys.v30978,
       maskMove810)]⟩,
     ⟨(blockIndex 79), (blockIndex 102), mark79, mark102, template356, [
       (EN.Certificate.SharedKeys.v26991, maskMove240), (EN.Certificate.SharedKeys.v30981,
       maskMove811)]⟩,
     ⟨(blockIndex 79), (blockIndex 103), mark79, mark103, template356, [
       (EN.Certificate.SharedKeys.v26990, maskMove240), (EN.Certificate.SharedKeys.v30980,
       maskMove811)]⟩,
     ⟨(blockIndex 79), (blockIndex 104), mark79, mark104, template357, [
       (EN.Certificate.SharedKeys.v27064, maskMove242), (EN.Certificate.SharedKeys.v31030,
       maskMove814)]⟩,
     ⟨(blockIndex 79), (blockIndex 105), mark79, mark105, template357, [
       (EN.Certificate.SharedKeys.v27065, maskMove242), (EN.Certificate.SharedKeys.v31031,
       maskMove814)]⟩,
     ⟨(blockIndex 79), (blockIndex 106), mark79, mark106, template357, [
       (EN.Certificate.SharedKeys.v27053, maskMove242), (EN.Certificate.SharedKeys.v31018,
       maskMove814)]⟩,
     ⟨(blockIndex 79), (blockIndex 107), mark79, mark107, template357, [
       (EN.Certificate.SharedKeys.v27069, maskMove242), (EN.Certificate.SharedKeys.v31038,
       maskMove814)]⟩,
     ⟨(blockIndex 79), (blockIndex 108), mark79, mark108, template357, [
       (EN.Certificate.SharedKeys.v27067, maskMove242), (EN.Certificate.SharedKeys.v31037,
       maskMove814)]⟩,
     ⟨(blockIndex 79), (blockIndex 109), mark79, mark109, template357, [
       (EN.Certificate.SharedKeys.v27066, maskMove242), (EN.Certificate.SharedKeys.v31032,
       maskMove814)]⟩,
     ⟨(blockIndex 79), (blockIndex 110), mark79, mark110, template357, [
       (EN.Certificate.SharedKeys.v27071, maskMove242), (EN.Certificate.SharedKeys.v31035,
       maskMove814)]⟩,
     ⟨(blockIndex 79), (blockIndex 111), mark79, mark111, template357, [
       (EN.Certificate.SharedKeys.v27070, maskMove242), (EN.Certificate.SharedKeys.v31034,
       maskMove814)]⟩,
     ⟨(blockIndex 79), (blockIndex 133), mark79, mark133, template358, [
       (EN.Certificate.SharedKeys.v25374, maskMove350), (EN.Certificate.SharedKeys.v29016,
       maskMove927)]⟩,
     ⟨(blockIndex 79), (blockIndex 134), mark79, mark134, template358, [
       (EN.Certificate.SharedKeys.v25373, maskMove350), (EN.Certificate.SharedKeys.v29015,
       maskMove927)]⟩,
     ⟨(blockIndex 79), (blockIndex 135), mark79, mark135, template358, [
       (EN.Certificate.SharedKeys.v25363, maskMove350), (EN.Certificate.SharedKeys.v29004,
       maskMove927)]⟩,
     ⟨(blockIndex 79), (blockIndex 138), mark79, mark138, template358, [
       (EN.Certificate.SharedKeys.v25375, maskMove350), (EN.Certificate.SharedKeys.v29017,
       maskMove927)]⟩,
     ⟨(blockIndex 79), (blockIndex 139), mark79, mark139, template358, [
       (EN.Certificate.SharedKeys.v25378, maskMove350), (EN.Certificate.SharedKeys.v29021,
       maskMove927)]⟩,
     ⟨(blockIndex 79), (blockIndex 140), mark79, mark140, template359, [
       (EN.Certificate.SharedKeys.v32129, maskMove363), (EN.Certificate.SharedKeys.v33086,
       maskMove942)]⟩] (by checked_rfl)

end Representatives9088

namespace Representatives9120


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 141), mark79, mark141, template359, [
      (EN.Certificate.SharedKeys.v32130, maskMove363), (EN.Certificate.SharedKeys.v33087,
      maskMove942)]⟩,
     ⟨(blockIndex 79), (blockIndex 142), mark79, mark142, template359, [
       (EN.Certificate.SharedKeys.v32135, maskMove364), (EN.Certificate.SharedKeys.v33093,
       maskMove942)]⟩,
     ⟨(blockIndex 79), (blockIndex 143), mark79, mark143, template359, [
       (EN.Certificate.SharedKeys.v32134, maskMove363), (EN.Certificate.SharedKeys.v33092,
       maskMove942)]⟩,
     ⟨(blockIndex 79), (blockIndex 144), mark79, mark144, template359, [
       (EN.Certificate.SharedKeys.v32131, maskMove363), (EN.Certificate.SharedKeys.v33089,
       maskMove942)]⟩,
     ⟨(blockIndex 79), (blockIndex 145), mark79, mark145, template359, [
       (EN.Certificate.SharedKeys.v32132, maskMove363), (EN.Certificate.SharedKeys.v33090,
       maskMove942)]⟩,
     ⟨(blockIndex 79), (blockIndex 146), mark79, mark146, template360, [
       (EN.Certificate.SharedKeys.v32166, maskMove369), (EN.Certificate.SharedKeys.v33128,
       maskMove945)]⟩,
     ⟨(blockIndex 79), (blockIndex 147), mark79, mark147, template360, [
       (EN.Certificate.SharedKeys.v32167, maskMove369), (EN.Certificate.SharedKeys.v33129,
       maskMove945)]⟩,
     ⟨(blockIndex 79), (blockIndex 148), mark79, mark148, template360, [
       (EN.Certificate.SharedKeys.v32156, maskMove369), (EN.Certificate.SharedKeys.v33120,
       maskMove945)]⟩,
     ⟨(blockIndex 79), (blockIndex 149), mark79, mark149, template360, [
       (EN.Certificate.SharedKeys.v32172, maskMove369), (EN.Certificate.SharedKeys.v33135,
       maskMove945)]⟩,
     ⟨(blockIndex 79), (blockIndex 150), mark79, mark150, template360, [
       (EN.Certificate.SharedKeys.v32171, maskMove369), (EN.Certificate.SharedKeys.v33134,
       maskMove945)]⟩,
     ⟨(blockIndex 79), (blockIndex 151), mark79, mark151, template360, [
       (EN.Certificate.SharedKeys.v32168, maskMove369), (EN.Certificate.SharedKeys.v33131,
       maskMove945)]⟩,
     ⟨(blockIndex 79), (blockIndex 152), mark79, mark152, template360, [
       (EN.Certificate.SharedKeys.v32169, maskMove369), (EN.Certificate.SharedKeys.v33132,
       maskMove945)]⟩,
     ⟨(blockIndex 79), (blockIndex 153), mark79, mark153, template361, [
       (EN.Certificate.SharedKeys.v32588, maskMove379), (EN.Certificate.SharedKeys.v33200,
       maskMove953)]⟩,
     ⟨(blockIndex 79), (blockIndex 154), mark79, mark154, template361, [
       (EN.Certificate.SharedKeys.v32589, maskMove379), (EN.Certificate.SharedKeys.v33201,
       maskMove953)]⟩,
     ⟨(blockIndex 79), (blockIndex 155), mark79, mark155, template361, [
       (EN.Certificate.SharedKeys.v32595, maskMove379), (EN.Certificate.SharedKeys.v33204,
       maskMove953)]⟩,
     ⟨(blockIndex 79), (blockIndex 156), mark79, mark156, template361, [
       (EN.Certificate.SharedKeys.v32594, maskMove379), (EN.Certificate.SharedKeys.v33203,
       maskMove953)]⟩,
     ⟨(blockIndex 79), (blockIndex 157), mark79, mark157, template361, [
       (EN.Certificate.SharedKeys.v32590, maskMove379), (EN.Certificate.SharedKeys.v33165,
       maskMove953)]⟩,
     ⟨(blockIndex 79), (blockIndex 158), mark79, mark158, template361, [
       (EN.Certificate.SharedKeys.v32591, maskMove379), (EN.Certificate.SharedKeys.v33184,
       maskMove953)]⟩,
     ⟨(blockIndex 79), (blockIndex 159), mark79, mark159, template361, [
       (EN.Certificate.SharedKeys.v32592, maskMove379), (EN.Certificate.SharedKeys.v33192,
       maskMove953)]⟩,
     ⟨(blockIndex 79), (blockIndex 160), mark79, mark160, template362, [
       (EN.Certificate.SharedKeys.v32654, maskMove382), (EN.Certificate.SharedKeys.v33278,
       maskMove955)]⟩,
     ⟨(blockIndex 79), (blockIndex 161), mark79, mark161, template362, [
       (EN.Certificate.SharedKeys.v32655, maskMove382), (EN.Certificate.SharedKeys.v33279,
       maskMove955)]⟩,
     ⟨(blockIndex 79), (blockIndex 162), mark79, mark162, template362, [
       (EN.Certificate.SharedKeys.v32643, maskMove382), (EN.Certificate.SharedKeys.v33232,
       maskMove955)]⟩,
     ⟨(blockIndex 79), (blockIndex 163), mark79, mark163, template362, [
       (EN.Certificate.SharedKeys.v32661, maskMove382), (EN.Certificate.SharedKeys.v33282,
       maskMove955)]⟩,
     ⟨(blockIndex 79), (blockIndex 164), mark79, mark164, template362, [
       (EN.Certificate.SharedKeys.v32660, maskMove382), (EN.Certificate.SharedKeys.v33281,
       maskMove955)]⟩,
     ⟨(blockIndex 79), (blockIndex 165), mark79, mark165, template362, [
       (EN.Certificate.SharedKeys.v32656, maskMove382), (EN.Certificate.SharedKeys.v33243,
       maskMove955)]⟩,
     ⟨(blockIndex 79), (blockIndex 166), mark79, mark166, template362, [
       (EN.Certificate.SharedKeys.v32657, maskMove382), (EN.Certificate.SharedKeys.v33262,
       maskMove955)]⟩,
     ⟨(blockIndex 79), (blockIndex 167), mark79, mark167, template362, [
       (EN.Certificate.SharedKeys.v32658, maskMove382), (EN.Certificate.SharedKeys.v33270,
       maskMove955)]⟩,
     ⟨(blockIndex 79), (blockIndex 168), mark79, mark168, template363, [
       (EN.Certificate.SharedKeys.v28435, maskMove499), (EN.Certificate.SharedKeys.v31377,
       maskMove1073)]⟩,
     ⟨(blockIndex 79), (blockIndex 169), mark79, mark169, template363, [
       (EN.Certificate.SharedKeys.v28434, maskMove499), (EN.Certificate.SharedKeys.v31377,
       maskMove1072)]⟩,
     ⟨(blockIndex 79), (blockIndex 170), mark79, mark170, template363, [
       (EN.Certificate.SharedKeys.v28438, maskMove499), (EN.Certificate.SharedKeys.v31380,
       maskMove1072)]⟩,
     ⟨(blockIndex 79), (blockIndex 171), mark79, mark171, template363, [
       (EN.Certificate.SharedKeys.v28436, maskMove499), (EN.Certificate.SharedKeys.v31379,
       maskMove1072)]⟩,
     ⟨(blockIndex 79), (blockIndex 172), mark79, mark172, template363, [
       (EN.Certificate.SharedKeys.v28439, maskMove499), (EN.Certificate.SharedKeys.v31379,
       maskMove1073)]⟩] (by checked_rfl)

end Representatives9120

end EN.Certificate.ReplayFlagActions.Block325
end

section
namespace EN.Certificate.ReplayFlagActions.Block325

namespace Representatives9152


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 173), mark79, mark173, template363, [
      (EN.Certificate.SharedKeys.v28440, maskMove499), (EN.Certificate.SharedKeys.v31380,
      maskMove1073)]⟩,
     ⟨(blockIndex 79), (blockIndex 174), mark79, mark174, template364, [
       (EN.Certificate.SharedKeys.v28545, maskMove502), (EN.Certificate.SharedKeys.v31419,
       maskMove1076)]⟩,
     ⟨(blockIndex 79), (blockIndex 175), mark79, mark175, template364, [
       (EN.Certificate.SharedKeys.v28544, maskMove502), (EN.Certificate.SharedKeys.v31420,
       maskMove1076)]⟩,
     ⟨(blockIndex 79), (blockIndex 176), mark79, mark176, template364, [
       (EN.Certificate.SharedKeys.v28534, maskMove502), (EN.Certificate.SharedKeys.v31408,
       maskMove1076)]⟩,
     ⟨(blockIndex 79), (blockIndex 177), mark79, mark177, template364, [
       (EN.Certificate.SharedKeys.v28548, maskMove502), (EN.Certificate.SharedKeys.v31426,
       maskMove1076)]⟩,
     ⟨(blockIndex 79), (blockIndex 178), mark79, mark178, template364, [
       (EN.Certificate.SharedKeys.v28546, maskMove502), (EN.Certificate.SharedKeys.v31425,
       maskMove1076)]⟩,
     ⟨(blockIndex 79), (blockIndex 179), mark79, mark179, template364, [
       (EN.Certificate.SharedKeys.v28549, maskMove502), (EN.Certificate.SharedKeys.v31422,
       maskMove1076)]⟩,
     ⟨(blockIndex 79), (blockIndex 180), mark79, mark180, template364, [
       (EN.Certificate.SharedKeys.v28550, maskMove502), (EN.Certificate.SharedKeys.v31423,
       maskMove1076)]⟩,
     ⟨(blockIndex 79), (blockIndex 181), mark79, mark181, template365, [
       (EN.Certificate.SharedKeys.v29084, maskMove515), (EN.Certificate.SharedKeys.v31732,
       maskMove1086)]⟩,
     ⟨(blockIndex 79), (blockIndex 182), mark79, mark182, template365, [
       (EN.Certificate.SharedKeys.v29083, maskMove515), (EN.Certificate.SharedKeys.v31732,
       maskMove1085)]⟩,
     ⟨(blockIndex 79), (blockIndex 183), mark79, mark183, template365, [
       (EN.Certificate.SharedKeys.v29088, maskMove515), (EN.Certificate.SharedKeys.v31736,
       maskMove1085)]⟩,
     ⟨(blockIndex 79), (blockIndex 184), mark79, mark184, template365, [
       (EN.Certificate.SharedKeys.v29086, maskMove515), (EN.Certificate.SharedKeys.v31735,
       maskMove1085)]⟩,
     ⟨(blockIndex 79), (blockIndex 185), mark79, mark185, template365, [
       (EN.Certificate.SharedKeys.v29085, maskMove515), (EN.Certificate.SharedKeys.v31733,
       maskMove1085)]⟩,
     ⟨(blockIndex 79), (blockIndex 186), mark79, mark186, template365, [
       (EN.Certificate.SharedKeys.v29089, maskMove515), (EN.Certificate.SharedKeys.v31735,
       maskMove1086)]⟩,
     ⟨(blockIndex 79), (blockIndex 187), mark79, mark187, template365, [
       (EN.Certificate.SharedKeys.v29090, maskMove515), (EN.Certificate.SharedKeys.v31736,
       maskMove1086)]⟩,
     ⟨(blockIndex 79), (blockIndex 188), mark79, mark188, template366, [
       (EN.Certificate.SharedKeys.v29216, maskMove517), (EN.Certificate.SharedKeys.v31782,
       maskMove1089)]⟩,
     ⟨(blockIndex 79), (blockIndex 189), mark79, mark189, template366, [
       (EN.Certificate.SharedKeys.v29215, maskMove517), (EN.Certificate.SharedKeys.v31783,
       maskMove1089)]⟩,
     ⟨(blockIndex 79), (blockIndex 190), mark79, mark190, template366, [
       (EN.Certificate.SharedKeys.v29204, maskMove517), (EN.Certificate.SharedKeys.v31770,
       maskMove1089)]⟩,
     ⟨(blockIndex 79), (blockIndex 191), mark79, mark191, template366, [
       (EN.Certificate.SharedKeys.v29220, maskMove517), (EN.Certificate.SharedKeys.v31790,
       maskMove1089)]⟩,
     ⟨(blockIndex 79), (blockIndex 192), mark79, mark192, template366, [
       (EN.Certificate.SharedKeys.v29218, maskMove517), (EN.Certificate.SharedKeys.v31789,
       maskMove1089)]⟩,
     ⟨(blockIndex 79), (blockIndex 193), mark79, mark193, template366, [
       (EN.Certificate.SharedKeys.v29217, maskMove517), (EN.Certificate.SharedKeys.v31784,
       maskMove1089)]⟩,
     ⟨(blockIndex 79), (blockIndex 194), mark79, mark194, template366, [
       (EN.Certificate.SharedKeys.v29221, maskMove517), (EN.Certificate.SharedKeys.v31786,
       maskMove1089)]⟩,
     ⟨(blockIndex 79), (blockIndex 195), mark79, mark195, template366, [
       (EN.Certificate.SharedKeys.v29222, maskMove517), (EN.Certificate.SharedKeys.v31787,
       maskMove1089)]⟩,
     ⟨(blockIndex 79), (blockIndex 196), mark79, mark196, template367, [
       (EN.Certificate.SharedKeys.v33306, maskMove563), (EN.Certificate.SharedKeys.v33557,
       maskMove1123)]⟩,
     ⟨(blockIndex 79), (blockIndex 197), mark79, mark197, template367, [
       (EN.Certificate.SharedKeys.v33307, maskMove563), (EN.Certificate.SharedKeys.v33558,
       maskMove1123)]⟩,
     ⟨(blockIndex 79), (blockIndex 198), mark79, mark198, template367, [
       (EN.Certificate.SharedKeys.v33313, maskMove563), (EN.Certificate.SharedKeys.v33561,
       maskMove1123)]⟩,
     ⟨(blockIndex 79), (blockIndex 199), mark79, mark199, template367, [
       (EN.Certificate.SharedKeys.v33311, maskMove563), (EN.Certificate.SharedKeys.v33560,
       maskMove1123)]⟩,
     ⟨(blockIndex 79), (blockIndex 200), mark79, mark200, template367, [
       (EN.Certificate.SharedKeys.v33309, maskMove563), (EN.Certificate.SharedKeys.v33541,
       maskMove1123)]⟩,
     ⟨(blockIndex 79), (blockIndex 201), mark79, mark201, template367, [
       (EN.Certificate.SharedKeys.v33308, maskMove563), (EN.Certificate.SharedKeys.v33532,
       maskMove1123)]⟩,
     ⟨(blockIndex 79), (blockIndex 202), mark79, mark202, template367, [
       (EN.Certificate.SharedKeys.v33310, maskMove563), (EN.Certificate.SharedKeys.v33549,
       maskMove1123)]⟩,
     ⟨(blockIndex 79), (blockIndex 203), mark79, mark203, template368, [
       (EN.Certificate.SharedKeys.v33344, maskMove566), (EN.Certificate.SharedKeys.v33635,
       maskMove1126)]⟩,
     ⟨(blockIndex 79), (blockIndex 204), mark79, mark204, template368, [
       (EN.Certificate.SharedKeys.v33345, maskMove566), (EN.Certificate.SharedKeys.v33636,
       maskMove1126)]⟩] (by checked_rfl)

end Representatives9152

namespace Representatives9184


open EN.Certificate.ReplayGluingRows.Block325

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block325.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block325.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block325.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 205), mark79, mark205, template368, [
      (EN.Certificate.SharedKeys.v33337, maskMove566), (EN.Certificate.SharedKeys.v33589,
      maskMove1126)]⟩,
     ⟨(blockIndex 79), (blockIndex 206), mark79, mark206, template368, [
       (EN.Certificate.SharedKeys.v33351, maskMove566), (EN.Certificate.SharedKeys.v33639,
       maskMove1126)]⟩,
     ⟨(blockIndex 79), (blockIndex 207), mark79, mark207, template368, [
       (EN.Certificate.SharedKeys.v33349, maskMove566), (EN.Certificate.SharedKeys.v33638,
       maskMove1126)]⟩,
     ⟨(blockIndex 79), (blockIndex 208), mark79, mark208, template368, [
       (EN.Certificate.SharedKeys.v33347, maskMove566), (EN.Certificate.SharedKeys.v33619,
       maskMove1126)]⟩,
     ⟨(blockIndex 79), (blockIndex 209), mark79, mark209, template368, [
       (EN.Certificate.SharedKeys.v33346, maskMove566), (EN.Certificate.SharedKeys.v33610,
       maskMove1126)]⟩,
     ⟨(blockIndex 79), (blockIndex 210), mark79, mark210, template368, [
       (EN.Certificate.SharedKeys.v33348, maskMove566), (EN.Certificate.SharedKeys.v33627,
       maskMove1126)]⟩,
     ⟨(blockIndex 79), (blockIndex 211), mark79, mark211, template369, [
       (EN.Certificate.SharedKeys.v33413, maskMove573), (EN.Certificate.SharedKeys.v33713,
       maskMove1136)]⟩,
     ⟨(blockIndex 79), (blockIndex 212), mark79, mark212, template369, [
       (EN.Certificate.SharedKeys.v33414, maskMove573), (EN.Certificate.SharedKeys.v33714,
       maskMove1136)]⟩,
     ⟨(blockIndex 79), (blockIndex 213), mark79, mark213, template369, [
       (EN.Certificate.SharedKeys.v33417, maskMove573), (EN.Certificate.SharedKeys.v33717,
       maskMove1136)]⟩,
     ⟨(blockIndex 79), (blockIndex 214), mark79, mark214, template369, [
       (EN.Certificate.SharedKeys.v33416, maskMove573), (EN.Certificate.SharedKeys.v33716,
       maskMove1136)]⟩,
     ⟨(blockIndex 79), (blockIndex 215), mark79, mark215, template369, [
       (EN.Certificate.SharedKeys.v33378, maskMove573), (EN.Certificate.SharedKeys.v33667,
       maskMove1136)]⟩,
     ⟨(blockIndex 79), (blockIndex 216), mark79, mark216, template369, [
       (EN.Certificate.SharedKeys.v33397, maskMove573), (EN.Certificate.SharedKeys.v33697,
       maskMove1136)]⟩,
     ⟨(blockIndex 79), (blockIndex 217), mark79, mark217, template369, [
       (EN.Certificate.SharedKeys.v33388, maskMove573), (EN.Certificate.SharedKeys.v33688,
       maskMove1136)]⟩,
     ⟨(blockIndex 79), (blockIndex 218), mark79, mark218, template369, [
       (EN.Certificate.SharedKeys.v33405, maskMove573), (EN.Certificate.SharedKeys.v33705,
       maskMove1136)]⟩,
     ⟨(blockIndex 79), (blockIndex 219), mark79, mark219, template370, [
       (EN.Certificate.SharedKeys.v33491, maskMove575), (EN.Certificate.SharedKeys.v33804,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 220), mark79, mark220, template370, [
       (EN.Certificate.SharedKeys.v33492, maskMove575), (EN.Certificate.SharedKeys.v33805,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 221), mark79, mark221, template370, [
       (EN.Certificate.SharedKeys.v33445, maskMove575), (EN.Certificate.SharedKeys.v33746,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 222), mark79, mark222, template370, [
       (EN.Certificate.SharedKeys.v33495, maskMove575), (EN.Certificate.SharedKeys.v33808,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 223), mark79, mark223, template370, [
       (EN.Certificate.SharedKeys.v33494, maskMove575), (EN.Certificate.SharedKeys.v33807,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 224), mark79, mark224, template370, [
       (EN.Certificate.SharedKeys.v33456, maskMove575), (EN.Certificate.SharedKeys.v33758,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 225), mark79, mark225, template370, [
       (EN.Certificate.SharedKeys.v33475, maskMove575), (EN.Certificate.SharedKeys.v33788,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 226), mark79, mark226, template370, [
       (EN.Certificate.SharedKeys.v33466, maskMove575), (EN.Certificate.SharedKeys.v33779,
       maskMove1139)]⟩,
     ⟨(blockIndex 79), (blockIndex 227), mark79, mark227, template370, [
       (EN.Certificate.SharedKeys.v33483, maskMove575), (EN.Certificate.SharedKeys.v33796,
       maskMove1139)]⟩,
     ⟨(blockIndex 80), (blockIndex 80), mark80, mark80, template353, [
       (EN.Certificate.SharedKeys.v19756, maskMove217), (EN.Certificate.SharedKeys.v23363,
       maskMove787)]⟩,
     ⟨(blockIndex 80), (blockIndex 81), mark80, mark81, template353, [
       (EN.Certificate.SharedKeys.v19749, maskMove217), (EN.Certificate.SharedKeys.v23360,
       maskMove787)]⟩,
     ⟨(blockIndex 80), (blockIndex 82), mark80, mark82, template353, [
       (EN.Certificate.SharedKeys.v19753, maskMove218), (EN.Certificate.SharedKeys.v23355,
       maskMove788)]⟩,
     ⟨(blockIndex 80), (blockIndex 83), mark80, mark83, template353, [
       (EN.Certificate.SharedKeys.v19757, maskMove218), (EN.Certificate.SharedKeys.v23365,
       maskMove788)]⟩,
     ⟨(blockIndex 80), (blockIndex 84), mark80, mark84, template354, [
       (EN.Certificate.SharedKeys.v26067, maskMove226), (EN.Certificate.SharedKeys.v30496,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 85), mark80, mark85, template354, [
       (EN.Certificate.SharedKeys.v26082, maskMove226), (EN.Certificate.SharedKeys.v30501,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 86), mark80, mark86, template354, [
       (EN.Certificate.SharedKeys.v26100, maskMove226), (EN.Certificate.SharedKeys.v30515,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 87), mark80, mark87, template354, [
       (EN.Certificate.SharedKeys.v26088, maskMove226), (EN.Certificate.SharedKeys.v30511,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 88), mark80, mark88, template354, [
       (EN.Certificate.SharedKeys.v26102, maskMove226), (EN.Certificate.SharedKeys.v30516,
       maskMove796)]⟩] (by checked_rfl)

end Representatives9184

end EN.Certificate.ReplayFlagActions.Block325
end
end
end
end
