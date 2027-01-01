/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock342.B0009.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block342
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block342.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block342.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock342MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P065

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3520


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 194), ByShape.mark35, ByShape.mark194, ByShape.template161, [
      (EN.Certificate.SharedKeys.v27579,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
      (EN.Certificate.SharedKeys.v35071,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 35), (blockIndex 195), ByShape.mark35, ByShape.mark195, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 35), (blockIndex 196), ByShape.mark35, ByShape.mark196, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 35), (blockIndex 197), ByShape.mark35, ByShape.mark197, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35069,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 35), (blockIndex 198), ByShape.mark35, ByShape.mark198, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27693,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 199), ByShape.mark35, ByShape.mark199, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35106,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 200), ByShape.mark35, ByShape.mark200, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 201), ByShape.mark35, ByShape.mark201, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35117,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 202), ByShape.mark35, ByShape.mark202, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35091,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 203), ByShape.mark35, ByShape.mark203, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27707,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 204), ByShape.mark35, ByShape.mark204, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 205), ByShape.mark35, ByShape.mark205, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35119,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 206), ByShape.mark35, ByShape.mark206, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35120,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 35), (blockIndex 207), ByShape.mark35, ByShape.mark207, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 208), ByShape.mark35, ByShape.mark208, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 209), ByShape.mark35, ByShape.mark209, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 210), ByShape.mark35, ByShape.mark210, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28609,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 211), ByShape.mark35, ByShape.mark211, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 212), ByShape.mark35, ByShape.mark212, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 213), ByShape.mark35, ByShape.mark213, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 214), ByShape.mark35, ByShape.mark214, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 215), ByShape.mark35, ByShape.mark215, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 35), (blockIndex 216), ByShape.mark35, ByShape.mark216, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 217), ByShape.mark35, ByShape.mark217, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 218), ByShape.mark35, ByShape.mark218, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28875,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 219), ByShape.mark35, ByShape.mark219, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 220), ByShape.mark35, ByShape.mark220, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28865,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 221), ByShape.mark35, ByShape.mark221, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 222), ByShape.mark35, ByShape.mark222, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28877,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 223), ByShape.mark35, ByShape.mark223, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 224), ByShape.mark35, ByShape.mark224, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 35), (blockIndex 225), ByShape.mark35, ByShape.mark225, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3520
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3552


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 262), ByShape.mark35, ByShape.mark262, ByShape.template165, [
      (EN.Certificate.SharedKeys.v32372,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
      (EN.Certificate.SharedKeys.v35500,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 35), (blockIndex 263), ByShape.mark35, ByShape.mark263, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 35), (blockIndex 265), ByShape.mark35, ByShape.mark265, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 35), (blockIndex 266), ByShape.mark35, ByShape.mark266, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35518,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 35), (blockIndex 267), ByShape.mark35, ByShape.mark267, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 35), (blockIndex 268), ByShape.mark35, ByShape.mark268, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 35), (blockIndex 270), ByShape.mark35, ByShape.mark270, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32394,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 35), (blockIndex 271), ByShape.mark35, ByShape.mark271, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 35), (blockIndex 272), ByShape.mark35, ByShape.mark272, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 35), (blockIndex 274), ByShape.mark35, ByShape.mark274, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32495,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 35), (blockIndex 275), ByShape.mark35, ByShape.mark275, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 35), (blockIndex 276), ByShape.mark35, ByShape.mark276, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 35), (blockIndex 277), ByShape.mark35, ByShape.mark277, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 35), (blockIndex 278), ByShape.mark35, ByShape.mark278, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 35), (blockIndex 280), ByShape.mark35, ByShape.mark280, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 35), (blockIndex 281), ByShape.mark35, ByShape.mark281, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 35), (blockIndex 282), ByShape.mark35, ByShape.mark282, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 35), (blockIndex 284), ByShape.mark35, ByShape.mark284, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32921,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 35), (blockIndex 285), ByShape.mark35, ByShape.mark285, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32924,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 35), (blockIndex 286), ByShape.mark35, ByShape.mark286, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 35), (blockIndex 287), ByShape.mark35, ByShape.mark287, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 35), (blockIndex 288), ByShape.mark35, ByShape.mark288, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 35), (blockIndex 290), ByShape.mark35, ByShape.mark290, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 35), (blockIndex 291), ByShape.mark35, ByShape.mark291, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33019,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 35), (blockIndex 292), ByShape.mark35, ByShape.mark292, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33039,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 35), (blockIndex 294), ByShape.mark35, ByShape.mark294, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33048,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35629,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 35), (blockIndex 295), ByShape.mark35, ByShape.mark295, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33029,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 35), (blockIndex 296), ByShape.mark35, ByShape.mark296, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 35), (blockIndex 297), ByShape.mark35, ByShape.mark297, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 35), (blockIndex 298), ByShape.mark35, ByShape.mark298, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 35), (blockIndex 299), ByShape.mark35, ByShape.mark299, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33053,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 35), (blockIndex 301), ByShape.mark35, ByShape.mark301, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33054,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35631,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3552
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3584


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 36), ByShape.mark36, ByShape.mark36, ByShape.template150, [
      (EN.Certificate.SharedKeys.v17508,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove105),
      (EN.Certificate.SharedKeys.v25287,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 36), (blockIndex 37), ByShape.mark36, ByShape.mark37, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v25291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 36), (blockIndex 38), ByShape.mark36, ByShape.mark38, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v25290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 36), (blockIndex 39), ByShape.mark36, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 36), (blockIndex 57), ByShape.mark36, ByShape.mark57, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v27702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 36), (blockIndex 58), ByShape.mark36, ByShape.mark58, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v27708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 36), (blockIndex 59), ByShape.mark36, ByShape.mark59, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 36), (blockIndex 60), ByShape.mark36, ByShape.mark60, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v27705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 36), (blockIndex 61), ByShape.mark36, ByShape.mark61, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 36), (blockIndex 62), ByShape.mark36, ByShape.mark62, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 36), (blockIndex 63), ByShape.mark36, ByShape.mark63, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 36), (blockIndex 64), ByShape.mark36, ByShape.mark64, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20188,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 36), (blockIndex 65), ByShape.mark36, ByShape.mark65, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20191,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 36), (blockIndex 66), ByShape.mark36, ByShape.mark66, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20189,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 36), (blockIndex 67), ByShape.mark36, ByShape.mark67, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 36), (blockIndex 68), ByShape.mark36, ByShape.mark68, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20192,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 36), (blockIndex 69), ByShape.mark36, ByShape.mark69, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 70), ByShape.mark36, ByShape.mark70, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 71), ByShape.mark36, ByShape.mark71, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28875,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 72), ByShape.mark36, ByShape.mark72, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 73), ByShape.mark36, ByShape.mark73, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28865,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 74), ByShape.mark36, ByShape.mark74, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 75), ByShape.mark36, ByShape.mark75, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28877,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 76), ByShape.mark36, ByShape.mark76, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 77), ByShape.mark36, ByShape.mark77, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 36), (blockIndex 116), ByShape.mark36, ByShape.mark116, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 36), (blockIndex 117), ByShape.mark36, ByShape.mark117, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 36), (blockIndex 119), ByShape.mark36, ByShape.mark119, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 36), (blockIndex 120), ByShape.mark36, ByShape.mark120, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 36), (blockIndex 121), ByShape.mark36, ByShape.mark121, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 36), (blockIndex 122), ByShape.mark36, ByShape.mark122, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 36), (blockIndex 124), ByShape.mark36, ByShape.mark124, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v32469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3584
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3616


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 125), ByShape.mark36, ByShape.mark125, ByShape.template155, [
      (EN.Certificate.SharedKeys.v23597,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove163),
      (EN.Certificate.SharedKeys.v32487,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 36), (blockIndex 127), ByShape.mark36, ByShape.mark127, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32496,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 36), (blockIndex 128), ByShape.mark36, ByShape.mark128, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v32478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 36), (blockIndex 129), ByShape.mark36, ByShape.mark129, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v32498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 36), (blockIndex 130), ByShape.mark36, ByShape.mark130, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v32501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 36), (blockIndex 131), ByShape.mark36, ByShape.mark131, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v32499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 36), (blockIndex 133), ByShape.mark36, ByShape.mark133, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 134), ByShape.mark36, ByShape.mark134, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 136), ByShape.mark36, ByShape.mark136, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23819,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 137), ByShape.mark36, ByShape.mark137, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 138), ByShape.mark36, ByShape.mark138, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 139), ByShape.mark36, ByShape.mark139, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 140), ByShape.mark36, ByShape.mark140, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23823,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 36), (blockIndex 142), ByShape.mark36, ByShape.mark142, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33019,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 36), (blockIndex 143), ByShape.mark36, ByShape.mark143, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33039,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 36), (blockIndex 145), ByShape.mark36, ByShape.mark145, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33049,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 36), (blockIndex 146), ByShape.mark36, ByShape.mark146, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33029,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 36), (blockIndex 147), ByShape.mark36, ByShape.mark147, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33052,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 36), (blockIndex 148), ByShape.mark36, ByShape.mark148, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 36), (blockIndex 149), ByShape.mark36, ByShape.mark149, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 36), (blockIndex 150), ByShape.mark36, ByShape.mark150, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33053,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 36), (blockIndex 169), ByShape.mark36, ByShape.mark169, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 36), (blockIndex 170), ByShape.mark36, ByShape.mark170, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24616,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 36), (blockIndex 171), ByShape.mark36, ByShape.mark171, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 36), (blockIndex 172), ByShape.mark36, ByShape.mark172, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove533)]⟩,
     ⟨(blockIndex 36), (blockIndex 173), ByShape.mark36, ByShape.mark173, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 36), (blockIndex 174), ByShape.mark36, ByShape.mark174, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 36), (blockIndex 176), ByShape.mark36, ByShape.mark176, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 36), (blockIndex 177), ByShape.mark36, ByShape.mark177, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25218,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34817,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 36), (blockIndex 178), ByShape.mark36, ByShape.mark178, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25219,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 36), (blockIndex 179), ByShape.mark36, ByShape.mark179, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25221,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 36), (blockIndex 180), ByShape.mark36, ByShape.mark180, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25222,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34819,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3616
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3648


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 181), ByShape.mark36, ByShape.mark181, ByShape.template160, [
      (EN.Certificate.SharedKeys.v25273,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
      (EN.Certificate.SharedKeys.v34837,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 36), (blockIndex 182), ByShape.mark36, ByShape.mark182, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 36), (blockIndex 184), ByShape.mark36, ByShape.mark184, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34849,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 36), (blockIndex 185), ByShape.mark36, ByShape.mark185, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 36), (blockIndex 186), ByShape.mark36, ByShape.mark186, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34852,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 36), (blockIndex 187), ByShape.mark36, ByShape.mark187, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 36), (blockIndex 188), ByShape.mark36, ByShape.mark188, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 36), (blockIndex 189), ByShape.mark36, ByShape.mark189, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34852,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 36), (blockIndex 190), ByShape.mark36, ByShape.mark190, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 36), (blockIndex 191), ByShape.mark36, ByShape.mark191, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 36), (blockIndex 192), ByShape.mark36, ByShape.mark192, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 36), (blockIndex 193), ByShape.mark36, ByShape.mark193, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35067,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 36), (blockIndex 194), ByShape.mark36, ByShape.mark194, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 36), (blockIndex 195), ByShape.mark36, ByShape.mark195, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 36), (blockIndex 196), ByShape.mark36, ByShape.mark196, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 36), (blockIndex 197), ByShape.mark36, ByShape.mark197, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35070,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 36), (blockIndex 198), ByShape.mark36, ByShape.mark198, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 36), (blockIndex 199), ByShape.mark36, ByShape.mark199, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35106,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 36), (blockIndex 200), ByShape.mark36, ByShape.mark200, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27711,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 36), (blockIndex 201), ByShape.mark36, ByShape.mark201, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35118,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 36), (blockIndex 202), ByShape.mark36, ByShape.mark202, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35091,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 36), (blockIndex 203), ByShape.mark36, ByShape.mark203, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35123,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 36), (blockIndex 204), ByShape.mark36, ByShape.mark204, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 36), (blockIndex 205), ByShape.mark36, ByShape.mark205, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35119,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 36), (blockIndex 206), ByShape.mark36, ByShape.mark206, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27716,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35121,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 36), (blockIndex 207), ByShape.mark36, ByShape.mark207, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 36), (blockIndex 208), ByShape.mark36, ByShape.mark208, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 36), (blockIndex 209), ByShape.mark36, ByShape.mark209, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 36), (blockIndex 210), ByShape.mark36, ByShape.mark210, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35368,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 36), (blockIndex 211), ByShape.mark36, ByShape.mark211, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 36), (blockIndex 212), ByShape.mark36, ByShape.mark212, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 36), (blockIndex 213), ByShape.mark36, ByShape.mark213, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28631,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3648
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3680


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 214), ByShape.mark36, ByShape.mark214, ByShape.template163, [
      (EN.Certificate.SharedKeys.v28630,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
      (EN.Certificate.SharedKeys.v35370,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 36), (blockIndex 215), ByShape.mark36, ByShape.mark215, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28632,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 36), (blockIndex 216), ByShape.mark36, ByShape.mark216, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 217), ByShape.mark36, ByShape.mark217, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 218), ByShape.mark36, ByShape.mark218, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 219), ByShape.mark36, ByShape.mark219, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 36), (blockIndex 220), ByShape.mark36, ByShape.mark220, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28867,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 221), ByShape.mark36, ByShape.mark221, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 222), ByShape.mark36, ByShape.mark222, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 223), ByShape.mark36, ByShape.mark223, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 224), ByShape.mark36, ByShape.mark224, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 225), ByShape.mark36, ByShape.mark225, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 36), (blockIndex 262), ByShape.mark36, ByShape.mark262, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 36), (blockIndex 263), ByShape.mark36, ByShape.mark263, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 36), (blockIndex 265), ByShape.mark36, ByShape.mark265, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 36), (blockIndex 266), ByShape.mark36, ByShape.mark266, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35519,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 36), (blockIndex 267), ByShape.mark36, ByShape.mark267, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 36), (blockIndex 268), ByShape.mark36, ByShape.mark268, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 36), (blockIndex 270), ByShape.mark36, ByShape.mark270, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32400,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35517,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 36), (blockIndex 271), ByShape.mark36, ByShape.mark271, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 36), (blockIndex 272), ByShape.mark36, ByShape.mark272, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 36), (blockIndex 274), ByShape.mark36, ByShape.mark274, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32496,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 36), (blockIndex 275), ByShape.mark36, ByShape.mark275, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 36), (blockIndex 276), ByShape.mark36, ByShape.mark276, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 36), (blockIndex 277), ByShape.mark36, ByShape.mark277, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 36), (blockIndex 278), ByShape.mark36, ByShape.mark278, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 36), (blockIndex 280), ByShape.mark36, ByShape.mark280, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 36), (blockIndex 281), ByShape.mark36, ByShape.mark281, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 36), (blockIndex 282), ByShape.mark36, ByShape.mark282, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 36), (blockIndex 284), ByShape.mark36, ByShape.mark284, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 36), (blockIndex 285), ByShape.mark36, ByShape.mark285, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 36), (blockIndex 286), ByShape.mark36, ByShape.mark286, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove644)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3680
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3712


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 36), (blockIndex 287), ByShape.mark36, ByShape.mark287, ByShape.template167, [
      (EN.Certificate.SharedKeys.v32935,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
      (EN.Certificate.SharedKeys.v35602,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 36), (blockIndex 288), ByShape.mark36, ByShape.mark288, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 36), (blockIndex 290), ByShape.mark36, ByShape.mark290, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 36), (blockIndex 291), ByShape.mark36, ByShape.mark291, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33020,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 36), (blockIndex 292), ByShape.mark36, ByShape.mark292, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 36), (blockIndex 294), ByShape.mark36, ByShape.mark294, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33049,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35630,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 36), (blockIndex 295), ByShape.mark36, ByShape.mark295, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33030,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 36), (blockIndex 296), ByShape.mark36, ByShape.mark296, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 36), (blockIndex 297), ByShape.mark36, ByShape.mark297, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33057,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove650)]⟩,
     ⟨(blockIndex 36), (blockIndex 298), ByShape.mark36, ByShape.mark298, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 36), (blockIndex 299), ByShape.mark36, ByShape.mark299, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33060,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove650)]⟩,
     ⟨(blockIndex 36), (blockIndex 301), ByShape.mark36, ByShape.mark301, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33061,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35632,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 37), (blockIndex 37), ByShape.mark37, ByShape.mark37, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 37), (blockIndex 38), ByShape.mark37, ByShape.mark38, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v25301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 37), (blockIndex 39), ByShape.mark37, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 37), (blockIndex 58), ByShape.mark37, ByShape.mark58, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27722,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 37), (blockIndex 59), ByShape.mark37, ByShape.mark59, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27723,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 37), (blockIndex 60), ByShape.mark37, ByShape.mark60, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v27720,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 37), (blockIndex 61), ByShape.mark37, ByShape.mark61, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 37), (blockIndex 62), ByShape.mark37, ByShape.mark62, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 37), (blockIndex 63), ByShape.mark37, ByShape.mark63, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28622,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 37), (blockIndex 64), ByShape.mark37, ByShape.mark64, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20190,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28629,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 37), (blockIndex 65), ByShape.mark37, ByShape.mark65, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28644,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 37), (blockIndex 66), ByShape.mark37, ByShape.mark66, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 37), (blockIndex 67), ByShape.mark37, ByShape.mark67, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 37), (blockIndex 68), ByShape.mark37, ByShape.mark68, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20200,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28645,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 37), (blockIndex 69), ByShape.mark37, ByShape.mark69, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28849,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 37), (blockIndex 70), ByShape.mark37, ByShape.mark70, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 37), (blockIndex 71), ByShape.mark37, ByShape.mark71, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 37), (blockIndex 72), ByShape.mark37, ByShape.mark72, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 37), (blockIndex 73), ByShape.mark37, ByShape.mark73, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 37), (blockIndex 74), ByShape.mark37, ByShape.mark74, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3712
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3744


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 75), ByShape.mark37, ByShape.mark75, ByShape.template153, [
      (EN.Certificate.SharedKeys.v20352,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
      (EN.Certificate.SharedKeys.v28900,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 37), (blockIndex 76), ByShape.mark37, ByShape.mark76, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 37), (blockIndex 77), ByShape.mark37, ByShape.mark77, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 37), (blockIndex 116), ByShape.mark37, ByShape.mark116, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 37), (blockIndex 117), ByShape.mark37, ByShape.mark117, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 37), (blockIndex 119), ByShape.mark37, ByShape.mark119, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 37), (blockIndex 120), ByShape.mark37, ByShape.mark120, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 37), (blockIndex 121), ByShape.mark37, ByShape.mark121, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 37), (blockIndex 122), ByShape.mark37, ByShape.mark122, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 37), (blockIndex 124), ByShape.mark37, ByShape.mark124, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 37), (blockIndex 125), ByShape.mark37, ByShape.mark125, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 37), (blockIndex 127), ByShape.mark37, ByShape.mark127, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 37), (blockIndex 128), ByShape.mark37, ByShape.mark128, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v32481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 37), (blockIndex 129), ByShape.mark37, ByShape.mark129, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 37), (blockIndex 130), ByShape.mark37, ByShape.mark130, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 37), (blockIndex 131), ByShape.mark37, ByShape.mark131, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v32514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 37), (blockIndex 133), ByShape.mark37, ByShape.mark133, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 37), (blockIndex 134), ByShape.mark37, ByShape.mark134, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 37), (blockIndex 136), ByShape.mark37, ByShape.mark136, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23821,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 37), (blockIndex 137), ByShape.mark37, ByShape.mark137, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32947,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 37), (blockIndex 138), ByShape.mark37, ByShape.mark138, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 37), (blockIndex 139), ByShape.mark37, ByShape.mark139, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32950,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 37), (blockIndex 140), ByShape.mark37, ByShape.mark140, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 37), (blockIndex 142), ByShape.mark37, ByShape.mark142, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 37), (blockIndex 143), ByShape.mark37, ByShape.mark143, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33043,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 37), (blockIndex 145), ByShape.mark37, ByShape.mark145, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 37), (blockIndex 146), ByShape.mark37, ByShape.mark146, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33033,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 37), (blockIndex 147), ByShape.mark37, ByShape.mark147, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33074,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 37), (blockIndex 148), ByShape.mark37, ByShape.mark148, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 37), (blockIndex 149), ByShape.mark37, ByShape.mark149, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 37), (blockIndex 150), ByShape.mark37, ByShape.mark150, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 37), (blockIndex 170), ByShape.mark37, ByShape.mark170, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34711,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3744
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3776


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 171), ByShape.mark37, ByShape.mark171, ByShape.template158, [
      (EN.Certificate.SharedKeys.v24622,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
      (EN.Certificate.SharedKeys.v34714,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 37), (blockIndex 172), ByShape.mark37, ByShape.mark172, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24621,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 37), (blockIndex 173), ByShape.mark37, ByShape.mark173, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 37), (blockIndex 174), ByShape.mark37, ByShape.mark174, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 37), (blockIndex 176), ByShape.mark37, ByShape.mark176, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 37), (blockIndex 177), ByShape.mark37, ByShape.mark177, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25223,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34825,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 37), (blockIndex 178), ByShape.mark37, ByShape.mark178, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25224,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 37), (blockIndex 179), ByShape.mark37, ByShape.mark179, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 37), (blockIndex 180), ByShape.mark37, ByShape.mark180, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 37), (blockIndex 181), ByShape.mark37, ByShape.mark181, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 37), (blockIndex 182), ByShape.mark37, ByShape.mark182, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 37), (blockIndex 184), ByShape.mark37, ByShape.mark184, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 37), (blockIndex 185), ByShape.mark37, ByShape.mark185, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34840,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove543)]⟩,
     ⟨(blockIndex 37), (blockIndex 186), ByShape.mark37, ByShape.mark186, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 37), (blockIndex 187), ByShape.mark37, ByShape.mark187, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 37), (blockIndex 188), ByShape.mark37, ByShape.mark188, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 37), (blockIndex 189), ByShape.mark37, ByShape.mark189, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 37), (blockIndex 190), ByShape.mark37, ByShape.mark190, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 191), ByShape.mark37, ByShape.mark191, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 192), ByShape.mark37, ByShape.mark192, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 193), ByShape.mark37, ByShape.mark193, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 194), ByShape.mark37, ByShape.mark194, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35083,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 195), ByShape.mark37, ByShape.mark195, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 196), ByShape.mark37, ByShape.mark196, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35076,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 197), ByShape.mark37, ByShape.mark197, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35080,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 37), (blockIndex 198), ByShape.mark37, ByShape.mark198, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 37), (blockIndex 199), ByShape.mark37, ByShape.mark199, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35109,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 37), (blockIndex 200), ByShape.mark37, ByShape.mark200, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35115,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 37), (blockIndex 201), ByShape.mark37, ByShape.mark201, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27707,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 37), (blockIndex 202), ByShape.mark37, ByShape.mark202, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35094,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 37), (blockIndex 203), ByShape.mark37, ByShape.mark203, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27717,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 37), (blockIndex 204), ByShape.mark37, ByShape.mark204, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27720,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3776
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3808


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 205), ByShape.mark37, ByShape.mark205, ByShape.template162, [
      (EN.Certificate.SharedKeys.v27719,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
      (EN.Certificate.SharedKeys.v35127,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 37), (blockIndex 206), ByShape.mark37, ByShape.mark206, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27721,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35131,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 37), (blockIndex 207), ByShape.mark37, ByShape.mark207, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 208), ByShape.mark37, ByShape.mark208, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 209), ByShape.mark37, ByShape.mark209, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 210), ByShape.mark37, ByShape.mark210, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 211), ByShape.mark37, ByShape.mark211, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28639,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 212), ByShape.mark37, ByShape.mark212, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 213), ByShape.mark37, ByShape.mark213, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28642,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 214), ByShape.mark37, ByShape.mark214, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28641,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 215), ByShape.mark37, ByShape.mark215, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28643,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 37), (blockIndex 216), ByShape.mark37, ByShape.mark216, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35411,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 217), ByShape.mark37, ByShape.mark217, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 218), ByShape.mark37, ByShape.mark218, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 219), ByShape.mark37, ByShape.mark219, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 220), ByShape.mark37, ByShape.mark220, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 221), ByShape.mark37, ByShape.mark221, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 222), ByShape.mark37, ByShape.mark222, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 223), ByShape.mark37, ByShape.mark223, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 224), ByShape.mark37, ByShape.mark224, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 225), ByShape.mark37, ByShape.mark225, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 37), (blockIndex 262), ByShape.mark37, ByShape.mark262, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 37), (blockIndex 263), ByShape.mark37, ByShape.mark263, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 37), (blockIndex 265), ByShape.mark37, ByShape.mark265, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35518,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 37), (blockIndex 266), ByShape.mark37, ByShape.mark266, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 37), (blockIndex 267), ByShape.mark37, ByShape.mark267, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 37), (blockIndex 268), ByShape.mark37, ByShape.mark268, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32404,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35524,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 37), (blockIndex 270), ByShape.mark37, ByShape.mark270, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35528,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 37), (blockIndex 271), ByShape.mark37, ByShape.mark271, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 37), (blockIndex 272), ByShape.mark37, ByShape.mark272, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 37), (blockIndex 274), ByShape.mark37, ByShape.mark274, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 37), (blockIndex 275), ByShape.mark37, ByShape.mark275, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35541,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3808
end
end
end

/- ENReplay.Batches.ProofsBlock342.B0015 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3840


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 37), (blockIndex 276), ByShape.mark37, ByShape.mark276, ByShape.template166, [
      (EN.Certificate.SharedKeys.v32508,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
      (EN.Certificate.SharedKeys.v35576,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 37), (blockIndex 277), ByShape.mark37, ByShape.mark277, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 37), (blockIndex 278), ByShape.mark37, ByShape.mark278, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 37), (blockIndex 280), ByShape.mark37, ByShape.mark280, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 37), (blockIndex 281), ByShape.mark37, ByShape.mark281, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 37), (blockIndex 282), ByShape.mark37, ByShape.mark282, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32915,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 37), (blockIndex 284), ByShape.mark37, ByShape.mark284, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32924,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 37), (blockIndex 285), ByShape.mark37, ByShape.mark285, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 37), (blockIndex 286), ByShape.mark37, ByShape.mark286, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 37), (blockIndex 287), ByShape.mark37, ByShape.mark287, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 37), (blockIndex 288), ByShape.mark37, ByShape.mark288, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 37), (blockIndex 290), ByShape.mark37, ByShape.mark290, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 37), (blockIndex 291), ByShape.mark37, ByShape.mark291, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33022,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 37), (blockIndex 292), ByShape.mark37, ByShape.mark292, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33042,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35627,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 37), (blockIndex 294), ByShape.mark37, ByShape.mark294, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 37), (blockIndex 295), ByShape.mark37, ByShape.mark295, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33032,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35611,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 37), (blockIndex 296), ByShape.mark37, ByShape.mark296, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33069,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35636,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 37), (blockIndex 297), ByShape.mark37, ByShape.mark297, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 37), (blockIndex 298), ByShape.mark37, ByShape.mark298, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 37), (blockIndex 299), ByShape.mark37, ByShape.mark299, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35627,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 37), (blockIndex 301), ByShape.mark37, ByShape.mark301, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 38), (blockIndex 38), ByShape.mark38, ByShape.mark38, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v25300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 38), (blockIndex 39), ByShape.mark38, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v25302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 38), (blockIndex 58), ByShape.mark38, ByShape.mark58, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27718,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 38), (blockIndex 60), ByShape.mark38, ByShape.mark60, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v27719,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 38), (blockIndex 61), ByShape.mark38, ByShape.mark61, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 38), (blockIndex 62), ByShape.mark38, ByShape.mark62, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 38), (blockIndex 63), ByShape.mark38, ByShape.mark63, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 38), (blockIndex 64), ByShape.mark38, ByShape.mark64, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20191,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 38), (blockIndex 65), ByShape.mark38, ByShape.mark65, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 38), (blockIndex 66), ByShape.mark38, ByShape.mark66, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 38), (blockIndex 67), ByShape.mark38, ByShape.mark67, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v28642,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3840
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3872


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 68), ByShape.mark38, ByShape.mark68, ByShape.template152, [
      (EN.Certificate.SharedKeys.v20200,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove126),
      (EN.Certificate.SharedKeys.v28641,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 38), (blockIndex 69), ByShape.mark38, ByShape.mark69, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 70), ByShape.mark38, ByShape.mark70, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 71), ByShape.mark38, ByShape.mark71, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 72), ByShape.mark38, ByShape.mark72, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 73), ByShape.mark38, ByShape.mark73, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 74), ByShape.mark38, ByShape.mark74, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 75), ByShape.mark38, ByShape.mark75, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 76), ByShape.mark38, ByShape.mark76, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 77), ByShape.mark38, ByShape.mark77, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v28906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 38), (blockIndex 116), ByShape.mark38, ByShape.mark116, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 38), (blockIndex 117), ByShape.mark38, ByShape.mark117, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 38), (blockIndex 119), ByShape.mark38, ByShape.mark119, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 38), (blockIndex 120), ByShape.mark38, ByShape.mark120, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 38), (blockIndex 121), ByShape.mark38, ByShape.mark121, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 38), (blockIndex 122), ByShape.mark38, ByShape.mark122, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v32404,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 38), (blockIndex 124), ByShape.mark38, ByShape.mark124, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v32471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 38), (blockIndex 125), ByShape.mark38, ByShape.mark125, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v32489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 38), (blockIndex 127), ByShape.mark38, ByShape.mark127, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 38), (blockIndex 128), ByShape.mark38, ByShape.mark128, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v32480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 38), (blockIndex 129), ByShape.mark38, ByShape.mark129, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 38), (blockIndex 130), ByShape.mark38, ByShape.mark130, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v32512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 38), (blockIndex 131), ByShape.mark38, ByShape.mark131, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v32510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 38), (blockIndex 133), ByShape.mark38, ByShape.mark133, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 38), (blockIndex 134), ByShape.mark38, ByShape.mark134, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32915,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 38), (blockIndex 136), ByShape.mark38, ByShape.mark136, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 38), (blockIndex 137), ByShape.mark38, ByShape.mark137, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 38), (blockIndex 138), ByShape.mark38, ByShape.mark138, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 38), (blockIndex 139), ByShape.mark38, ByShape.mark139, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 38), (blockIndex 140), ByShape.mark38, ByShape.mark140, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v32944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 38), (blockIndex 142), ByShape.mark38, ByShape.mark142, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33022,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 38), (blockIndex 143), ByShape.mark38, ByShape.mark143, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33042,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3872
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3904


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 145), ByShape.mark38, ByShape.mark145, ByShape.template157, [
      (EN.Certificate.SharedKeys.v23898,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
      (EN.Certificate.SharedKeys.v33058,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 38), (blockIndex 146), ByShape.mark38, ByShape.mark146, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33032,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 38), (blockIndex 147), ByShape.mark38, ByShape.mark147, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33070,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 38), (blockIndex 148), ByShape.mark38, ByShape.mark148, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 38), (blockIndex 149), ByShape.mark38, ByShape.mark149, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 38), (blockIndex 150), ByShape.mark38, ByShape.mark150, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 38), (blockIndex 171), ByShape.mark38, ByShape.mark171, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove531)]⟩,
     ⟨(blockIndex 38), (blockIndex 172), ByShape.mark38, ByShape.mark172, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 38), (blockIndex 173), ByShape.mark38, ByShape.mark173, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 174), ByShape.mark38, ByShape.mark174, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25207,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 176), ByShape.mark38, ByShape.mark176, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25214,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34817,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 38), (blockIndex 177), ByShape.mark38, ByShape.mark177, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25225,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 38), (blockIndex 178), ByShape.mark38, ByShape.mark178, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 179), ByShape.mark38, ByShape.mark179, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 180), ByShape.mark38, ByShape.mark180, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25234,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove538)]⟩,
     ⟨(blockIndex 38), (blockIndex 181), ByShape.mark38, ByShape.mark181, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25275,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 38), (blockIndex 182), ByShape.mark38, ByShape.mark182, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 38), (blockIndex 184), ByShape.mark38, ByShape.mark184, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34852,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 38), (blockIndex 185), ByShape.mark38, ByShape.mark185, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34840,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove544)]⟩,
     ⟨(blockIndex 38), (blockIndex 186), ByShape.mark38, ByShape.mark186, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 38), (blockIndex 187), ByShape.mark38, ByShape.mark187, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 38), (blockIndex 188), ByShape.mark38, ByShape.mark188, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 38), (blockIndex 189), ByShape.mark38, ByShape.mark189, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove542)]⟩,
     ⟨(blockIndex 38), (blockIndex 190), ByShape.mark38, ByShape.mark190, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 38), (blockIndex 191), ByShape.mark38, ByShape.mark191, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 38), (blockIndex 192), ByShape.mark38, ByShape.mark192, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 38), (blockIndex 193), ByShape.mark38, ByShape.mark193, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 38), (blockIndex 194), ByShape.mark38, ByShape.mark194, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 38), (blockIndex 195), ByShape.mark38, ByShape.mark195, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 38), (blockIndex 196), ByShape.mark38, ByShape.mark196, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35076,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove557)]⟩,
     ⟨(blockIndex 38), (blockIndex 197), ByShape.mark38, ByShape.mark197, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 38), (blockIndex 198), ByShape.mark38, ByShape.mark198, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3904
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3936


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 199), ByShape.mark38, ByShape.mark199, ByShape.template162, [
      (EN.Certificate.SharedKeys.v27699,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
      (EN.Certificate.SharedKeys.v35109,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 38), (blockIndex 200), ByShape.mark38, ByShape.mark200, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35115,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 38), (blockIndex 201), ByShape.mark38, ByShape.mark201, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35123,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 38), (blockIndex 202), ByShape.mark38, ByShape.mark202, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35094,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 38), (blockIndex 203), ByShape.mark38, ByShape.mark203, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27718,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 38), (blockIndex 204), ByShape.mark38, ByShape.mark204, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27723,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 38), (blockIndex 205), ByShape.mark38, ByShape.mark205, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27720,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35127,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove560)]⟩,
     ⟨(blockIndex 38), (blockIndex 206), ByShape.mark38, ByShape.mark206, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27724,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35132,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 38), (blockIndex 207), ByShape.mark38, ByShape.mark207, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 38), (blockIndex 208), ByShape.mark38, ByShape.mark208, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 38), (blockIndex 209), ByShape.mark38, ByShape.mark209, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28622,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 38), (blockIndex 210), ByShape.mark38, ByShape.mark210, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 38), (blockIndex 211), ByShape.mark38, ByShape.mark211, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 38), (blockIndex 212), ByShape.mark38, ByShape.mark212, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 38), (blockIndex 213), ByShape.mark38, ByShape.mark213, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 38), (blockIndex 214), ByShape.mark38, ByShape.mark214, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28645,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove565)]⟩,
     ⟨(blockIndex 38), (blockIndex 215), ByShape.mark38, ByShape.mark215, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28647,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 38), (blockIndex 216), ByShape.mark38, ByShape.mark216, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28849,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35411,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 217), ByShape.mark38, ByShape.mark217, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 218), ByShape.mark38, ByShape.mark218, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 219), ByShape.mark38, ByShape.mark219, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 38), (blockIndex 220), ByShape.mark38, ByShape.mark220, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 221), ByShape.mark38, ByShape.mark221, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 38), (blockIndex 222), ByShape.mark38, ByShape.mark222, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 223), ByShape.mark38, ByShape.mark223, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 224), ByShape.mark38, ByShape.mark224, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove568)]⟩,
     ⟨(blockIndex 38), (blockIndex 225), ByShape.mark38, ByShape.mark225, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35449,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 38), (blockIndex 262), ByShape.mark38, ByShape.mark262, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 38), (blockIndex 263), ByShape.mark38, ByShape.mark263, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 38), (blockIndex 265), ByShape.mark38, ByShape.mark265, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35519,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 38), (blockIndex 266), ByShape.mark38, ByShape.mark266, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 38), (blockIndex 267), ByShape.mark38, ByShape.mark267, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3936
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3968


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 268), ByShape.mark38, ByShape.mark268, ByShape.template165, [
      (EN.Certificate.SharedKeys.v32408,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
      (EN.Certificate.SharedKeys.v35524,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 38), (blockIndex 270), ByShape.mark38, ByShape.mark270, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35529,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 38), (blockIndex 271), ByShape.mark38, ByShape.mark271, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 38), (blockIndex 272), ByShape.mark38, ByShape.mark272, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 38), (blockIndex 274), ByShape.mark38, ByShape.mark274, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 38), (blockIndex 275), ByShape.mark38, ByShape.mark275, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35541,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 38), (blockIndex 276), ByShape.mark38, ByShape.mark276, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 38), (blockIndex 277), ByShape.mark38, ByShape.mark277, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 38), (blockIndex 278), ByShape.mark38, ByShape.mark278, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 38), (blockIndex 280), ByShape.mark38, ByShape.mark280, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 38), (blockIndex 281), ByShape.mark38, ByShape.mark281, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 38), (blockIndex 282), ByShape.mark38, ByShape.mark282, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 38), (blockIndex 284), ByShape.mark38, ByShape.mark284, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 38), (blockIndex 285), ByShape.mark38, ByShape.mark285, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 38), (blockIndex 286), ByShape.mark38, ByShape.mark286, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 38), (blockIndex 287), ByShape.mark38, ByShape.mark287, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32950,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 38), (blockIndex 288), ByShape.mark38, ByShape.mark288, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 38), (blockIndex 290), ByShape.mark38, ByShape.mark290, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32949,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 38), (blockIndex 291), ByShape.mark38, ByShape.mark291, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 38), (blockIndex 292), ByShape.mark38, ByShape.mark292, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33043,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35627,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 38), (blockIndex 294), ByShape.mark38, ByShape.mark294, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33052,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 38), (blockIndex 295), ByShape.mark38, ByShape.mark295, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33033,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35611,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 38), (blockIndex 296), ByShape.mark38, ByShape.mark296, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33070,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 38), (blockIndex 297), ByShape.mark38, ByShape.mark297, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove650)]⟩,
     ⟨(blockIndex 38), (blockIndex 298), ByShape.mark38, ByShape.mark298, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove648)]⟩,
     ⟨(blockIndex 38), (blockIndex 299), ByShape.mark38, ByShape.mark299, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35627,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove650)]⟩,
     ⟨(blockIndex 38), (blockIndex 301), ByShape.mark38, ByShape.mark301, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33076,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 39), (blockIndex 39), ByShape.mark39, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 39), (blockIndex 58), ByShape.mark39, ByShape.mark58, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27723,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 39), (blockIndex 61), ByShape.mark39, ByShape.mark61, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 39), (blockIndex 62), ByShape.mark39, ByShape.mark62, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20180,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 39), (blockIndex 63), ByShape.mark39, ByShape.mark63, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3968
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4000


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 64), ByShape.mark39, ByShape.mark64, ByShape.template152, [
      (EN.Certificate.SharedKeys.v20193,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
      (EN.Certificate.SharedKeys.v28631,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 39), (blockIndex 65), ByShape.mark39, ByShape.mark65, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 39), (blockIndex 66), ByShape.mark39, ByShape.mark66, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 39), (blockIndex 67), ByShape.mark39, ByShape.mark67, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28651,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 39), (blockIndex 68), ByShape.mark39, ByShape.mark68, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 39), (blockIndex 69), ByShape.mark39, ByShape.mark69, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 70), ByShape.mark39, ByShape.mark70, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 71), ByShape.mark39, ByShape.mark71, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 72), ByShape.mark39, ByShape.mark72, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 73), ByShape.mark39, ByShape.mark73, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20337,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 74), ByShape.mark39, ByShape.mark74, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 75), ByShape.mark39, ByShape.mark75, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 76), ByShape.mark39, ByShape.mark76, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 77), ByShape.mark39, ByShape.mark77, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 39), (blockIndex 116), ByShape.mark39, ByShape.mark116, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 39), (blockIndex 117), ByShape.mark39, ByShape.mark117, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 39), (blockIndex 119), ByShape.mark39, ByShape.mark119, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 39), (blockIndex 120), ByShape.mark39, ByShape.mark120, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 39), (blockIndex 121), ByShape.mark39, ByShape.mark121, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 39), (blockIndex 122), ByShape.mark39, ByShape.mark122, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 39), (blockIndex 124), ByShape.mark39, ByShape.mark124, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 39), (blockIndex 125), ByShape.mark39, ByShape.mark125, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 39), (blockIndex 127), ByShape.mark39, ByShape.mark127, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 39), (blockIndex 128), ByShape.mark39, ByShape.mark128, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v32484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 39), (blockIndex 129), ByShape.mark39, ByShape.mark129, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 39), (blockIndex 130), ByShape.mark39, ByShape.mark130, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23609,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32523,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 39), (blockIndex 131), ByShape.mark39, ByShape.mark131, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 39), (blockIndex 133), ByShape.mark39, ByShape.mark133, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23809,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 39), (blockIndex 134), ByShape.mark39, ByShape.mark134, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23817,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 39), (blockIndex 136), ByShape.mark39, ByShape.mark136, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 39), (blockIndex 137), ByShape.mark39, ByShape.mark137, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32950,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 39), (blockIndex 138), ByShape.mark39, ByShape.mark138, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4000
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4032


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 139), ByShape.mark39, ByShape.mark139, ByShape.template156, [
      (EN.Certificate.SharedKeys.v23836,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
      (EN.Certificate.SharedKeys.v32957,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 39), (blockIndex 140), ByShape.mark39, ByShape.mark140, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 39), (blockIndex 142), ByShape.mark39, ByShape.mark142, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 39), (blockIndex 143), ByShape.mark39, ByShape.mark143, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 39), (blockIndex 145), ByShape.mark39, ByShape.mark145, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 39), (blockIndex 146), ByShape.mark39, ByShape.mark146, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33036,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 39), (blockIndex 147), ByShape.mark39, ByShape.mark147, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 39), (blockIndex 148), ByShape.mark39, ByShape.mark148, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 39), (blockIndex 149), ByShape.mark39, ByShape.mark149, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 39), (blockIndex 150), ByShape.mark39, ByShape.mark150, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 39), (blockIndex 171), ByShape.mark39, ByShape.mark171, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 39), (blockIndex 173), ByShape.mark39, ByShape.mark173, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 39), (blockIndex 174), ByShape.mark39, ByShape.mark174, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 39), (blockIndex 176), ByShape.mark39, ByShape.mark176, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25215,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 39), (blockIndex 177), ByShape.mark39, ByShape.mark177, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 39), (blockIndex 178), ByShape.mark39, ByShape.mark178, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 39), (blockIndex 179), ByShape.mark39, ByShape.mark179, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34833,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 39), (blockIndex 180), ByShape.mark39, ByShape.mark180, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25236,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 39), (blockIndex 181), ByShape.mark39, ByShape.mark181, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 39), (blockIndex 182), ByShape.mark39, ByShape.mark182, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 39), (blockIndex 184), ByShape.mark39, ByShape.mark184, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 39), (blockIndex 185), ByShape.mark39, ByShape.mark185, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove543)]⟩,
     ⟨(blockIndex 39), (blockIndex 186), ByShape.mark39, ByShape.mark186, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 39), (blockIndex 187), ByShape.mark39, ByShape.mark187, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 39), (blockIndex 188), ByShape.mark39, ByShape.mark188, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 39), (blockIndex 189), ByShape.mark39, ByShape.mark189, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove543)]⟩,
     ⟨(blockIndex 39), (blockIndex 190), ByShape.mark39, ByShape.mark190, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35052,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 39), (blockIndex 191), ByShape.mark39, ByShape.mark191, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 39), (blockIndex 192), ByShape.mark39, ByShape.mark192, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 39), (blockIndex 193), ByShape.mark39, ByShape.mark193, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 39), (blockIndex 194), ByShape.mark39, ByShape.mark194, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 39), (blockIndex 195), ByShape.mark39, ByShape.mark195, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35086,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4032
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4064


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 196), ByShape.mark39, ByShape.mark196, ByShape.template161, [
      (EN.Certificate.SharedKeys.v27596,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
      (EN.Certificate.SharedKeys.v35077,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 39), (blockIndex 197), ByShape.mark39, ByShape.mark197, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 39), (blockIndex 198), ByShape.mark39, ByShape.mark198, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 199), ByShape.mark39, ByShape.mark199, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35110,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 200), ByShape.mark39, ByShape.mark200, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35116,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 201), ByShape.mark39, ByShape.mark201, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 202), ByShape.mark39, ByShape.mark202, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35095,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 203), ByShape.mark39, ByShape.mark203, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27720,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 204), ByShape.mark39, ByShape.mark204, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27722,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 205), ByShape.mark39, ByShape.mark205, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27718,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35128,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 206), ByShape.mark39, ByShape.mark206, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27724,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 39), (blockIndex 207), ByShape.mark39, ByShape.mark207, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 208), ByShape.mark39, ByShape.mark208, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 209), ByShape.mark39, ByShape.mark209, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 210), ByShape.mark39, ByShape.mark210, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 211), ByShape.mark39, ByShape.mark211, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28642,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 212), ByShape.mark39, ByShape.mark212, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35380,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 213), ByShape.mark39, ByShape.mark213, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28651,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 214), ByShape.mark39, ByShape.mark214, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 215), ByShape.mark39, ByShape.mark215, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 39), (blockIndex 216), ByShape.mark39, ByShape.mark216, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 217), ByShape.mark39, ByShape.mark217, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 218), ByShape.mark39, ByShape.mark218, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 219), ByShape.mark39, ByShape.mark219, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 220), ByShape.mark39, ByShape.mark220, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 221), ByShape.mark39, ByShape.mark221, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 222), ByShape.mark39, ByShape.mark222, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 223), ByShape.mark39, ByShape.mark223, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 224), ByShape.mark39, ByShape.mark224, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 225), ByShape.mark39, ByShape.mark225, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 39), (blockIndex 262), ByShape.mark39, ByShape.mark262, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 39), (blockIndex 263), ByShape.mark39, ByShape.mark263, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4064
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4096


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 265), ByShape.mark39, ByShape.mark265, ByShape.template165, [
      (EN.Certificate.SharedKeys.v32395,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
      (EN.Certificate.SharedKeys.v35520,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 39), (blockIndex 266), ByShape.mark39, ByShape.mark266, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 39), (blockIndex 267), ByShape.mark39, ByShape.mark267, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35534,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 39), (blockIndex 268), ByShape.mark39, ByShape.mark268, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35525,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 39), (blockIndex 270), ByShape.mark39, ByShape.mark270, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35530,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 39), (blockIndex 271), ByShape.mark39, ByShape.mark271, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 39), (blockIndex 272), ByShape.mark39, ByShape.mark272, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 39), (blockIndex 274), ByShape.mark39, ByShape.mark274, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 39), (blockIndex 275), ByShape.mark39, ByShape.mark275, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35542,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 39), (blockIndex 276), ByShape.mark39, ByShape.mark276, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 39), (blockIndex 277), ByShape.mark39, ByShape.mark277, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32523,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 39), (blockIndex 278), ByShape.mark39, ByShape.mark278, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 39), (blockIndex 280), ByShape.mark39, ByShape.mark280, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32522,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 39), (blockIndex 281), ByShape.mark39, ByShape.mark281, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 39), (blockIndex 282), ByShape.mark39, ByShape.mark282, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 39), (blockIndex 284), ByShape.mark39, ByShape.mark284, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 39), (blockIndex 285), ByShape.mark39, ByShape.mark285, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 39), (blockIndex 286), ByShape.mark39, ByShape.mark286, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 39), (blockIndex 287), ByShape.mark39, ByShape.mark287, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32957,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 39), (blockIndex 288), ByShape.mark39, ByShape.mark288, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 39), (blockIndex 290), ByShape.mark39, ByShape.mark290, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32956,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 39), (blockIndex 291), ByShape.mark39, ByShape.mark291, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 39), (blockIndex 292), ByShape.mark39, ByShape.mark292, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 39), (blockIndex 294), ByShape.mark39, ByShape.mark294, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 39), (blockIndex 295), ByShape.mark39, ByShape.mark295, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33036,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 39), (blockIndex 296), ByShape.mark39, ByShape.mark296, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 39), (blockIndex 297), ByShape.mark39, ByShape.mark297, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 39), (blockIndex 298), ByShape.mark39, ByShape.mark298, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35639,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 39), (blockIndex 299), ByShape.mark39, ByShape.mark299, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 39), (blockIndex 301), ByShape.mark39, ByShape.mark301, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33083,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), ByShape.mark61, ByShape.mark61, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), ByShape.mark61, ByShape.mark62, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4096
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4128


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 63), ByShape.mark61, ByShape.mark63, ByShape.template176, [
      (EN.Certificate.SharedKeys.v20420,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
      (EN.Certificate.SharedKeys.v31351,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 61), (blockIndex 64), ByShape.mark61, ByShape.mark64, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 61), (blockIndex 65), ByShape.mark61, ByShape.mark65, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 61), (blockIndex 66), ByShape.mark61, ByShape.mark66, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 61), (blockIndex 67), ByShape.mark61, ByShape.mark67, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 61), (blockIndex 68), ByShape.mark61, ByShape.mark68, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 61), (blockIndex 69), ByShape.mark61, ByShape.mark69, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21131,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 70), ByShape.mark61, ByShape.mark70, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21132,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 71), ByShape.mark61, ByShape.mark71, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 72), ByShape.mark61, ByShape.mark72, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 73), ByShape.mark61, ByShape.mark73, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 74), ByShape.mark61, ByShape.mark74, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21138,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 75), ByShape.mark61, ByShape.mark75, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 76), ByShape.mark61, ByShape.mark76, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 77), ByShape.mark61, ByShape.mark77, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 61), (blockIndex 99), ByShape.mark61, ByShape.mark99, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37225,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 61), (blockIndex 100), ByShape.mark61, ByShape.mark100, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 61), (blockIndex 101), ByShape.mark61, ByShape.mark101, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 61), (blockIndex 102), ByShape.mark61, ByShape.mark102, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 61), (blockIndex 103), ByShape.mark61, ByShape.mark103, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 61), (blockIndex 104), ByShape.mark61, ByShape.mark104, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 61), (blockIndex 105), ByShape.mark61, ByShape.mark105, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37228,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 61), (blockIndex 106), ByShape.mark61, ByShape.mark106, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v37229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 61), (blockIndex 107), ByShape.mark61, ByShape.mark107, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 61), (blockIndex 108), ByShape.mark61, ByShape.mark108, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 61), (blockIndex 109), ByShape.mark61, ByShape.mark109, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29142,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 61), (blockIndex 110), ByShape.mark61, ByShape.mark110, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29144,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 61), (blockIndex 111), ByShape.mark61, ByShape.mark111, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 61), (blockIndex 112), ByShape.mark61, ByShape.mark112, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 61), (blockIndex 113), ByShape.mark61, ByShape.mark113, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29138,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 61), (blockIndex 114), ByShape.mark61, ByShape.mark114, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29145,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), ByShape.mark61, ByShape.mark115, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29147,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4128
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4160


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 116), ByShape.mark61, ByShape.mark116, ByShape.template180, [
      (EN.Certificate.SharedKeys.v28346,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
      (EN.Certificate.SharedKeys.v38287,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 61), (blockIndex 117), ByShape.mark61, ByShape.mark117, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 61), (blockIndex 118), ByShape.mark61, ByShape.mark118, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 61), (blockIndex 119), ByShape.mark61, ByShape.mark119, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 61), (blockIndex 120), ByShape.mark61, ByShape.mark120, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 61), (blockIndex 121), ByShape.mark61, ByShape.mark121, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), ByShape.mark61, ByShape.mark122, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 61), (blockIndex 123), ByShape.mark61, ByShape.mark123, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 61), (blockIndex 124), ByShape.mark61, ByShape.mark124, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31650,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), ByShape.mark61, ByShape.mark125, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31653,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), ByShape.mark61, ByShape.mark126, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), ByShape.mark61, ByShape.mark127, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31655,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), ByShape.mark61, ByShape.mark128, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 61), (blockIndex 129), ByShape.mark61, ByShape.mark129, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38400,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 61), (blockIndex 130), ByShape.mark61, ByShape.mark130, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31656,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), ByShape.mark61, ByShape.mark131, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31656,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 61), (blockIndex 132), ByShape.mark61, ByShape.mark132, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31658,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 61), (blockIndex 133), ByShape.mark61, ByShape.mark133, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 61), (blockIndex 134), ByShape.mark61, ByShape.mark134, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 61), (blockIndex 135), ByShape.mark61, ByShape.mark135, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 61), (blockIndex 136), ByShape.mark61, ByShape.mark136, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 61), (blockIndex 137), ByShape.mark61, ByShape.mark137, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 61), (blockIndex 138), ByShape.mark61, ByShape.mark138, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 61), (blockIndex 139), ByShape.mark61, ByShape.mark139, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 61), (blockIndex 140), ByShape.mark61, ByShape.mark140, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29209,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38915,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 61), (blockIndex 141), ByShape.mark61, ByShape.mark141, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29213,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 61), (blockIndex 142), ByShape.mark61, ByShape.mark142, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31769,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39032,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 143), ByShape.mark61, ByShape.mark143, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39034,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 144), ByShape.mark61, ByShape.mark144, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 145), ByShape.mark61, ByShape.mark145, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31776,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 146), ByShape.mark61, ByShape.mark146, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31774,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 147), ByShape.mark61, ByShape.mark147, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31772,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4160
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4192


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 148), ByShape.mark61, ByShape.mark148, ByShape.template183, [
      (EN.Certificate.SharedKeys.v31770,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
      (EN.Certificate.SharedKeys.v39037,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 149), ByShape.mark61, ByShape.mark149, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39044,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 150), ByShape.mark61, ByShape.mark150, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 151), ByShape.mark61, ByShape.mark151, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39042,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 61), (blockIndex 173), ByShape.mark61, ByShape.mark173, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 174), ByShape.mark61, ByShape.mark174, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 175), ByShape.mark61, ByShape.mark175, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 176), ByShape.mark61, ByShape.mark176, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 177), ByShape.mark61, ByShape.mark177, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 178), ByShape.mark61, ByShape.mark178, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 179), ByShape.mark61, ByShape.mark179, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 180), ByShape.mark61, ByShape.mark180, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 61), (blockIndex 181), ByShape.mark61, ByShape.mark181, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38404,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 182), ByShape.mark61, ByShape.mark182, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31653,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 183), ByShape.mark61, ByShape.mark183, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31676,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 184), ByShape.mark61, ByShape.mark184, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 185), ByShape.mark61, ByShape.mark185, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v38405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 186), ByShape.mark61, ByShape.mark186, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31677,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 187), ByShape.mark61, ByShape.mark187, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31677,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v38410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 188), ByShape.mark61, ByShape.mark188, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31668,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 189), ByShape.mark61, ByShape.mark189, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31679,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 61), (blockIndex 190), ByShape.mark61, ByShape.mark190, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove569)]⟩,
     ⟨(blockIndex 61), (blockIndex 192), ByShape.mark61, ByShape.mark192, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove569)]⟩,
     ⟨(blockIndex 61), (blockIndex 193), ByShape.mark61, ByShape.mark193, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove570)]⟩,
     ⟨(blockIndex 61), (blockIndex 194), ByShape.mark61, ByShape.mark194, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove569)]⟩,
     ⟨(blockIndex 61), (blockIndex 195), ByShape.mark61, ByShape.mark195, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove569)]⟩,
     ⟨(blockIndex 61), (blockIndex 196), ByShape.mark61, ByShape.mark196, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove569)]⟩,
     ⟨(blockIndex 61), (blockIndex 197), ByShape.mark61, ByShape.mark197, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37237,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove569)]⟩,
     ⟨(blockIndex 61), (blockIndex 198), ByShape.mark61, ByShape.mark198, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 61), (blockIndex 199), ByShape.mark61, ByShape.mark199, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 61), (blockIndex 200), ByShape.mark61, ByShape.mark200, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 61), (blockIndex 201), ByShape.mark61, ByShape.mark201, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4192
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4224


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 202), ByShape.mark61, ByShape.mark202, ByShape.template187, [
      (EN.Certificate.SharedKeys.v29177,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
      (EN.Certificate.SharedKeys.v37329,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 61), (blockIndex 203), ByShape.mark61, ByShape.mark203, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 61), (blockIndex 204), ByShape.mark61, ByShape.mark204, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 61), (blockIndex 205), ByShape.mark61, ByShape.mark205, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29151,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 61), (blockIndex 206), ByShape.mark61, ByShape.mark206, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29181,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 61), (blockIndex 207), ByShape.mark61, ByShape.mark207, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29241,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38918,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 208), ByShape.mark61, ByShape.mark208, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 209), ByShape.mark61, ByShape.mark209, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 210), ByShape.mark61, ByShape.mark210, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38919,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 211), ByShape.mark61, ByShape.mark211, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29242,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 212), ByShape.mark61, ByShape.mark212, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29243,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38924,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 213), ByShape.mark61, ByShape.mark213, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 214), ByShape.mark61, ByShape.mark214, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29217,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38921,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 215), ByShape.mark61, ByShape.mark215, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29247,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 61), (blockIndex 216), ByShape.mark61, ByShape.mark216, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31811,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39057,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 217), ByShape.mark61, ByShape.mark217, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39034,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 218), ByShape.mark61, ByShape.mark218, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 219), ByShape.mark61, ByShape.mark219, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 220), ByShape.mark61, ByShape.mark220, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39046,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 221), ByShape.mark61, ByShape.mark221, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39067,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 222), ByShape.mark61, ByShape.mark222, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39063,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 223), ByShape.mark61, ByShape.mark223, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 224), ByShape.mark61, ByShape.mark224, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39060,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 225), ByShape.mark61, ByShape.mark225, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31818,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 61), (blockIndex 226), ByShape.mark61, ByShape.mark226, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37043,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 61), (blockIndex 227), ByShape.mark61, ByShape.mark227, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37045,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 61), (blockIndex 228), ByShape.mark61, ByShape.mark228, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 61), (blockIndex 229), ByShape.mark61, ByShape.mark229, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37049,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41138,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 61), (blockIndex 230), ByShape.mark61, ByShape.mark230, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37038,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 61), (blockIndex 231), ByShape.mark61, ByShape.mark231, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37041,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 61), (blockIndex 232), ByShape.mark61, ByShape.mark232, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37048,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41127,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 61), (blockIndex 233), ByShape.mark61, ByShape.mark233, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41128,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove609)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4224
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4256


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 234), ByShape.mark61, ByShape.mark234, ByShape.template191, [
      (EN.Certificate.SharedKeys.v38796,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
      (EN.Certificate.SharedKeys.v41166,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 61), (blockIndex 235), ByShape.mark61, ByShape.mark235, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38799,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41167,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 61), (blockIndex 236), ByShape.mark61, ByShape.mark236, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 61), (blockIndex 237), ByShape.mark61, ByShape.mark237, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 61), (blockIndex 238), ByShape.mark61, ByShape.mark238, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38802,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41146,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 61), (blockIndex 239), ByShape.mark61, ByShape.mark239, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38797,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 61), (blockIndex 240), ByShape.mark61, ByShape.mark240, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 61), (blockIndex 241), ByShape.mark61, ByShape.mark241, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41158,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 61), (blockIndex 242), ByShape.mark61, ByShape.mark242, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38806,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 61), (blockIndex 243), ByShape.mark61, ByShape.mark243, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37250,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41228,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 244), ByShape.mark61, ByShape.mark244, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37254,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 245), ByShape.mark61, ByShape.mark245, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37257,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 246), ByShape.mark61, ByShape.mark246, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37258,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 247), ByShape.mark61, ByShape.mark247, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 248), ByShape.mark61, ByShape.mark248, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37251,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41190,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 249), ByShape.mark61, ByShape.mark249, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37255,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 250), ByShape.mark61, ByShape.mark250, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37259,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 251), ByShape.mark61, ByShape.mark251, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37260,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41220,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 61), (blockIndex 252), ByShape.mark61, ByShape.mark252, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 253), ByShape.mark61, ByShape.mark253, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38958,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 254), ByShape.mark61, ByShape.mark254, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38962,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 255), ByShape.mark61, ByShape.mark255, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38963,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 256), ByShape.mark61, ByShape.mark256, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38961,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41269,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 257), ByShape.mark61, ByShape.mark257, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38956,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 258), ByShape.mark61, ByShape.mark258, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38955,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 259), ByShape.mark61, ByShape.mark259, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38959,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 260), ByShape.mark61, ByShape.mark260, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38964,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 261), ByShape.mark61, ByShape.mark261, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38965,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 61), (blockIndex 262), ByShape.mark61, ByShape.mark262, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41236,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 61), (blockIndex 263), ByShape.mark61, ByShape.mark263, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37254,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 61), (blockIndex 264), ByShape.mark61, ByShape.mark264, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 61), (blockIndex 265), ByShape.mark61, ByShape.mark265, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41237,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4256
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4288


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 266), ByShape.mark61, ByShape.mark266, ByShape.template194, [
      (EN.Certificate.SharedKeys.v37289,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
      (EN.Certificate.SharedKeys.v41242,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 61), (blockIndex 267), ByShape.mark61, ByShape.mark267, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37273,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 61), (blockIndex 268), ByShape.mark61, ByShape.mark268, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37264,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41191,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 61), (blockIndex 269), ByShape.mark61, ByShape.mark269, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41221,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 61), (blockIndex 270), ByShape.mark61, ByShape.mark270, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 61), (blockIndex 271), ByShape.mark61, ByShape.mark271, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38996,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 272), ByShape.mark61, ByShape.mark272, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38958,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 273), ByShape.mark61, ByShape.mark273, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39001,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 274), ByShape.mark61, ByShape.mark274, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39000,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 275), ByShape.mark61, ByShape.mark275, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41270,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 276), ByShape.mark61, ByShape.mark276, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38997,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 277), ByShape.mark61, ByShape.mark277, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38979,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41331,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 278), ByShape.mark61, ByShape.mark278, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38969,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 279), ByShape.mark61, ByShape.mark279, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 280), ByShape.mark61, ByShape.mark280, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 61), (blockIndex 281), ByShape.mark61, ByShape.mark281, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 282), ByShape.mark61, ByShape.mark282, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41385,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 283), ByShape.mark61, ByShape.mark283, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 284), ByShape.mark61, ByShape.mark284, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 285), ByShape.mark61, ByShape.mark285, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 286), ByShape.mark61, ByShape.mark286, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 287), ByShape.mark61, ByShape.mark287, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 288), ByShape.mark61, ByShape.mark288, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 61), (blockIndex 289), ByShape.mark61, ByShape.mark289, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 61), (blockIndex 290), ByShape.mark61, ByShape.mark290, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 61), (blockIndex 291), ByShape.mark61, ByShape.mark291, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 61), (blockIndex 292), ByShape.mark61, ByShape.mark292, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 61), (blockIndex 293), ByShape.mark61, ByShape.mark293, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39833,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 61), (blockIndex 294), ByShape.mark61, ByShape.mark294, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 61), (blockIndex 295), ByShape.mark61, ByShape.mark295, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 61), (blockIndex 296), ByShape.mark61, ByShape.mark296, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 61), (blockIndex 297), ByShape.mark61, ByShape.mark297, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39825,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4288
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4320


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 298), ByShape.mark61, ByShape.mark298, ByShape.template197, [
      (EN.Certificate.SharedKeys.v39830,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
      (EN.Certificate.SharedKeys.v41448,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 61), (blockIndex 299), ByShape.mark61, ByShape.mark299, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 61), (blockIndex 300), ByShape.mark61, ByShape.mark300, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 61), (blockIndex 301), ByShape.mark61, ByShape.mark301, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), ByShape.mark63, ByShape.mark63, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), ByShape.mark63, ByShape.mark64, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), ByShape.mark63, ByShape.mark65, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 63), (blockIndex 66), ByShape.mark63, ByShape.mark66, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 63), (blockIndex 67), ByShape.mark63, ByShape.mark67, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 63), (blockIndex 68), ByShape.mark63, ByShape.mark68, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 63), (blockIndex 69), ByShape.mark63, ByShape.mark69, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 63), (blockIndex 70), ByShape.mark63, ByShape.mark70, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 63), (blockIndex 71), ByShape.mark63, ByShape.mark71, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21147,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 63), (blockIndex 72), ByShape.mark63, ByShape.mark72, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21148,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 63), (blockIndex 73), ByShape.mark63, ByShape.mark73, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 63), (blockIndex 74), ByShape.mark63, ByShape.mark74, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21151,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31495,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 63), (blockIndex 75), ByShape.mark63, ByShape.mark75, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 63), (blockIndex 76), ByShape.mark63, ByShape.mark76, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 63), (blockIndex 77), ByShape.mark63, ByShape.mark77, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31496,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 63), (blockIndex 100), ByShape.mark63, ByShape.mark100, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 63), (blockIndex 102), ByShape.mark63, ByShape.mark102, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 63), (blockIndex 103), ByShape.mark63, ByShape.mark103, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 63), (blockIndex 104), ByShape.mark63, ByShape.mark104, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37234,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 63), (blockIndex 105), ByShape.mark63, ByShape.mark105, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 63), (blockIndex 106), ByShape.mark63, ByShape.mark106, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 63), (blockIndex 107), ByShape.mark63, ByShape.mark107, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29142,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 63), (blockIndex 108), ByShape.mark63, ByShape.mark108, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 63), (blockIndex 109), ByShape.mark63, ByShape.mark109, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 63), (blockIndex 110), ByShape.mark63, ByShape.mark110, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 63), (blockIndex 111), ByShape.mark63, ByShape.mark111, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29183,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 63), (blockIndex 112), ByShape.mark63, ByShape.mark112, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 63), (blockIndex 113), ByShape.mark63, ByShape.mark113, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4320
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4352


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 114), ByShape.mark63, ByShape.mark114, ByShape.template179, [
      (EN.Certificate.SharedKeys.v29185,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
      (EN.Certificate.SharedKeys.v37357,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 63), (blockIndex 115), ByShape.mark63, ByShape.mark115, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 63), (blockIndex 116), ByShape.mark63, ByShape.mark116, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 63), (blockIndex 117), ByShape.mark63, ByShape.mark117, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 63), (blockIndex 118), ByShape.mark63, ByShape.mark118, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 63), (blockIndex 119), ByShape.mark63, ByShape.mark119, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 63), (blockIndex 120), ByShape.mark63, ByShape.mark120, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 63), (blockIndex 121), ByShape.mark63, ByShape.mark121, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 63), (blockIndex 122), ByShape.mark63, ByShape.mark122, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28336,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 63), (blockIndex 123), ByShape.mark63, ByShape.mark123, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 63), (blockIndex 124), ByShape.mark63, ByShape.mark124, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 63), (blockIndex 125), ByShape.mark63, ByShape.mark125, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 63), (blockIndex 126), ByShape.mark63, ByShape.mark126, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 63), (blockIndex 127), ByShape.mark63, ByShape.mark127, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 63), (blockIndex 128), ByShape.mark63, ByShape.mark128, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31681,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 63), (blockIndex 129), ByShape.mark63, ByShape.mark129, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 63), (blockIndex 130), ByShape.mark63, ByShape.mark130, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 63), (blockIndex 131), ByShape.mark63, ByShape.mark131, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 63), (blockIndex 132), ByShape.mark63, ByShape.mark132, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 63), (blockIndex 133), ByShape.mark63, ByShape.mark133, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 63), (blockIndex 134), ByShape.mark63, ByShape.mark134, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38919,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 63), (blockIndex 135), ByShape.mark63, ByShape.mark135, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29263,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 63), (blockIndex 136), ByShape.mark63, ByShape.mark136, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 63), (blockIndex 137), ByShape.mark63, ByShape.mark137, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 63), (blockIndex 138), ByShape.mark63, ByShape.mark138, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29221,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 63), (blockIndex 139), ByShape.mark63, ByShape.mark139, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29251,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 63), (blockIndex 140), ByShape.mark63, ByShape.mark140, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29256,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 63), (blockIndex 141), ByShape.mark63, ByShape.mark141, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29265,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 63), (blockIndex 142), ByShape.mark63, ByShape.mark142, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 143), ByShape.mark63, ByShape.mark143, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 144), ByShape.mark63, ByShape.mark144, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 145), ByShape.mark63, ByShape.mark145, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39069,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4352
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4384


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 146), ByShape.mark63, ByShape.mark146, ByShape.template183, [
      (EN.Certificate.SharedKeys.v31820,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
      (EN.Certificate.SharedKeys.v39047,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 147), ByShape.mark63, ByShape.mark147, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 148), ByShape.mark63, ByShape.mark148, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31786,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 149), ByShape.mark63, ByShape.mark149, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 150), ByShape.mark63, ByShape.mark150, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 151), ByShape.mark63, ByShape.mark151, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 63), (blockIndex 173), ByShape.mark63, ByShape.mark173, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 63), (blockIndex 174), ByShape.mark63, ByShape.mark174, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 63), (blockIndex 175), ByShape.mark63, ByShape.mark175, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 63), (blockIndex 176), ByShape.mark63, ByShape.mark176, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 63), (blockIndex 177), ByShape.mark63, ByShape.mark177, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 63), (blockIndex 178), ByShape.mark63, ByShape.mark178, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28338,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 63), (blockIndex 179), ByShape.mark63, ByShape.mark179, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 63), (blockIndex 180), ByShape.mark63, ByShape.mark180, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 63), (blockIndex 181), ByShape.mark63, ByShape.mark181, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31676,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 182), ByShape.mark63, ByShape.mark182, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31655,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 183), ByShape.mark63, ByShape.mark183, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 184), ByShape.mark63, ByShape.mark184, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 185), ByShape.mark63, ByShape.mark185, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v38407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 63), (blockIndex 186), ByShape.mark63, ByShape.mark186, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 187), ByShape.mark63, ByShape.mark187, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v38425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 188), ByShape.mark63, ByShape.mark188, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 189), ByShape.mark63, ByShape.mark189, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 63), (blockIndex 192), ByShape.mark63, ByShape.mark192, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove570)]⟩,
     ⟨(blockIndex 63), (blockIndex 194), ByShape.mark63, ByShape.mark194, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37244,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove570)]⟩,
     ⟨(blockIndex 63), (blockIndex 195), ByShape.mark63, ByShape.mark195, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37241,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove570)]⟩,
     ⟨(blockIndex 63), (blockIndex 196), ByShape.mark63, ByShape.mark196, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove571)]⟩,
     ⟨(blockIndex 63), (blockIndex 197), ByShape.mark63, ByShape.mark197, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27331,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove569)]⟩,
     ⟨(blockIndex 63), (blockIndex 198), ByShape.mark63, ByShape.mark198, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 63), (blockIndex 199), ByShape.mark63, ByShape.mark199, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29144,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 63), (blockIndex 200), ByShape.mark63, ByShape.mark200, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 63), (blockIndex 201), ByShape.mark63, ByShape.mark201, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4384
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4416


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 202), ByShape.mark63, ByShape.mark202, ByShape.template187, [
      (EN.Certificate.SharedKeys.v29189,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
      (EN.Certificate.SharedKeys.v37331,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 63), (blockIndex 203), ByShape.mark63, ByShape.mark203, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 63), (blockIndex 204), ByShape.mark63, ByShape.mark204, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 63), (blockIndex 205), ByShape.mark63, ByShape.mark205, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 63), (blockIndex 206), ByShape.mark63, ByShape.mark206, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 63), (blockIndex 207), ByShape.mark63, ByShape.mark207, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 208), ByShape.mark63, ByShape.mark208, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 209), ByShape.mark63, ByShape.mark209, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29266,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 210), ByShape.mark63, ByShape.mark210, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 211), ByShape.mark63, ByShape.mark211, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 212), ByShape.mark63, ByShape.mark212, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29257,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38940,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 213), ByShape.mark63, ByShape.mark213, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 214), ByShape.mark63, ByShape.mark214, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 63), (blockIndex 215), ByShape.mark63, ByShape.mark215, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29267,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 216), ByShape.mark63, ByShape.mark216, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 217), ByShape.mark63, ByShape.mark217, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31776,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 218), ByShape.mark63, ByShape.mark218, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39078,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 219), ByShape.mark63, ByShape.mark219, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39069,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 220), ByShape.mark63, ByShape.mark220, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31821,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39048,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 221), ByShape.mark63, ByShape.mark221, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39086,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 222), ByShape.mark63, ByShape.mark222, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31833,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39082,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 223), ByShape.mark63, ByShape.mark223, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31806,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 224), ByShape.mark63, ByShape.mark224, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31787,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 225), ByShape.mark63, ByShape.mark225, ByShape.template189, [
       (EN.Certificate.SharedKeys.v31836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v39084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 226), ByShape.mark63, ByShape.mark226, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v41137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 63), (blockIndex 227), ByShape.mark63, ByShape.mark227, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37049,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove293),
       (EN.Certificate.SharedKeys.v41138,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove609)]⟩,
     ⟨(blockIndex 63), (blockIndex 230), ByShape.mark63, ByShape.mark230, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37041,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 63), (blockIndex 231), ByShape.mark63, ByShape.mark231, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37038,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v41139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 63), (blockIndex 232), ByShape.mark63, ByShape.mark232, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37044,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v41129,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 63), (blockIndex 233), ByShape.mark63, ByShape.mark233, ByShape.template190, [
       (EN.Certificate.SharedKeys.v37046,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v41130,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove609)]⟩,
     ⟨(blockIndex 63), (blockIndex 234), ByShape.mark63, ByShape.mark234, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 63), (blockIndex 235), ByShape.mark63, ByShape.mark235, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v41169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4416
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4448


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 236), ByShape.mark63, ByShape.mark236, ByShape.template191, [
      (EN.Certificate.SharedKeys.v38826,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
      (EN.Certificate.SharedKeys.v41174,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 63), (blockIndex 237), ByShape.mark63, ByShape.mark237, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 63), (blockIndex 238), ByShape.mark63, ByShape.mark238, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41147,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 63), (blockIndex 239), ByShape.mark63, ByShape.mark239, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 63), (blockIndex 240), ByShape.mark63, ByShape.mark240, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v41179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 63), (blockIndex 241), ByShape.mark63, ByShape.mark241, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41160,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 63), (blockIndex 242), ByShape.mark63, ByShape.mark242, ByShape.template191, [
       (EN.Certificate.SharedKeys.v38829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v41161,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 63), (blockIndex 243), ByShape.mark63, ByShape.mark243, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37257,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 244), ByShape.mark63, ByShape.mark244, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41237,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 245), ByShape.mark63, ByShape.mark245, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41243,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 246), ByShape.mark63, ByShape.mark246, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41244,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 247), ByShape.mark63, ByShape.mark247, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 248), ByShape.mark63, ByShape.mark248, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37267,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41192,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 249), ByShape.mark63, ByShape.mark249, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41248,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 250), ByShape.mark63, ByShape.mark250, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41213,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 251), ByShape.mark63, ByShape.mark251, ByShape.template192, [
       (EN.Certificate.SharedKeys.v37309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v41222,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 63), (blockIndex 252), ByShape.mark63, ByShape.mark252, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38962,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 253), ByShape.mark63, ByShape.mark253, ByShape.template193, [
       (EN.Certificate.SharedKeys.v39000,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 254), ByShape.mark63, ByShape.mark254, ByShape.template193, [
       (EN.Certificate.SharedKeys.v39022,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41334,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 255), ByShape.mark63, ByShape.mark255, ByShape.template193, [
       (EN.Certificate.SharedKeys.v39023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 256), ByShape.mark63, ByShape.mark256, ByShape.template193, [
       (EN.Certificate.SharedKeys.v39018,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41271,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 257), ByShape.mark63, ByShape.mark257, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38983,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41337,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 258), ByShape.mark63, ByShape.mark258, ByShape.template193, [
       (EN.Certificate.SharedKeys.v38973,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 259), ByShape.mark63, ByShape.mark259, ByShape.template193, [
       (EN.Certificate.SharedKeys.v39007,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 260), ByShape.mark63, ByShape.mark260, ByShape.template193, [
       (EN.Certificate.SharedKeys.v39024,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 261), ByShape.mark63, ByShape.mark261, ByShape.template193, [
       (EN.Certificate.SharedKeys.v39025,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove308),
       (EN.Certificate.SharedKeys.v41313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 63), (blockIndex 262), ByShape.mark63, ByShape.mark262, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 63), (blockIndex 263), ByShape.mark63, ByShape.mark263, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37258,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 63), (blockIndex 264), ByShape.mark63, ByShape.mark264, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41249,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 63), (blockIndex 265), ByShape.mark63, ByShape.mark265, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41244,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 63), (blockIndex 266), ByShape.mark63, ByShape.mark266, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41253,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 63), (blockIndex 267), ByShape.mark63, ByShape.mark267, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37277,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41251,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4448
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4480


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 268), ByShape.mark63, ByShape.mark268, ByShape.template194, [
      (EN.Certificate.SharedKeys.v37268,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
      (EN.Certificate.SharedKeys.v41193,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 63), (blockIndex 269), ByShape.mark63, ByShape.mark269, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41223,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 63), (blockIndex 270), ByShape.mark63, ByShape.mark270, ByShape.template194, [
       (EN.Certificate.SharedKeys.v37311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v41214,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove651)]⟩,
     ⟨(blockIndex 63), (blockIndex 271), ByShape.mark63, ByShape.mark271, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39001,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 272), ByShape.mark63, ByShape.mark272, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38963,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 273), ByShape.mark63, ByShape.mark273, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 274), ByShape.mark63, ByShape.mark274, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 275), ByShape.mark63, ByShape.mark275, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39019,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 276), ByShape.mark63, ByShape.mark276, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39008,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 277), ByShape.mark63, ByShape.mark277, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38984,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 278), ByShape.mark63, ByShape.mark278, ByShape.template195, [
       (EN.Certificate.SharedKeys.v38974,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 279), ByShape.mark63, ByShape.mark279, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39028,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 280), ByShape.mark63, ByShape.mark280, ByShape.template195, [
       (EN.Certificate.SharedKeys.v39027,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove329),
       (EN.Certificate.SharedKeys.v41305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove653)]⟩,
     ⟨(blockIndex 63), (blockIndex 281), ByShape.mark63, ByShape.mark281, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 282), ByShape.mark63, ByShape.mark282, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v41387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 63), (blockIndex 283), ByShape.mark63, ByShape.mark283, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 284), ByShape.mark63, ByShape.mark284, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 285), ByShape.mark63, ByShape.mark285, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 286), ByShape.mark63, ByShape.mark286, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v41362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 287), ByShape.mark63, ByShape.mark287, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove333),
       (EN.Certificate.SharedKeys.v41397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 288), ByShape.mark63, ByShape.mark288, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove335),
       (EN.Certificate.SharedKeys.v41363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 63), (blockIndex 289), ByShape.mark63, ByShape.mark289, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 290), ByShape.mark63, ByShape.mark290, ByShape.template196, [
       (EN.Certificate.SharedKeys.v37570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove332),
       (EN.Certificate.SharedKeys.v41379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove656)]⟩,
     ⟨(blockIndex 63), (blockIndex 291), ByShape.mark63, ByShape.mark291, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39833,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 292), ByShape.mark63, ByShape.mark292, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v41444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 63), (blockIndex 293), ByShape.mark63, ByShape.mark293, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41449,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 294), ByShape.mark63, ByShape.mark294, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39852,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 295), ByShape.mark63, ByShape.mark295, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 296), ByShape.mark63, ByShape.mark296, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 297), ByShape.mark63, ByShape.mark297, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v41419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 298), ByShape.mark63, ByShape.mark298, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v41454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 299), ByShape.mark63, ByShape.mark299, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove341),
       (EN.Certificate.SharedKeys.v41420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4480
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4512


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 300), ByShape.mark63, ByShape.mark300, ByShape.template197, [
      (EN.Certificate.SharedKeys.v39853,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
      (EN.Certificate.SharedKeys.v41435,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 301), ByShape.mark63, ByShape.mark301, ByShape.template197, [
       (EN.Certificate.SharedKeys.v39854,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v41436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 65), (blockIndex 65), ByShape.mark65, ByShape.mark65, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 65), (blockIndex 66), ByShape.mark65, ByShape.mark66, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove437)]⟩,
     ⟨(blockIndex 65), (blockIndex 67), ByShape.mark65, ByShape.mark67, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove436)]⟩,
     ⟨(blockIndex 65), (blockIndex 68), ByShape.mark65, ByShape.mark68, ByShape.template176, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove438)]⟩,
     ⟨(blockIndex 65), (blockIndex 69), ByShape.mark65, ByShape.mark69, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21138,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 65), (blockIndex 70), ByShape.mark65, ByShape.mark70, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 65), (blockIndex 71), ByShape.mark65, ByShape.mark71, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21151,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31495,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 65), (blockIndex 72), ByShape.mark65, ByShape.mark72, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 65), (blockIndex 73), ByShape.mark65, ByShape.mark73, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21146,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 65), (blockIndex 74), ByShape.mark65, ByShape.mark74, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21165,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 65), (blockIndex 75), ByShape.mark65, ByShape.mark75, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21157,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 65), (blockIndex 76), ByShape.mark65, ByShape.mark76, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21166,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove439)]⟩,
     ⟨(blockIndex 65), (blockIndex 77), ByShape.mark65, ByShape.mark77, ByShape.template177, [
       (EN.Certificate.SharedKeys.v21160,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v31505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove440)]⟩,
     ⟨(blockIndex 65), (blockIndex 103), ByShape.mark65, ByShape.mark103, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 65), (blockIndex 104), ByShape.mark65, ByShape.mark104, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove454)]⟩,
     ⟨(blockIndex 65), (blockIndex 105), ByShape.mark65, ByShape.mark105, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v37242,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 65), (blockIndex 106), ByShape.mark65, ByShape.mark106, ByShape.template178, [
       (EN.Certificate.SharedKeys.v27322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove455)]⟩,
     ⟨(blockIndex 65), (blockIndex 107), ByShape.mark65, ByShape.mark107, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 108), ByShape.mark65, ByShape.mark108, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 109), ByShape.mark65, ByShape.mark109, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 110), ByShape.mark65, ByShape.mark110, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 111), ByShape.mark65, ByShape.mark111, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29170,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 112), ByShape.mark65, ByShape.mark112, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29167,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 113), ByShape.mark65, ByShape.mark113, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29150,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 114), ByShape.mark65, ByShape.mark114, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 115), ByShape.mark65, ByShape.mark115, ByShape.template179, [
       (EN.Certificate.SharedKeys.v29174,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v37381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove456)]⟩,
     ⟨(blockIndex 65), (blockIndex 116), ByShape.mark65, ByShape.mark116, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 65), (blockIndex 117), ByShape.mark65, ByShape.mark117, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 65), (blockIndex 118), ByShape.mark65, ByShape.mark118, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 65), (blockIndex 119), ByShape.mark65, ByShape.mark119, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4512
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4544


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 120), ByShape.mark65, ByShape.mark120, ByShape.template180, [
      (EN.Certificate.SharedKeys.v28352,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
      (EN.Certificate.SharedKeys.v38332,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 65), (blockIndex 121), ByShape.mark65, ByShape.mark121, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 65), (blockIndex 122), ByShape.mark65, ByShape.mark122, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28334,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 65), (blockIndex 123), ByShape.mark65, ByShape.mark123, ByShape.template180, [
       (EN.Certificate.SharedKeys.v28355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v38337,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove473)]⟩,
     ⟨(blockIndex 65), (blockIndex 124), ByShape.mark65, ByShape.mark124, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38400,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 65), (blockIndex 125), ByShape.mark65, ByShape.mark125, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31668,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 65), (blockIndex 126), ByShape.mark65, ByShape.mark126, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 65), (blockIndex 127), ByShape.mark65, ByShape.mark127, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 65), (blockIndex 128), ByShape.mark65, ByShape.mark128, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 65), (blockIndex 129), ByShape.mark65, ByShape.mark129, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31667,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 65), (blockIndex 130), ByShape.mark65, ByShape.mark130, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31671,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 65), (blockIndex 131), ByShape.mark65, ByShape.mark131, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31671,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v38434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove475)]⟩,
     ⟨(blockIndex 65), (blockIndex 132), ByShape.mark65, ByShape.mark132, ByShape.template181, [
       (EN.Certificate.SharedKeys.v31673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v38436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove476)]⟩,
     ⟨(blockIndex 65), (blockIndex 133), ByShape.mark65, ByShape.mark133, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 65), (blockIndex 134), ByShape.mark65, ByShape.mark134, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 65), (blockIndex 135), ByShape.mark65, ByShape.mark135, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 65), (blockIndex 136), ByShape.mark65, ByShape.mark136, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 65), (blockIndex 137), ByShape.mark65, ByShape.mark137, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29224,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 65), (blockIndex 138), ByShape.mark65, ByShape.mark138, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 65), (blockIndex 139), ByShape.mark65, ByShape.mark139, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 65), (blockIndex 140), ByShape.mark65, ByShape.mark140, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38940,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 65), (blockIndex 141), ByShape.mark65, ByShape.mark141, ByShape.template182, [
       (EN.Certificate.SharedKeys.v29232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v38943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove480)]⟩,
     ⟨(blockIndex 65), (blockIndex 142), ByShape.mark65, ByShape.mark142, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31772,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 143), ByShape.mark65, ByShape.mark143, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 144), ByShape.mark65, ByShape.mark144, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 145), ByShape.mark65, ByShape.mark145, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31806,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 146), ByShape.mark65, ByShape.mark146, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 147), ByShape.mark65, ByShape.mark147, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31802,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 148), ByShape.mark65, ByShape.mark148, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 149), ByShape.mark65, ByShape.mark149, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39107,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 150), ByShape.mark65, ByShape.mark150, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩,
     ⟨(blockIndex 65), (blockIndex 151), ByShape.mark65, ByShape.mark151, ByShape.template183, [
       (EN.Certificate.SharedKeys.v31810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v39105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove482)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4544
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives4576


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 173), ByShape.mark65, ByShape.mark173, ByShape.template184, [
      (EN.Certificate.SharedKeys.v28313,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
      (EN.Certificate.SharedKeys.v38305,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 65), (blockIndex 174), ByShape.mark65, ByShape.mark174, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 65), (blockIndex 175), ByShape.mark65, ByShape.mark175, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 65), (blockIndex 176), ByShape.mark65, ByShape.mark176, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 65), (blockIndex 177), ByShape.mark65, ByShape.mark177, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 65), (blockIndex 178), ByShape.mark65, ByShape.mark178, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 65), (blockIndex 179), ByShape.mark65, ByShape.mark179, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 65), (blockIndex 180), ByShape.mark65, ByShape.mark180, ByShape.template184, [
       (EN.Certificate.SharedKeys.v28320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v38349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove545)]⟩,
     ⟨(blockIndex 65), (blockIndex 181), ByShape.mark65, ByShape.mark181, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31677,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 182), ByShape.mark65, ByShape.mark182, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31656,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 183), ByShape.mark65, ByShape.mark183, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 184), ByShape.mark65, ByShape.mark184, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 185), ByShape.mark65, ByShape.mark185, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v38414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove548)]⟩,
     ⟨(blockIndex 65), (blockIndex 186), ByShape.mark65, ByShape.mark186, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 187), ByShape.mark65, ByShape.mark187, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38439,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 188), ByShape.mark65, ByShape.mark188, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31671,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 189), ByShape.mark65, ByShape.mark189, ByShape.template185, [
       (EN.Certificate.SharedKeys.v31694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v38445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 194), ByShape.mark65, ByShape.mark194, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27332,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37245,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove572)]⟩,
     ⟨(blockIndex 65), (blockIndex 196), ByShape.mark65, ByShape.mark196, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove244),
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove571)]⟩,
     ⟨(blockIndex 65), (blockIndex 197), ByShape.mark65, ByShape.mark197, ByShape.template186, [
       (EN.Certificate.SharedKeys.v27333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v37246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove572)]⟩,
     ⟨(blockIndex 65), (blockIndex 198), ByShape.mark65, ByShape.mark198, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 199), ByShape.mark65, ByShape.mark199, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29145,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 200), ByShape.mark65, ByShape.mark200, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 201), ByShape.mark65, ByShape.mark201, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 202), ByShape.mark65, ByShape.mark202, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29190,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37338,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 203), ByShape.mark65, ByShape.mark203, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 204), ByShape.mark65, ByShape.mark204, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 205), ByShape.mark65, ByShape.mark205, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29155,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 206), ByShape.mark65, ByShape.mark206, ByShape.template187, [
       (EN.Certificate.SharedKeys.v29199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v37390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove573)]⟩,
     ⟨(blockIndex 65), (blockIndex 207), ByShape.mark65, ByShape.mark207, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29242,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩,
     ⟨(blockIndex 65), (blockIndex 208), ByShape.mark65, ByShape.mark208, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove577)]⟩,
     ⟨(blockIndex 65), (blockIndex 209), ByShape.mark65, ByShape.mark209, ByShape.template188, [
       (EN.Certificate.SharedKeys.v29252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v38944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove576)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives4576
end
end
end
