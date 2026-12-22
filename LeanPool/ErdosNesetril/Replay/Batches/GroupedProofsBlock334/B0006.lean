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
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock334FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock334MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock334TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Replay.Keys.P071

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock334.B0006 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3072


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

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
    [⟨(blockIndex 62), (blockIndex 292), mark62, mark292, template179, [
      (EN.Certificate.SharedKeys.v35416, maskMove366), (EN.Certificate.SharedKeys.v36357,
      maskMove729)]⟩,
     ⟨(blockIndex 62), (blockIndex 293), mark62, mark293, template179, [
       (EN.Certificate.SharedKeys.v35419, maskMove366), (EN.Certificate.SharedKeys.v36359,
       maskMove729)]⟩,
     ⟨(blockIndex 62), (blockIndex 295), mark62, mark295, template180, [
       (EN.Certificate.SharedKeys.v35775, maskMove394), (EN.Certificate.SharedKeys.v36455,
       maskMove770)]⟩,
     ⟨(blockIndex 62), (blockIndex 296), mark62, mark296, template180, [
       (EN.Certificate.SharedKeys.v35783, maskMove394), (EN.Certificate.SharedKeys.v36464,
       maskMove770)]⟩,
     ⟨(blockIndex 62), (blockIndex 297), mark62, mark297, template180, [
       (EN.Certificate.SharedKeys.v35785, maskMove394), (EN.Certificate.SharedKeys.v36466,
       maskMove770)]⟩,
     ⟨(blockIndex 62), (blockIndex 299), mark62, mark299, template180, [
       (EN.Certificate.SharedKeys.v35786, maskMove394), (EN.Certificate.SharedKeys.v36470,
       maskMove770)]⟩,
     ⟨(blockIndex 62), (blockIndex 300), mark62, mark300, template180, [
       (EN.Certificate.SharedKeys.v35787, maskMove394), (EN.Certificate.SharedKeys.v36471,
       maskMove770)]⟩,
     ⟨(blockIndex 62), (blockIndex 302), mark62, mark302, template180, [
       (EN.Certificate.SharedKeys.v35788, maskMove394), (EN.Certificate.SharedKeys.v36467,
       maskMove770)]⟩,
     ⟨(blockIndex 62), (blockIndex 303), mark62, mark303, template180, [
       (EN.Certificate.SharedKeys.v35789, maskMove394), (EN.Certificate.SharedKeys.v36469,
       maskMove770)]⟩,
     ⟨(blockIndex 62), (blockIndex 305), mark62, mark305, template181, [
       (EN.Certificate.SharedKeys.v35827, maskMove398), (EN.Certificate.SharedKeys.v36527,
       maskMove774)]⟩,
     ⟨(blockIndex 62), (blockIndex 306), mark62, mark306, template181, [
       (EN.Certificate.SharedKeys.v35835, maskMove398), (EN.Certificate.SharedKeys.v36536,
       maskMove774)]⟩,
     ⟨(blockIndex 62), (blockIndex 307), mark62, mark307, template181, [
       (EN.Certificate.SharedKeys.v35837, maskMove398), (EN.Certificate.SharedKeys.v36538,
       maskMove774)]⟩,
     ⟨(blockIndex 62), (blockIndex 309), mark62, mark309, template181, [
       (EN.Certificate.SharedKeys.v35827, maskMove400), (EN.Certificate.SharedKeys.v36517,
       maskMove774)]⟩,
     ⟨(blockIndex 62), (blockIndex 310), mark62, mark310, template181, [
       (EN.Certificate.SharedKeys.v35838, maskMove398), (EN.Certificate.SharedKeys.v36542,
       maskMove774)]⟩,
     ⟨(blockIndex 62), (blockIndex 311), mark62, mark311, template181, [
       (EN.Certificate.SharedKeys.v35839, maskMove398), (EN.Certificate.SharedKeys.v36543,
       maskMove774)]⟩,
     ⟨(blockIndex 62), (blockIndex 313), mark62, mark313, template181, [
       (EN.Certificate.SharedKeys.v35838, maskMove400), (EN.Certificate.SharedKeys.v36539,
       maskMove774)]⟩,
     ⟨(blockIndex 62), (blockIndex 314), mark62, mark314, template181, [
       (EN.Certificate.SharedKeys.v35839, maskMove400), (EN.Certificate.SharedKeys.v36541,
       maskMove774)]⟩,
     ⟨(blockIndex 62), (blockIndex 316), mark62, mark316, template182, [
       (EN.Certificate.SharedKeys.v36034, maskMove407), (EN.Certificate.SharedKeys.v36588,
       maskMove785)]⟩,
     ⟨(blockIndex 62), (blockIndex 317), mark62, mark317, template182, [
       (EN.Certificate.SharedKeys.v36043, maskMove407), (EN.Certificate.SharedKeys.v36598,
       maskMove785)]⟩,
     ⟨(blockIndex 62), (blockIndex 318), mark62, mark318, template182, [
       (EN.Certificate.SharedKeys.v36045, maskMove407), (EN.Certificate.SharedKeys.v36600,
       maskMove785)]⟩,
     ⟨(blockIndex 62), (blockIndex 320), mark62, mark320, template182, [
       (EN.Certificate.SharedKeys.v36047, maskMove407), (EN.Certificate.SharedKeys.v36604,
       maskMove785)]⟩,
     ⟨(blockIndex 62), (blockIndex 321), mark62, mark321, template182, [
       (EN.Certificate.SharedKeys.v36048, maskMove407), (EN.Certificate.SharedKeys.v36605,
       maskMove785)]⟩,
     ⟨(blockIndex 62), (blockIndex 323), mark62, mark323, template182, [
       (EN.Certificate.SharedKeys.v36046, maskMove407), (EN.Certificate.SharedKeys.v36592,
       maskMove787)]⟩,
     ⟨(blockIndex 62), (blockIndex 324), mark62, mark324, template182, [
       (EN.Certificate.SharedKeys.v36049, maskMove407), (EN.Certificate.SharedKeys.v36601,
       maskMove785)]⟩,
     ⟨(blockIndex 62), (blockIndex 325), mark62, mark325, template182, [
       (EN.Certificate.SharedKeys.v36050, maskMove407), (EN.Certificate.SharedKeys.v36603,
       maskMove785)]⟩,
     ⟨(blockIndex 62), (blockIndex 327), mark62, mark327, template183, [
       (EN.Certificate.SharedKeys.v36096, maskMove414), (EN.Certificate.SharedKeys.v36638,
       maskMove792)]⟩,
     ⟨(blockIndex 62), (blockIndex 328), mark62, mark328, template183, [
       (EN.Certificate.SharedKeys.v36105, maskMove414), (EN.Certificate.SharedKeys.v36648,
       maskMove792)]⟩,
     ⟨(blockIndex 62), (blockIndex 329), mark62, mark329, template183, [
       (EN.Certificate.SharedKeys.v36107, maskMove414), (EN.Certificate.SharedKeys.v36650,
       maskMove792)]⟩,
     ⟨(blockIndex 62), (blockIndex 331), mark62, mark331, template183, [
       (EN.Certificate.SharedKeys.v36096, maskMove416), (EN.Certificate.SharedKeys.v36631,
       maskMove792)]⟩,
     ⟨(blockIndex 62), (blockIndex 332), mark62, mark332, template183, [
       (EN.Certificate.SharedKeys.v36109, maskMove414), (EN.Certificate.SharedKeys.v36654,
       maskMove792)]⟩,
     ⟨(blockIndex 62), (blockIndex 333), mark62, mark333, template183, [
       (EN.Certificate.SharedKeys.v36110, maskMove414), (EN.Certificate.SharedKeys.v36655,
       maskMove792)]⟩,
     ⟨(blockIndex 62), (blockIndex 335), mark62, mark335, template183, [
       (EN.Certificate.SharedKeys.v36108, maskMove414), (EN.Certificate.SharedKeys.v36642,
       maskMove794)]⟩] (by checked_rfl)

end Representatives3072

namespace Representatives3104


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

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
    [⟨(blockIndex 62), (blockIndex 336), mark62, mark336, template183, [
      (EN.Certificate.SharedKeys.v36109, maskMove416), (EN.Certificate.SharedKeys.v36651,
      maskMove792)]⟩,
     ⟨(blockIndex 62), (blockIndex 337), mark62, mark337, template183, [
       (EN.Certificate.SharedKeys.v36110, maskMove416), (EN.Certificate.SharedKeys.v36653,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 63), mark63, mark63, template166, [
       (EN.Certificate.SharedKeys.v19986, maskMove172), (EN.Certificate.SharedKeys.v23894,
       maskMove536)]⟩,
     ⟨(blockIndex 63), (blockIndex 64), mark63, mark64, template166, [
       (EN.Certificate.SharedKeys.v19987, maskMove172), (EN.Certificate.SharedKeys.v23895,
       maskMove536)]⟩,
     ⟨(blockIndex 63), (blockIndex 65), mark63, mark65, template166, [
       (EN.Certificate.SharedKeys.v19988, maskMove171), (EN.Certificate.SharedKeys.v23888,
       maskMove537)]⟩,
     ⟨(blockIndex 63), (blockIndex 66), mark63, mark66, template166, [
       (EN.Certificate.SharedKeys.v19989, maskMove172), (EN.Certificate.SharedKeys.v23896,
       maskMove536)]⟩,
     ⟨(blockIndex 63), (blockIndex 67), mark63, mark67, template166, [
       (EN.Certificate.SharedKeys.v19991, maskMove172), (EN.Certificate.SharedKeys.v23897,
       maskMove536)]⟩,
     ⟨(blockIndex 63), (blockIndex 68), mark63, mark68, template166, [
       (EN.Certificate.SharedKeys.v19992, maskMove172), (EN.Certificate.SharedKeys.v23898,
       maskMove536)]⟩,
     ⟨(blockIndex 63), (blockIndex 69), mark63, mark69, template166, [
       (EN.Certificate.SharedKeys.v19990, maskMove173), (EN.Certificate.SharedKeys.v23899,
       maskMove537)]⟩,
     ⟨(blockIndex 63), (blockIndex 71), mark63, mark71, template167, [
       (EN.Certificate.SharedKeys.v20443, maskMove177), (EN.Certificate.SharedKeys.v23991,
       maskMove540)]⟩,
     ⟨(blockIndex 63), (blockIndex 72), mark63, mark72, template167, [
       (EN.Certificate.SharedKeys.v20455, maskMove177), (EN.Certificate.SharedKeys.v24005,
       maskMove540)]⟩,
     ⟨(blockIndex 63), (blockIndex 73), mark63, mark73, template167, [
       (EN.Certificate.SharedKeys.v20456, maskMove177), (EN.Certificate.SharedKeys.v24006,
       maskMove540)]⟩,
     ⟨(blockIndex 63), (blockIndex 75), mark63, mark75, template167, [
       (EN.Certificate.SharedKeys.v20457, maskMove177), (EN.Certificate.SharedKeys.v24007,
       maskMove540)]⟩,
     ⟨(blockIndex 63), (blockIndex 76), mark63, mark76, template167, [
       (EN.Certificate.SharedKeys.v20458, maskMove177), (EN.Certificate.SharedKeys.v24008,
       maskMove540)]⟩,
     ⟨(blockIndex 63), (blockIndex 77), mark63, mark77, template167, [
       (EN.Certificate.SharedKeys.v20452, maskMove179), (EN.Certificate.SharedKeys.v24001,
       maskMove542)]⟩,
     ⟨(blockIndex 63), (blockIndex 78), mark63, mark78, template167, [
       (EN.Certificate.SharedKeys.v20459, maskMove177), (EN.Certificate.SharedKeys.v24009,
       maskMove540)]⟩,
     ⟨(blockIndex 63), (blockIndex 79), mark63, mark79, template168, [
       (EN.Certificate.SharedKeys.v20602, maskMove182), (EN.Certificate.SharedKeys.v24056,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 80), mark63, mark80, template168, [
       (EN.Certificate.SharedKeys.v20611, maskMove182), (EN.Certificate.SharedKeys.v24064,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 81), mark63, mark81, template168, [
       (EN.Certificate.SharedKeys.v20632, maskMove182), (EN.Certificate.SharedKeys.v24077,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 82), mark63, mark82, template168, [
       (EN.Certificate.SharedKeys.v20633, maskMove182), (EN.Certificate.SharedKeys.v24078,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 83), mark63, mark83, template168, [
       (EN.Certificate.SharedKeys.v20619, maskMove182), (EN.Certificate.SharedKeys.v24064,
       maskMove549)]⟩,
     ⟨(blockIndex 63), (blockIndex 84), mark63, mark84, template168, [
       (EN.Certificate.SharedKeys.v20634, maskMove182), (EN.Certificate.SharedKeys.v24079,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 85), mark63, mark85, template168, [
       (EN.Certificate.SharedKeys.v20636, maskMove182), (EN.Certificate.SharedKeys.v24080,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 86), mark63, mark86, template168, [
       (EN.Certificate.SharedKeys.v20637, maskMove182), (EN.Certificate.SharedKeys.v24081,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 87), mark63, mark87, template168, [
       (EN.Certificate.SharedKeys.v20635, maskMove182), (EN.Certificate.SharedKeys.v24079,
       maskMove549)]⟩,
     ⟨(blockIndex 63), (blockIndex 88), mark63, mark88, template168, [
       (EN.Certificate.SharedKeys.v20638, maskMove182), (EN.Certificate.SharedKeys.v24082,
       maskMove547)]⟩,
     ⟨(blockIndex 63), (blockIndex 105), mark63, mark105, template169, [
       (EN.Certificate.SharedKeys.v25025, maskMove209), (EN.Certificate.SharedKeys.v29878,
       maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 107), mark63, mark107, template169, [
       (EN.Certificate.SharedKeys.v25028, maskMove210), (EN.Certificate.SharedKeys.v29879,
       maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 108), mark63, mark108, template169, [
       (EN.Certificate.SharedKeys.v25027, maskMove210), (EN.Certificate.SharedKeys.v29869,
       maskMove575)]⟩,
     ⟨(blockIndex 63), (blockIndex 109), mark63, mark109, template169, [
       (EN.Certificate.SharedKeys.v25030, maskMove210), (EN.Certificate.SharedKeys.v29881,
       maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 110), mark63, mark110, template169, [
       (EN.Certificate.SharedKeys.v25029, maskMove210), (EN.Certificate.SharedKeys.v29880,
       maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 111), mark63, mark111, template169, [
       (EN.Certificate.SharedKeys.v25031, maskMove210), (EN.Certificate.SharedKeys.v29882,
       maskMove576)]⟩] (by checked_rfl)

end Representatives3104

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3136


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 112), mark63, mark112, template169, [
      (EN.Certificate.SharedKeys.v25032, maskMove210), (EN.Certificate.SharedKeys.v29885,
      maskMove576)]⟩,
     ⟨(blockIndex 63), (blockIndex 114), mark63, mark114, template170, [
       (EN.Certificate.SharedKeys.v25399, maskMove212), (EN.Certificate.SharedKeys.v30043,
       maskMove578)]⟩,
     ⟨(blockIndex 63), (blockIndex 115), mark63, mark115, template170, [
       (EN.Certificate.SharedKeys.v25408, maskMove212), (EN.Certificate.SharedKeys.v30051,
       maskMove578)]⟩,
     ⟨(blockIndex 63), (blockIndex 116), mark63, mark116, template170, [
       (EN.Certificate.SharedKeys.v25410, maskMove212), (EN.Certificate.SharedKeys.v30052,
       maskMove578)]⟩,
     ⟨(blockIndex 63), (blockIndex 117), mark63, mark117, template170, [
       (EN.Certificate.SharedKeys.v25411, maskMove212), (EN.Certificate.SharedKeys.v30053,
       maskMove578)]⟩,
     ⟨(blockIndex 63), (blockIndex 119), mark63, mark119, template170, [
       (EN.Certificate.SharedKeys.v25413, maskMove212), (EN.Certificate.SharedKeys.v30054,
       maskMove578)]⟩,
     ⟨(blockIndex 63), (blockIndex 120), mark63, mark120, template170, [
       (EN.Certificate.SharedKeys.v25412, maskMove212), (EN.Certificate.SharedKeys.v30036,
       maskMove579)]⟩,
     ⟨(blockIndex 63), (blockIndex 121), mark63, mark121, template170, [
       (EN.Certificate.SharedKeys.v25415, maskMove212), (EN.Certificate.SharedKeys.v30056,
       maskMove578)]⟩,
     ⟨(blockIndex 63), (blockIndex 122), mark63, mark122, template171, [
       (EN.Certificate.SharedKeys.v25530, maskMove217), (EN.Certificate.SharedKeys.v30149,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 123), mark63, mark123, template171, [
       (EN.Certificate.SharedKeys.v25539, maskMove217), (EN.Certificate.SharedKeys.v30182,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 124), mark63, mark124, template171, [
       (EN.Certificate.SharedKeys.v25547, maskMove217), (EN.Certificate.SharedKeys.v30191,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 125), mark63, mark125, template171, [
       (EN.Certificate.SharedKeys.v25550, maskMove217), (EN.Certificate.SharedKeys.v30192,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 126), mark63, mark126, template171, [
       (EN.Certificate.SharedKeys.v25548, maskMove217), (EN.Certificate.SharedKeys.v30161,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 127), mark63, mark127, template171, [
       (EN.Certificate.SharedKeys.v25551, maskMove217), (EN.Certificate.SharedKeys.v30194,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 128), mark63, mark128, template171, [
       (EN.Certificate.SharedKeys.v25552, maskMove217), (EN.Certificate.SharedKeys.v30195,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 129), mark63, mark129, template171, [
       (EN.Certificate.SharedKeys.v25554, maskMove217), (EN.Certificate.SharedKeys.v30196,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 130), mark63, mark130, template171, [
       (EN.Certificate.SharedKeys.v25553, maskMove217), (EN.Certificate.SharedKeys.v30193,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 131), mark63, mark131, template171, [
       (EN.Certificate.SharedKeys.v25556, maskMove217), (EN.Certificate.SharedKeys.v30198,
       maskMove582)]⟩,
     ⟨(blockIndex 63), (blockIndex 132), mark63, mark132, template172, [
       (EN.Certificate.SharedKeys.v27880, maskMove247), (EN.Certificate.SharedKeys.v33587,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 133), mark63, mark133, template172, [
       (EN.Certificate.SharedKeys.v27870, maskMove247), (EN.Certificate.SharedKeys.v33598,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 134), mark63, mark134, template172, [
       (EN.Certificate.SharedKeys.v27889, maskMove247), (EN.Certificate.SharedKeys.v33617,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 135), mark63, mark135, template172, [
       (EN.Certificate.SharedKeys.v27890, maskMove247), (EN.Certificate.SharedKeys.v33618,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 136), mark63, mark136, template172, [
       (EN.Certificate.SharedKeys.v27892, maskMove247), (EN.Certificate.SharedKeys.v33619,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 137), mark63, mark137, template172, [
       (EN.Certificate.SharedKeys.v27895, maskMove247), (EN.Certificate.SharedKeys.v33620,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 138), mark63, mark138, template172, [
       (EN.Certificate.SharedKeys.v27896, maskMove247), (EN.Certificate.SharedKeys.v33621,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 139), mark63, mark139, template172, [
       (EN.Certificate.SharedKeys.v27893, maskMove247), (EN.Certificate.SharedKeys.v33622,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 140), mark63, mark140, template172, [
       (EN.Certificate.SharedKeys.v27897, maskMove247), (EN.Certificate.SharedKeys.v33624,
       maskMove613)]⟩,
     ⟨(blockIndex 63), (blockIndex 141), mark63, mark141, template173, [
       (EN.Certificate.SharedKeys.v28034, maskMove249), (EN.Certificate.SharedKeys.v33744,
       maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 142), mark63, mark142, template173, [
       (EN.Certificate.SharedKeys.v28033, maskMove250), (EN.Certificate.SharedKeys.v33767,
       maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 143), mark63, mark143, template173, [
       (EN.Certificate.SharedKeys.v28043, maskMove250), (EN.Certificate.SharedKeys.v33786,
       maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 144), mark63, mark144, template173, [
       (EN.Certificate.SharedKeys.v28045, maskMove250), (EN.Certificate.SharedKeys.v33787,
       maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 145), mark63, mark145, template173, [
       (EN.Certificate.SharedKeys.v28044, maskMove249), (EN.Certificate.SharedKeys.v33756,
       maskMove615)]⟩] (by checked_rfl)

end Representatives3136

namespace Representatives3168


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 146), mark63, mark146, template173, [
      (EN.Certificate.SharedKeys.v28047, maskMove250), (EN.Certificate.SharedKeys.v33788,
      maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 147), mark63, mark147, template173, [
       (EN.Certificate.SharedKeys.v28050, maskMove250), (EN.Certificate.SharedKeys.v33789,
       maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 148), mark63, mark148, template173, [
       (EN.Certificate.SharedKeys.v28051, maskMove250), (EN.Certificate.SharedKeys.v33790,
       maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 149), mark63, mark149, template173, [
       (EN.Certificate.SharedKeys.v28048, maskMove250), (EN.Certificate.SharedKeys.v33791,
       maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 150), mark63, mark150, template173, [
       (EN.Certificate.SharedKeys.v28052, maskMove250), (EN.Certificate.SharedKeys.v33793,
       maskMove615)]⟩,
     ⟨(blockIndex 63), (blockIndex 151), mark63, mark151, template174, [
       (EN.Certificate.SharedKeys.v29271, maskMove255), (EN.Certificate.SharedKeys.v34107,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 152), mark63, mark152, template174, [
       (EN.Certificate.SharedKeys.v29282, maskMove255), (EN.Certificate.SharedKeys.v34119,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 153), mark63, mark153, template174, [
       (EN.Certificate.SharedKeys.v29292, maskMove255), (EN.Certificate.SharedKeys.v34140,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 154), mark63, mark154, template174, [
       (EN.Certificate.SharedKeys.v29294, maskMove255), (EN.Certificate.SharedKeys.v34141,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 155), mark63, mark155, template174, [
       (EN.Certificate.SharedKeys.v29295, maskMove255), (EN.Certificate.SharedKeys.v34143,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 156), mark63, mark156, template174, [
       (EN.Certificate.SharedKeys.v29297, maskMove255), (EN.Certificate.SharedKeys.v34144,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 157), mark63, mark157, template174, [
       (EN.Certificate.SharedKeys.v29298, maskMove255), (EN.Certificate.SharedKeys.v34145,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 158), mark63, mark158, template174, [
       (EN.Certificate.SharedKeys.v29296, maskMove255), (EN.Certificate.SharedKeys.v34142,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 159), mark63, mark159, template174, [
       (EN.Certificate.SharedKeys.v29299, maskMove255), (EN.Certificate.SharedKeys.v34146,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 160), mark63, mark160, template174, [
       (EN.Certificate.SharedKeys.v29301, maskMove255), (EN.Certificate.SharedKeys.v34148,
       maskMove622)]⟩,
     ⟨(blockIndex 63), (blockIndex 161), mark63, mark161, template175, [
       (EN.Certificate.SharedKeys.v29572, maskMove258), (EN.Certificate.SharedKeys.v34290,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 162), mark63, mark162, template175, [
       (EN.Certificate.SharedKeys.v29584, maskMove258), (EN.Certificate.SharedKeys.v34315,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 163), mark63, mark163, template175, [
       (EN.Certificate.SharedKeys.v29605, maskMove258), (EN.Certificate.SharedKeys.v34336,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 164), mark63, mark164, template175, [
       (EN.Certificate.SharedKeys.v29607, maskMove258), (EN.Certificate.SharedKeys.v34337,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 165), mark63, mark165, template175, [
       (EN.Certificate.SharedKeys.v29595, maskMove258), (EN.Certificate.SharedKeys.v34303,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 166), mark63, mark166, template175, [
       (EN.Certificate.SharedKeys.v29608, maskMove258), (EN.Certificate.SharedKeys.v34339,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 167), mark63, mark167, template175, [
       (EN.Certificate.SharedKeys.v29610, maskMove258), (EN.Certificate.SharedKeys.v34340,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 168), mark63, mark168, template175, [
       (EN.Certificate.SharedKeys.v29611, maskMove258), (EN.Certificate.SharedKeys.v34341,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 169), mark63, mark169, template175, [
       (EN.Certificate.SharedKeys.v29609, maskMove258), (EN.Certificate.SharedKeys.v34338,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 170), mark63, mark170, template175, [
       (EN.Certificate.SharedKeys.v29612, maskMove258), (EN.Certificate.SharedKeys.v34342,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 171), mark63, mark171, template175, [
       (EN.Certificate.SharedKeys.v29614, maskMove258), (EN.Certificate.SharedKeys.v34344,
       maskMove625)]⟩,
     ⟨(blockIndex 63), (blockIndex 189), mark63, mark189, template184, [
       (EN.Certificate.SharedKeys.v25042, maskMove288), (EN.Certificate.SharedKeys.v29886,
       maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 191), mark63, mark191, template184, [
       (EN.Certificate.SharedKeys.v25036, maskMove288), (EN.Certificate.SharedKeys.v29870,
       maskMove654)]⟩,
     ⟨(blockIndex 63), (blockIndex 192), mark63, mark192, template184, [
       (EN.Certificate.SharedKeys.v25043, maskMove288), (EN.Certificate.SharedKeys.v29887,
       maskMove654)]⟩,
     ⟨(blockIndex 63), (blockIndex 193), mark63, mark193, template184, [
       (EN.Certificate.SharedKeys.v25044, maskMove288), (EN.Certificate.SharedKeys.v29888,
       maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 194), mark63, mark194, template184, [
       (EN.Certificate.SharedKeys.v25043, maskMove289), (EN.Certificate.SharedKeys.v29887,
       maskMove655)]⟩,
     ⟨(blockIndex 63), (blockIndex 195), mark63, mark195, template184, [
       (EN.Certificate.SharedKeys.v25045, maskMove289), (EN.Certificate.SharedKeys.v29890,
       maskMove654)]⟩] (by checked_rfl)

end Representatives3168

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3200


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
    [⟨(blockIndex 63), (blockIndex 197), mark63, mark197, template185, [
      (EN.Certificate.SharedKeys.v25401, maskMove291), (EN.Certificate.SharedKeys.v30044,
      maskMove657)]⟩,
     ⟨(blockIndex 63), (blockIndex 198), mark63, mark198, template185, [
       (EN.Certificate.SharedKeys.v25422, maskMove291), (EN.Certificate.SharedKeys.v30058,
       maskMove657)]⟩,
     ⟨(blockIndex 63), (blockIndex 199), mark63, mark199, template185, [
       (EN.Certificate.SharedKeys.v25410, maskMove291), (EN.Certificate.SharedKeys.v30052,
       maskMove657)]⟩,
     ⟨(blockIndex 63), (blockIndex 201), mark63, mark201, template185, [
       (EN.Certificate.SharedKeys.v25423, maskMove291), (EN.Certificate.SharedKeys.v30059,
       maskMove657)]⟩,
     ⟨(blockIndex 63), (blockIndex 203), mark63, mark203, template185, [
       (EN.Certificate.SharedKeys.v25419, maskMove292), (EN.Certificate.SharedKeys.v30038,
       maskMove658)]⟩,
     ⟨(blockIndex 63), (blockIndex 204), mark63, mark204, template185, [
       (EN.Certificate.SharedKeys.v25425, maskMove291), (EN.Certificate.SharedKeys.v30061,
       maskMove657)]⟩,
     ⟨(blockIndex 63), (blockIndex 205), mark63, mark205, template186, [
       (EN.Certificate.SharedKeys.v25532, maskMove297), (EN.Certificate.SharedKeys.v30150,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 206), mark63, mark206, template186, [
       (EN.Certificate.SharedKeys.v25541, maskMove297), (EN.Certificate.SharedKeys.v30183,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 207), mark63, mark207, template186, [
       (EN.Certificate.SharedKeys.v25564, maskMove297), (EN.Certificate.SharedKeys.v30200,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 208), mark63, mark208, template186, [
       (EN.Certificate.SharedKeys.v25550, maskMove297), (EN.Certificate.SharedKeys.v30192,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 209), mark63, mark209, template186, [
       (EN.Certificate.SharedKeys.v25550, maskMove298), (EN.Certificate.SharedKeys.v30162,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 210), mark63, mark210, template186, [
       (EN.Certificate.SharedKeys.v25565, maskMove297), (EN.Certificate.SharedKeys.v30202,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 211), mark63, mark211, template186, [
       (EN.Certificate.SharedKeys.v25567, maskMove297), (EN.Certificate.SharedKeys.v30204,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 212), mark63, mark212, template186, [
       (EN.Certificate.SharedKeys.v25566, maskMove297), (EN.Certificate.SharedKeys.v30203,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 213), mark63, mark213, template186, [
       (EN.Certificate.SharedKeys.v25566, maskMove298), (EN.Certificate.SharedKeys.v30201,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 214), mark63, mark214, template186, [
       (EN.Certificate.SharedKeys.v25569, maskMove297), (EN.Certificate.SharedKeys.v30206,
       maskMove661)]⟩,
     ⟨(blockIndex 63), (blockIndex 215), mark63, mark215, template187, [
       (EN.Certificate.SharedKeys.v27881, maskMove304), (EN.Certificate.SharedKeys.v33588,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 216), mark63, mark216, template187, [
       (EN.Certificate.SharedKeys.v27871, maskMove304), (EN.Certificate.SharedKeys.v33599,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 217), mark63, mark217, template187, [
       (EN.Certificate.SharedKeys.v27898, maskMove304), (EN.Certificate.SharedKeys.v33626,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 218), mark63, mark218, template187, [
       (EN.Certificate.SharedKeys.v27890, maskMove304), (EN.Certificate.SharedKeys.v33618,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 219), mark63, mark219, template187, [
       (EN.Certificate.SharedKeys.v27900, maskMove304), (EN.Certificate.SharedKeys.v33627,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 220), mark63, mark220, template187, [
       (EN.Certificate.SharedKeys.v27904, maskMove304), (EN.Certificate.SharedKeys.v33629,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 221), mark63, mark221, template187, [
       (EN.Certificate.SharedKeys.v27903, maskMove304), (EN.Certificate.SharedKeys.v33628,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 222), mark63, mark222, template187, [
       (EN.Certificate.SharedKeys.v27901, maskMove304), (EN.Certificate.SharedKeys.v33630,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 223), mark63, mark223, template187, [
       (EN.Certificate.SharedKeys.v27905, maskMove304), (EN.Certificate.SharedKeys.v33632,
       maskMove667)]⟩,
     ⟨(blockIndex 63), (blockIndex 224), mark63, mark224, template188, [
       (EN.Certificate.SharedKeys.v28036, maskMove306), (EN.Certificate.SharedKeys.v33745,
       maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 225), mark63, mark225, template188, [
       (EN.Certificate.SharedKeys.v28035, maskMove307), (EN.Certificate.SharedKeys.v33768,
       maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 226), mark63, mark226, template188, [
       (EN.Certificate.SharedKeys.v28053, maskMove307), (EN.Certificate.SharedKeys.v33795,
       maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 227), mark63, mark227, template188, [
       (EN.Certificate.SharedKeys.v28045, maskMove307), (EN.Certificate.SharedKeys.v33787,
       maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 228), mark63, mark228, template188, [
       (EN.Certificate.SharedKeys.v28046, maskMove306), (EN.Certificate.SharedKeys.v33757,
       maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 229), mark63, mark229, template188, [
       (EN.Certificate.SharedKeys.v28055, maskMove307), (EN.Certificate.SharedKeys.v33796,
       maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 230), mark63, mark230, template188, [
       (EN.Certificate.SharedKeys.v28059, maskMove307), (EN.Certificate.SharedKeys.v33798,
       maskMove669)]⟩] (by checked_rfl)

end Representatives3200

namespace Representatives3232


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 231), mark63, mark231, template188, [
      (EN.Certificate.SharedKeys.v28058, maskMove307), (EN.Certificate.SharedKeys.v33797,
      maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 232), mark63, mark232, template188, [
       (EN.Certificate.SharedKeys.v28056, maskMove307), (EN.Certificate.SharedKeys.v33799,
       maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 233), mark63, mark233, template188, [
       (EN.Certificate.SharedKeys.v28060, maskMove307), (EN.Certificate.SharedKeys.v33801,
       maskMove669)]⟩,
     ⟨(blockIndex 63), (blockIndex 234), mark63, mark234, template189, [
       (EN.Certificate.SharedKeys.v29273, maskMove312), (EN.Certificate.SharedKeys.v34108,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 235), mark63, mark235, template189, [
       (EN.Certificate.SharedKeys.v29284, maskMove312), (EN.Certificate.SharedKeys.v34120,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 236), mark63, mark236, template189, [
       (EN.Certificate.SharedKeys.v29311, maskMove312), (EN.Certificate.SharedKeys.v34150,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 237), mark63, mark237, template189, [
       (EN.Certificate.SharedKeys.v29294, maskMove312), (EN.Certificate.SharedKeys.v34141,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 238), mark63, mark238, template189, [
       (EN.Certificate.SharedKeys.v29312, maskMove312), (EN.Certificate.SharedKeys.v34152,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 239), mark63, mark239, template189, [
       (EN.Certificate.SharedKeys.v29315, maskMove312), (EN.Certificate.SharedKeys.v34154,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 240), mark63, mark240, template189, [
       (EN.Certificate.SharedKeys.v29314, maskMove312), (EN.Certificate.SharedKeys.v34153,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 241), mark63, mark241, template189, [
       (EN.Certificate.SharedKeys.v29313, maskMove312), (EN.Certificate.SharedKeys.v34151,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 242), mark63, mark242, template189, [
       (EN.Certificate.SharedKeys.v29316, maskMove312), (EN.Certificate.SharedKeys.v34155,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 243), mark63, mark243, template189, [
       (EN.Certificate.SharedKeys.v29318, maskMove312), (EN.Certificate.SharedKeys.v34157,
       maskMove674)]⟩,
     ⟨(blockIndex 63), (blockIndex 244), mark63, mark244, template190, [
       (EN.Certificate.SharedKeys.v29574, maskMove315), (EN.Certificate.SharedKeys.v34291,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 245), mark63, mark245, template190, [
       (EN.Certificate.SharedKeys.v29586, maskMove315), (EN.Certificate.SharedKeys.v34316,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 246), mark63, mark246, template190, [
       (EN.Certificate.SharedKeys.v29624, maskMove315), (EN.Certificate.SharedKeys.v34346,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 247), mark63, mark247, template190, [
       (EN.Certificate.SharedKeys.v29607, maskMove315), (EN.Certificate.SharedKeys.v34337,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 248), mark63, mark248, template190, [
       (EN.Certificate.SharedKeys.v29597, maskMove315), (EN.Certificate.SharedKeys.v34304,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 249), mark63, mark249, template190, [
       (EN.Certificate.SharedKeys.v29625, maskMove315), (EN.Certificate.SharedKeys.v34348,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 250), mark63, mark250, template190, [
       (EN.Certificate.SharedKeys.v29628, maskMove315), (EN.Certificate.SharedKeys.v34350,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 251), mark63, mark251, template190, [
       (EN.Certificate.SharedKeys.v29627, maskMove315), (EN.Certificate.SharedKeys.v34349,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 252), mark63, mark252, template190, [
       (EN.Certificate.SharedKeys.v29626, maskMove315), (EN.Certificate.SharedKeys.v34347,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 253), mark63, mark253, template190, [
       (EN.Certificate.SharedKeys.v29629, maskMove315), (EN.Certificate.SharedKeys.v34351,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 254), mark63, mark254, template190, [
       (EN.Certificate.SharedKeys.v29631, maskMove315), (EN.Certificate.SharedKeys.v34353,
       maskMove677)]⟩,
     ⟨(blockIndex 63), (blockIndex 255), mark63, mark255, template176, [
       (EN.Certificate.SharedKeys.v35006, maskMove350), (EN.Certificate.SharedKeys.v36168,
       maskMove710)]⟩,
     ⟨(blockIndex 63), (blockIndex 256), mark63, mark256, template176, [
       (EN.Certificate.SharedKeys.v35013, maskMove350), (EN.Certificate.SharedKeys.v36183,
       maskMove710)]⟩,
     ⟨(blockIndex 63), (blockIndex 257), mark63, mark257, template176, [
       (EN.Certificate.SharedKeys.v35024, maskMove350), (EN.Certificate.SharedKeys.v36189,
       maskMove710)]⟩,
     ⟨(blockIndex 63), (blockIndex 258), mark63, mark258, template176, [
       (EN.Certificate.SharedKeys.v35025, maskMove350), (EN.Certificate.SharedKeys.v36190,
       maskMove710)]⟩,
     ⟨(blockIndex 63), (blockIndex 259), mark63, mark259, template176, [
       (EN.Certificate.SharedKeys.v35026, maskMove350), (EN.Certificate.SharedKeys.v36191,
       maskMove710)]⟩,
     ⟨(blockIndex 63), (blockIndex 260), mark63, mark260, template176, [
       (EN.Certificate.SharedKeys.v35027, maskMove350), (EN.Certificate.SharedKeys.v36192,
       maskMove710)]⟩,
     ⟨(blockIndex 63), (blockIndex 261), mark63, mark261, template176, [
       (EN.Certificate.SharedKeys.v35028, maskMove350), (EN.Certificate.SharedKeys.v36193,
       maskMove710)]⟩,
     ⟨(blockIndex 63), (blockIndex 262), mark63, mark262, template176, [
       (EN.Certificate.SharedKeys.v35029, maskMove350), (EN.Certificate.SharedKeys.v36195,
       maskMove710)]⟩] (by checked_rfl)

end Representatives3232

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3264


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 263), mark63, mark263, template176, [
      (EN.Certificate.SharedKeys.v35030, maskMove350), (EN.Certificate.SharedKeys.v36196,
      maskMove710)]⟩,
     ⟨(blockIndex 63), (blockIndex 264), mark63, mark264, template177, [
       (EN.Certificate.SharedKeys.v35091, maskMove353), (EN.Certificate.SharedKeys.v36220,
       maskMove714)]⟩,
     ⟨(blockIndex 63), (blockIndex 265), mark63, mark265, template177, [
       (EN.Certificate.SharedKeys.v35106, maskMove353), (EN.Certificate.SharedKeys.v36228,
       maskMove716)]⟩,
     ⟨(blockIndex 63), (blockIndex 266), mark63, mark266, template177, [
       (EN.Certificate.SharedKeys.v35117, maskMove353), (EN.Certificate.SharedKeys.v36234,
       maskMove714)]⟩,
     ⟨(blockIndex 63), (blockIndex 267), mark63, mark267, template177, [
       (EN.Certificate.SharedKeys.v35118, maskMove353), (EN.Certificate.SharedKeys.v36235,
       maskMove714)]⟩,
     ⟨(blockIndex 63), (blockIndex 268), mark63, mark268, template177, [
       (EN.Certificate.SharedKeys.v35099, maskMove353), (EN.Certificate.SharedKeys.v36220,
       maskMove716)]⟩,
     ⟨(blockIndex 63), (blockIndex 269), mark63, mark269, template177, [
       (EN.Certificate.SharedKeys.v35119, maskMove353), (EN.Certificate.SharedKeys.v36236,
       maskMove714)]⟩,
     ⟨(blockIndex 63), (blockIndex 270), mark63, mark270, template177, [
       (EN.Certificate.SharedKeys.v35120, maskMove353), (EN.Certificate.SharedKeys.v36237,
       maskMove714)]⟩,
     ⟨(blockIndex 63), (blockIndex 271), mark63, mark271, template177, [
       (EN.Certificate.SharedKeys.v35121, maskMove353), (EN.Certificate.SharedKeys.v36238,
       maskMove714)]⟩,
     ⟨(blockIndex 63), (blockIndex 272), mark63, mark272, template177, [
       (EN.Certificate.SharedKeys.v35122, maskMove353), (EN.Certificate.SharedKeys.v36237,
       maskMove716)]⟩,
     ⟨(blockIndex 63), (blockIndex 273), mark63, mark273, template177, [
       (EN.Certificate.SharedKeys.v35123, maskMove353), (EN.Certificate.SharedKeys.v36238,
       maskMove716)]⟩,
     ⟨(blockIndex 63), (blockIndex 274), mark63, mark274, template178, [
       (EN.Certificate.SharedKeys.v35295, maskMove362), (EN.Certificate.SharedKeys.v36285,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 275), mark63, mark275, template178, [
       (EN.Certificate.SharedKeys.v35303, maskMove362), (EN.Certificate.SharedKeys.v36302,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 276), mark63, mark276, template178, [
       (EN.Certificate.SharedKeys.v35316, maskMove362), (EN.Certificate.SharedKeys.v36309,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 277), mark63, mark277, template178, [
       (EN.Certificate.SharedKeys.v35317, maskMove362), (EN.Certificate.SharedKeys.v36310,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 278), mark63, mark278, template178, [
       (EN.Certificate.SharedKeys.v35319, maskMove362), (EN.Certificate.SharedKeys.v36312,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 279), mark63, mark279, template178, [
       (EN.Certificate.SharedKeys.v35320, maskMove362), (EN.Certificate.SharedKeys.v36313,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 280), mark63, mark280, template178, [
       (EN.Certificate.SharedKeys.v35321, maskMove362), (EN.Certificate.SharedKeys.v36314,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 281), mark63, mark281, template178, [
       (EN.Certificate.SharedKeys.v35318, maskMove362), (EN.Certificate.SharedKeys.v36311,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 282), mark63, mark282, template178, [
       (EN.Certificate.SharedKeys.v35322, maskMove362), (EN.Certificate.SharedKeys.v36316,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 283), mark63, mark283, template178, [
       (EN.Certificate.SharedKeys.v35323, maskMove362), (EN.Certificate.SharedKeys.v36317,
       maskMove722)]⟩,
     ⟨(blockIndex 63), (blockIndex 284), mark63, mark284, template179, [
       (EN.Certificate.SharedKeys.v35398, maskMove366), (EN.Certificate.SharedKeys.v36347,
       maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 285), mark63, mark285, template179, [
       (EN.Certificate.SharedKeys.v35415, maskMove366), (EN.Certificate.SharedKeys.v36356,
       maskMove729)]⟩,
     ⟨(blockIndex 63), (blockIndex 286), mark63, mark286, template179, [
       (EN.Certificate.SharedKeys.v35428, maskMove366), (EN.Certificate.SharedKeys.v36363,
       maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 287), mark63, mark287, template179, [
       (EN.Certificate.SharedKeys.v35429, maskMove366), (EN.Certificate.SharedKeys.v36364,
       maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 288), mark63, mark288, template179, [
       (EN.Certificate.SharedKeys.v35407, maskMove366), (EN.Certificate.SharedKeys.v36347,
       maskMove729)]⟩,
     ⟨(blockIndex 63), (blockIndex 289), mark63, mark289, template179, [
       (EN.Certificate.SharedKeys.v35431, maskMove366), (EN.Certificate.SharedKeys.v36366,
       maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 290), mark63, mark290, template179, [
       (EN.Certificate.SharedKeys.v35432, maskMove366), (EN.Certificate.SharedKeys.v36367,
       maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 291), mark63, mark291, template179, [
       (EN.Certificate.SharedKeys.v35433, maskMove366), (EN.Certificate.SharedKeys.v36368,
       maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 292), mark63, mark292, template179, [
       (EN.Certificate.SharedKeys.v35430, maskMove366), (EN.Certificate.SharedKeys.v36365,
       maskMove727)]⟩,
     ⟨(blockIndex 63), (blockIndex 293), mark63, mark293, template179, [
       (EN.Certificate.SharedKeys.v35434, maskMove366), (EN.Certificate.SharedKeys.v36367,
       maskMove729)]⟩,
     ⟨(blockIndex 63), (blockIndex 294), mark63, mark294, template179, [
       (EN.Certificate.SharedKeys.v35435, maskMove366), (EN.Certificate.SharedKeys.v36368,
       maskMove729)]⟩] (by checked_rfl)

end Representatives3264

namespace Representatives3296


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 63), (blockIndex 295), mark63, mark295, template180, [
      (EN.Certificate.SharedKeys.v35777, maskMove394), (EN.Certificate.SharedKeys.v36457,
      maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 296), mark63, mark296, template180, [
       (EN.Certificate.SharedKeys.v35785, maskMove394), (EN.Certificate.SharedKeys.v36466,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 297), mark63, mark297, template180, [
       (EN.Certificate.SharedKeys.v35798, maskMove394), (EN.Certificate.SharedKeys.v36481,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 298), mark63, mark298, template180, [
       (EN.Certificate.SharedKeys.v35799, maskMove394), (EN.Certificate.SharedKeys.v36482,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 299), mark63, mark299, template180, [
       (EN.Certificate.SharedKeys.v35800, maskMove394), (EN.Certificate.SharedKeys.v36487,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 300), mark63, mark300, template180, [
       (EN.Certificate.SharedKeys.v35801, maskMove394), (EN.Certificate.SharedKeys.v36488,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 301), mark63, mark301, template180, [
       (EN.Certificate.SharedKeys.v35802, maskMove394), (EN.Certificate.SharedKeys.v36489,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 302), mark63, mark302, template180, [
       (EN.Certificate.SharedKeys.v35803, maskMove394), (EN.Certificate.SharedKeys.v36483,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 303), mark63, mark303, template180, [
       (EN.Certificate.SharedKeys.v35804, maskMove394), (EN.Certificate.SharedKeys.v36485,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 304), mark63, mark304, template180, [
       (EN.Certificate.SharedKeys.v35805, maskMove394), (EN.Certificate.SharedKeys.v36486,
       maskMove770)]⟩,
     ⟨(blockIndex 63), (blockIndex 305), mark63, mark305, template181, [
       (EN.Certificate.SharedKeys.v35829, maskMove398), (EN.Certificate.SharedKeys.v36529,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 306), mark63, mark306, template181, [
       (EN.Certificate.SharedKeys.v35837, maskMove398), (EN.Certificate.SharedKeys.v36538,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 307), mark63, mark307, template181, [
       (EN.Certificate.SharedKeys.v35846, maskMove398), (EN.Certificate.SharedKeys.v36553,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 308), mark63, mark308, template181, [
       (EN.Certificate.SharedKeys.v35847, maskMove398), (EN.Certificate.SharedKeys.v36554,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 309), mark63, mark309, template181, [
       (EN.Certificate.SharedKeys.v35829, maskMove400), (EN.Certificate.SharedKeys.v36519,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 310), mark63, mark310, template181, [
       (EN.Certificate.SharedKeys.v35848, maskMove398), (EN.Certificate.SharedKeys.v36559,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 311), mark63, mark311, template181, [
       (EN.Certificate.SharedKeys.v35849, maskMove398), (EN.Certificate.SharedKeys.v36560,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 312), mark63, mark312, template181, [
       (EN.Certificate.SharedKeys.v35850, maskMove398), (EN.Certificate.SharedKeys.v36561,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 313), mark63, mark313, template181, [
       (EN.Certificate.SharedKeys.v35848, maskMove400), (EN.Certificate.SharedKeys.v36555,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 314), mark63, mark314, template181, [
       (EN.Certificate.SharedKeys.v35849, maskMove400), (EN.Certificate.SharedKeys.v36557,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 315), mark63, mark315, template181, [
       (EN.Certificate.SharedKeys.v35850, maskMove400), (EN.Certificate.SharedKeys.v36558,
       maskMove774)]⟩,
     ⟨(blockIndex 63), (blockIndex 316), mark63, mark316, template182, [
       (EN.Certificate.SharedKeys.v36036, maskMove407), (EN.Certificate.SharedKeys.v36590,
       maskMove785)]⟩,
     ⟨(blockIndex 63), (blockIndex 317), mark63, mark317, template182, [
       (EN.Certificate.SharedKeys.v36045, maskMove407), (EN.Certificate.SharedKeys.v36600,
       maskMove785)]⟩,
     ⟨(blockIndex 63), (blockIndex 318), mark63, mark318, template182, [
       (EN.Certificate.SharedKeys.v36060, maskMove407), (EN.Certificate.SharedKeys.v36614,
       maskMove785)]⟩,
     ⟨(blockIndex 63), (blockIndex 319), mark63, mark319, template182, [
       (EN.Certificate.SharedKeys.v36061, maskMove407), (EN.Certificate.SharedKeys.v36615,
       maskMove785)]⟩,
     ⟨(blockIndex 63), (blockIndex 320), mark63, mark320, template182, [
       (EN.Certificate.SharedKeys.v36063, maskMove407), (EN.Certificate.SharedKeys.v36618,
       maskMove785)]⟩,
     ⟨(blockIndex 63), (blockIndex 321), mark63, mark321, template182, [
       (EN.Certificate.SharedKeys.v36064, maskMove407), (EN.Certificate.SharedKeys.v36619,
       maskMove785)]⟩,
     ⟨(blockIndex 63), (blockIndex 322), mark63, mark322, template182, [
       (EN.Certificate.SharedKeys.v36065, maskMove407), (EN.Certificate.SharedKeys.v36620,
       maskMove785)]⟩,
     ⟨(blockIndex 63), (blockIndex 323), mark63, mark323, template182, [
       (EN.Certificate.SharedKeys.v36062, maskMove407), (EN.Certificate.SharedKeys.v36594,
       maskMove787)]⟩,
     ⟨(blockIndex 63), (blockIndex 324), mark63, mark324, template182, [
       (EN.Certificate.SharedKeys.v36066, maskMove407), (EN.Certificate.SharedKeys.v36603,
       maskMove787)]⟩,
     ⟨(blockIndex 63), (blockIndex 325), mark63, mark325, template182, [
       (EN.Certificate.SharedKeys.v36067, maskMove407), (EN.Certificate.SharedKeys.v36616,
       maskMove785)]⟩,
     ⟨(blockIndex 63), (blockIndex 326), mark63, mark326, template182, [
       (EN.Certificate.SharedKeys.v36068, maskMove407), (EN.Certificate.SharedKeys.v36617,
       maskMove785)]⟩] (by checked_rfl)

end Representatives3296

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3328


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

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
    [⟨(blockIndex 63), (blockIndex 327), mark63, mark327, template183, [
      (EN.Certificate.SharedKeys.v36098, maskMove414), (EN.Certificate.SharedKeys.v36640,
      maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 328), mark63, mark328, template183, [
       (EN.Certificate.SharedKeys.v36107, maskMove414), (EN.Certificate.SharedKeys.v36650,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 329), mark63, mark329, template183, [
       (EN.Certificate.SharedKeys.v36118, maskMove414), (EN.Certificate.SharedKeys.v36664,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 330), mark63, mark330, template183, [
       (EN.Certificate.SharedKeys.v36119, maskMove414), (EN.Certificate.SharedKeys.v36665,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 331), mark63, mark331, template183, [
       (EN.Certificate.SharedKeys.v36098, maskMove416), (EN.Certificate.SharedKeys.v36633,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 332), mark63, mark332, template183, [
       (EN.Certificate.SharedKeys.v36121, maskMove414), (EN.Certificate.SharedKeys.v36668,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 333), mark63, mark333, template183, [
       (EN.Certificate.SharedKeys.v36122, maskMove414), (EN.Certificate.SharedKeys.v36669,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 334), mark63, mark334, template183, [
       (EN.Certificate.SharedKeys.v36123, maskMove414), (EN.Certificate.SharedKeys.v36670,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 335), mark63, mark335, template183, [
       (EN.Certificate.SharedKeys.v36120, maskMove414), (EN.Certificate.SharedKeys.v36644,
       maskMove794)]⟩,
     ⟨(blockIndex 63), (blockIndex 336), mark63, mark336, template183, [
       (EN.Certificate.SharedKeys.v36121, maskMove416), (EN.Certificate.SharedKeys.v36653,
       maskMove794)]⟩,
     ⟨(blockIndex 63), (blockIndex 337), mark63, mark337, template183, [
       (EN.Certificate.SharedKeys.v36122, maskMove416), (EN.Certificate.SharedKeys.v36666,
       maskMove792)]⟩,
     ⟨(blockIndex 63), (blockIndex 338), mark63, mark338, template183, [
       (EN.Certificate.SharedKeys.v36123, maskMove416), (EN.Certificate.SharedKeys.v36667,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 65), mark65, mark65, template166, [
       (EN.Certificate.SharedKeys.v19987, maskMove170), (EN.Certificate.SharedKeys.v23887,
       maskMove536)]⟩,
     ⟨(blockIndex 65), (blockIndex 66), mark65, mark66, template166, [
       (EN.Certificate.SharedKeys.v19989, maskMove170), (EN.Certificate.SharedKeys.v23889,
       maskMove536)]⟩,
     ⟨(blockIndex 65), (blockIndex 67), mark65, mark67, template166, [
       (EN.Certificate.SharedKeys.v19990, maskMove170), (EN.Certificate.SharedKeys.v23890,
       maskMove536)]⟩,
     ⟨(blockIndex 65), (blockIndex 69), mark65, mark69, template166, [
       (EN.Certificate.SharedKeys.v19992, maskMove170), (EN.Certificate.SharedKeys.v23892,
       maskMove536)]⟩,
     ⟨(blockIndex 65), (blockIndex 71), mark65, mark71, template167, [
       (EN.Certificate.SharedKeys.v20442, maskMove177), (EN.Certificate.SharedKeys.v23990,
       maskMove540)]⟩,
     ⟨(blockIndex 65), (blockIndex 72), mark65, mark72, template167, [
       (EN.Certificate.SharedKeys.v20450, maskMove177), (EN.Certificate.SharedKeys.v23999,
       maskMove540)]⟩,
     ⟨(blockIndex 65), (blockIndex 77), mark65, mark77, template167, [
       (EN.Certificate.SharedKeys.v20451, maskMove177), (EN.Certificate.SharedKeys.v24000,
       maskMove540)]⟩,
     ⟨(blockIndex 65), (blockIndex 78), mark65, mark78, template167, [
       (EN.Certificate.SharedKeys.v20453, maskMove177), (EN.Certificate.SharedKeys.v24002,
       maskMove540)]⟩,
     ⟨(blockIndex 65), (blockIndex 79), mark65, mark79, template168, [
       (EN.Certificate.SharedKeys.v20601, maskMove182), (EN.Certificate.SharedKeys.v24055,
       maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 80), mark65, mark80, template168, [
       (EN.Certificate.SharedKeys.v20610, maskMove182), (EN.Certificate.SharedKeys.v24063,
       maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 81), mark65, mark81, template168, [
       (EN.Certificate.SharedKeys.v20626, maskMove182), (EN.Certificate.SharedKeys.v24072,
       maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 83), mark65, mark83, template168, [
       (EN.Certificate.SharedKeys.v20618, maskMove182), (EN.Certificate.SharedKeys.v24063,
       maskMove549)]⟩,
     ⟨(blockIndex 65), (blockIndex 84), mark65, mark84, template168, [
       (EN.Certificate.SharedKeys.v20627, maskMove182), (EN.Certificate.SharedKeys.v24073,
       maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 85), mark65, mark85, template168, [
       (EN.Certificate.SharedKeys.v20629, maskMove182), (EN.Certificate.SharedKeys.v24074,
       maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 87), mark65, mark87, template168, [
       (EN.Certificate.SharedKeys.v20628, maskMove182), (EN.Certificate.SharedKeys.v24073,
       maskMove549)]⟩,
     ⟨(blockIndex 65), (blockIndex 88), mark65, mark88, template168, [
       (EN.Certificate.SharedKeys.v20630, maskMove182), (EN.Certificate.SharedKeys.v24075,
       maskMove547)]⟩,
     ⟨(blockIndex 65), (blockIndex 108), mark65, mark108, template169, [
       (EN.Certificate.SharedKeys.v25035, maskMove209), (EN.Certificate.SharedKeys.v29867,
       maskMove576)]⟩,
     ⟨(blockIndex 65), (blockIndex 109), mark65, mark109, template169, [
       (EN.Certificate.SharedKeys.v25038, maskMove210), (EN.Certificate.SharedKeys.v29872,
       maskMove576)]⟩,
     ⟨(blockIndex 65), (blockIndex 110), mark65, mark110, template169, [
       (EN.Certificate.SharedKeys.v25037, maskMove210), (EN.Certificate.SharedKeys.v29871,
       maskMove576)]⟩,
     ⟨(blockIndex 65), (blockIndex 111), mark65, mark111, template169, [
       (EN.Certificate.SharedKeys.v25039, maskMove210), (EN.Certificate.SharedKeys.v29873,
       maskMove576)]⟩] (by checked_rfl)

end Representatives3328

namespace Representatives3360


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 112), mark65, mark112, template169, [
      (EN.Certificate.SharedKeys.v25040, maskMove210), (EN.Certificate.SharedKeys.v29876,
      maskMove576)]⟩,
     ⟨(blockIndex 65), (blockIndex 114), mark65, mark114, template170, [
       (EN.Certificate.SharedKeys.v25400, maskMove212), (EN.Certificate.SharedKeys.v30032,
       maskMove578)]⟩,
     ⟨(blockIndex 65), (blockIndex 115), mark65, mark115, template170, [
       (EN.Certificate.SharedKeys.v25409, maskMove212), (EN.Certificate.SharedKeys.v30033,
       maskMove578)]⟩,
     ⟨(blockIndex 65), (blockIndex 116), mark65, mark116, template170, [
       (EN.Certificate.SharedKeys.v25417, maskMove212), (EN.Certificate.SharedKeys.v30034,
       maskMove578)]⟩,
     ⟨(blockIndex 65), (blockIndex 120), mark65, mark120, template170, [
       (EN.Certificate.SharedKeys.v25418, maskMove212), (EN.Certificate.SharedKeys.v30035,
       maskMove578)]⟩,
     ⟨(blockIndex 65), (blockIndex 121), mark65, mark121, template170, [
       (EN.Certificate.SharedKeys.v25421, maskMove212), (EN.Certificate.SharedKeys.v30040,
       maskMove578)]⟩,
     ⟨(blockIndex 65), (blockIndex 122), mark65, mark122, template171, [
       (EN.Certificate.SharedKeys.v25531, maskMove217), (EN.Certificate.SharedKeys.v30147,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 123), mark65, mark123, template171, [
       (EN.Certificate.SharedKeys.v25540, maskMove217), (EN.Certificate.SharedKeys.v30171,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 124), mark65, mark124, template171, [
       (EN.Certificate.SharedKeys.v25549, maskMove217), (EN.Certificate.SharedKeys.v30172,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 125), mark65, mark125, template171, [
       (EN.Certificate.SharedKeys.v25558, maskMove217), (EN.Certificate.SharedKeys.v30173,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 126), mark65, mark126, template171, [
       (EN.Certificate.SharedKeys.v25549, maskMove218), (EN.Certificate.SharedKeys.v30159,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 127), mark65, mark127, template171, [
       (EN.Certificate.SharedKeys.v25559, maskMove217), (EN.Certificate.SharedKeys.v30175,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 128), mark65, mark128, template171, [
       (EN.Certificate.SharedKeys.v25560, maskMove217), (EN.Certificate.SharedKeys.v30176,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 129), mark65, mark129, template171, [
       (EN.Certificate.SharedKeys.v25561, maskMove217), (EN.Certificate.SharedKeys.v30177,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 130), mark65, mark130, template171, [
       (EN.Certificate.SharedKeys.v25560, maskMove218), (EN.Certificate.SharedKeys.v30174,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 131), mark65, mark131, template171, [
       (EN.Certificate.SharedKeys.v25563, maskMove217), (EN.Certificate.SharedKeys.v30179,
       maskMove582)]⟩,
     ⟨(blockIndex 65), (blockIndex 132), mark65, mark132, template172, [
       (EN.Certificate.SharedKeys.v27882, maskMove247), (EN.Certificate.SharedKeys.v33586,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 133), mark65, mark133, template172, [
       (EN.Certificate.SharedKeys.v27872, maskMove247), (EN.Certificate.SharedKeys.v33597,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 134), mark65, mark134, template172, [
       (EN.Certificate.SharedKeys.v27891, maskMove247), (EN.Certificate.SharedKeys.v33608,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 135), mark65, mark135, template172, [
       (EN.Certificate.SharedKeys.v27899, maskMove247), (EN.Certificate.SharedKeys.v33609,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 136), mark65, mark136, template172, [
       (EN.Certificate.SharedKeys.v27907, maskMove247), (EN.Certificate.SharedKeys.v33610,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 137), mark65, mark137, template172, [
       (EN.Certificate.SharedKeys.v27910, maskMove247), (EN.Certificate.SharedKeys.v33611,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 138), mark65, mark138, template172, [
       (EN.Certificate.SharedKeys.v27911, maskMove247), (EN.Certificate.SharedKeys.v33612,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 139), mark65, mark139, template172, [
       (EN.Certificate.SharedKeys.v27908, maskMove247), (EN.Certificate.SharedKeys.v33613,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 140), mark65, mark140, template172, [
       (EN.Certificate.SharedKeys.v27912, maskMove247), (EN.Certificate.SharedKeys.v33615,
       maskMove613)]⟩,
     ⟨(blockIndex 65), (blockIndex 141), mark65, mark141, template173, [
       (EN.Certificate.SharedKeys.v28035, maskMove249), (EN.Certificate.SharedKeys.v33743,
       maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 142), mark65, mark142, template173, [
       (EN.Certificate.SharedKeys.v28036, maskMove250), (EN.Certificate.SharedKeys.v33766,
       maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 143), mark65, mark143, template173, [
       (EN.Certificate.SharedKeys.v28046, maskMove250), (EN.Certificate.SharedKeys.v33777,
       maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 144), mark65, mark144, template173, [
       (EN.Certificate.SharedKeys.v28054, maskMove249), (EN.Certificate.SharedKeys.v33778,
       maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 145), mark65, mark145, template173, [
       (EN.Certificate.SharedKeys.v28045, maskMove249), (EN.Certificate.SharedKeys.v33755,
       maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 146), mark65, mark146, template173, [
       (EN.Certificate.SharedKeys.v28055, maskMove249), (EN.Certificate.SharedKeys.v33779,
       maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 147), mark65, mark147, template173, [
       (EN.Certificate.SharedKeys.v28056, maskMove249), (EN.Certificate.SharedKeys.v33780,
       maskMove615)]⟩] (by checked_rfl)

end Representatives3360

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3392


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
    [⟨(blockIndex 65), (blockIndex 148), mark65, mark148, template173, [
      (EN.Certificate.SharedKeys.v28057, maskMove249), (EN.Certificate.SharedKeys.v33781,
      maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 149), mark65, mark149, template173, [
       (EN.Certificate.SharedKeys.v28058, maskMove249), (EN.Certificate.SharedKeys.v33782,
       maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 150), mark65, mark150, template173, [
       (EN.Certificate.SharedKeys.v28060, maskMove249), (EN.Certificate.SharedKeys.v33784,
       maskMove615)]⟩,
     ⟨(blockIndex 65), (blockIndex 151), mark65, mark151, template174, [
       (EN.Certificate.SharedKeys.v29272, maskMove255), (EN.Certificate.SharedKeys.v34106,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 152), mark65, mark152, template174, [
       (EN.Certificate.SharedKeys.v29283, maskMove255), (EN.Certificate.SharedKeys.v34118,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 153), mark65, mark153, template174, [
       (EN.Certificate.SharedKeys.v29293, maskMove255), (EN.Certificate.SharedKeys.v34130,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 154), mark65, mark154, template174, [
       (EN.Certificate.SharedKeys.v29303, maskMove255), (EN.Certificate.SharedKeys.v34131,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 155), mark65, mark155, template174, [
       (EN.Certificate.SharedKeys.v29304, maskMove255), (EN.Certificate.SharedKeys.v34133,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 156), mark65, mark156, template174, [
       (EN.Certificate.SharedKeys.v29306, maskMove255), (EN.Certificate.SharedKeys.v34134,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 157), mark65, mark157, template174, [
       (EN.Certificate.SharedKeys.v29307, maskMove255), (EN.Certificate.SharedKeys.v34135,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 158), mark65, mark158, template174, [
       (EN.Certificate.SharedKeys.v29305, maskMove255), (EN.Certificate.SharedKeys.v34132,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 159), mark65, mark159, template174, [
       (EN.Certificate.SharedKeys.v29308, maskMove255), (EN.Certificate.SharedKeys.v34136,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 160), mark65, mark160, template174, [
       (EN.Certificate.SharedKeys.v29310, maskMove255), (EN.Certificate.SharedKeys.v34138,
       maskMove622)]⟩,
     ⟨(blockIndex 65), (blockIndex 161), mark65, mark161, template175, [
       (EN.Certificate.SharedKeys.v29573, maskMove258), (EN.Certificate.SharedKeys.v34289,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 162), mark65, mark162, template175, [
       (EN.Certificate.SharedKeys.v29585, maskMove258), (EN.Certificate.SharedKeys.v34314,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 163), mark65, mark163, template175, [
       (EN.Certificate.SharedKeys.v29606, maskMove258), (EN.Certificate.SharedKeys.v34326,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 164), mark65, mark164, template175, [
       (EN.Certificate.SharedKeys.v29616, maskMove258), (EN.Certificate.SharedKeys.v34327,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 165), mark65, mark165, template175, [
       (EN.Certificate.SharedKeys.v29596, maskMove258), (EN.Certificate.SharedKeys.v34302,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 166), mark65, mark166, template175, [
       (EN.Certificate.SharedKeys.v29617, maskMove258), (EN.Certificate.SharedKeys.v34329,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 167), mark65, mark167, template175, [
       (EN.Certificate.SharedKeys.v29619, maskMove258), (EN.Certificate.SharedKeys.v34330,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 168), mark65, mark168, template175, [
       (EN.Certificate.SharedKeys.v29620, maskMove258), (EN.Certificate.SharedKeys.v34331,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 169), mark65, mark169, template175, [
       (EN.Certificate.SharedKeys.v29618, maskMove258), (EN.Certificate.SharedKeys.v34328,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 170), mark65, mark170, template175, [
       (EN.Certificate.SharedKeys.v29621, maskMove258), (EN.Certificate.SharedKeys.v34332,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 171), mark65, mark171, template175, [
       (EN.Certificate.SharedKeys.v29623, maskMove258), (EN.Certificate.SharedKeys.v34334,
       maskMove625)]⟩,
     ⟨(blockIndex 65), (blockIndex 255), mark65, mark255, template176, [
       (EN.Certificate.SharedKeys.v35005, maskMove350), (EN.Certificate.SharedKeys.v36166,
       maskMove710)]⟩,
     ⟨(blockIndex 65), (blockIndex 256), mark65, mark256, template176, [
       (EN.Certificate.SharedKeys.v35012, maskMove350), (EN.Certificate.SharedKeys.v36175,
       maskMove710)]⟩,
     ⟨(blockIndex 65), (blockIndex 257), mark65, mark257, template176, [
       (EN.Certificate.SharedKeys.v35019, maskMove350), (EN.Certificate.SharedKeys.v36176,
       maskMove710)]⟩,
     ⟨(blockIndex 65), (blockIndex 259), mark65, mark259, template176, [
       (EN.Certificate.SharedKeys.v35020, maskMove350), (EN.Certificate.SharedKeys.v36177,
       maskMove710)]⟩,
     ⟨(blockIndex 65), (blockIndex 260), mark65, mark260, template176, [
       (EN.Certificate.SharedKeys.v35021, maskMove350), (EN.Certificate.SharedKeys.v36178,
       maskMove710)]⟩,
     ⟨(blockIndex 65), (blockIndex 262), mark65, mark262, template176, [
       (EN.Certificate.SharedKeys.v35022, maskMove350), (EN.Certificate.SharedKeys.v36180,
       maskMove710)]⟩,
     ⟨(blockIndex 65), (blockIndex 264), mark65, mark264, template177, [
       (EN.Certificate.SharedKeys.v35090, maskMove353), (EN.Certificate.SharedKeys.v36218,
       maskMove714)]⟩,
     ⟨(blockIndex 65), (blockIndex 265), mark65, mark265, template177, [
       (EN.Certificate.SharedKeys.v35105, maskMove353), (EN.Certificate.SharedKeys.v36227,
       maskMove714)]⟩] (by checked_rfl)

end Representatives3392

namespace Representatives3424


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 266), mark65, mark266, template177, [
      (EN.Certificate.SharedKeys.v35112, maskMove353), (EN.Certificate.SharedKeys.v36228,
      maskMove714)]⟩,
     ⟨(blockIndex 65), (blockIndex 268), mark65, mark268, template177, [
       (EN.Certificate.SharedKeys.v35098, maskMove353), (EN.Certificate.SharedKeys.v36219,
       maskMove716)]⟩,
     ⟨(blockIndex 65), (blockIndex 269), mark65, mark269, template177, [
       (EN.Certificate.SharedKeys.v35113, maskMove353), (EN.Certificate.SharedKeys.v36229,
       maskMove714)]⟩,
     ⟨(blockIndex 65), (blockIndex 270), mark65, mark270, template177, [
       (EN.Certificate.SharedKeys.v35114, maskMove353), (EN.Certificate.SharedKeys.v36230,
       maskMove714)]⟩,
     ⟨(blockIndex 65), (blockIndex 272), mark65, mark272, template177, [
       (EN.Certificate.SharedKeys.v35115, maskMove353), (EN.Certificate.SharedKeys.v36232,
       maskMove714)]⟩,
     ⟨(blockIndex 65), (blockIndex 274), mark65, mark274, template178, [
       (EN.Certificate.SharedKeys.v35294, maskMove362), (EN.Certificate.SharedKeys.v36283,
       maskMove722)]⟩,
     ⟨(blockIndex 65), (blockIndex 275), mark65, mark275, template178, [
       (EN.Certificate.SharedKeys.v35302, maskMove362), (EN.Certificate.SharedKeys.v36293,
       maskMove722)]⟩,
     ⟨(blockIndex 65), (blockIndex 276), mark65, mark276, template178, [
       (EN.Certificate.SharedKeys.v35310, maskMove362), (EN.Certificate.SharedKeys.v36294,
       maskMove722)]⟩,
     ⟨(blockIndex 65), (blockIndex 278), mark65, mark278, template178, [
       (EN.Certificate.SharedKeys.v35312, maskMove362), (EN.Certificate.SharedKeys.v36296,
       maskMove722)]⟩,
     ⟨(blockIndex 65), (blockIndex 279), mark65, mark279, template178, [
       (EN.Certificate.SharedKeys.v35313, maskMove362), (EN.Certificate.SharedKeys.v36297,
       maskMove722)]⟩,
     ⟨(blockIndex 65), (blockIndex 281), mark65, mark281, template178, [
       (EN.Certificate.SharedKeys.v35311, maskMove362), (EN.Certificate.SharedKeys.v36295,
       maskMove722)]⟩,
     ⟨(blockIndex 65), (blockIndex 282), mark65, mark282, template178, [
       (EN.Certificate.SharedKeys.v35314, maskMove362), (EN.Certificate.SharedKeys.v36299,
       maskMove722)]⟩,
     ⟨(blockIndex 65), (blockIndex 284), mark65, mark284, template179, [
       (EN.Certificate.SharedKeys.v35397, maskMove366), (EN.Certificate.SharedKeys.v36345,
       maskMove727)]⟩,
     ⟨(blockIndex 65), (blockIndex 285), mark65, mark285, template179, [
       (EN.Certificate.SharedKeys.v35414, maskMove366), (EN.Certificate.SharedKeys.v36355,
       maskMove727)]⟩,
     ⟨(blockIndex 65), (blockIndex 286), mark65, mark286, template179, [
       (EN.Certificate.SharedKeys.v35422, maskMove366), (EN.Certificate.SharedKeys.v36356,
       maskMove727)]⟩,
     ⟨(blockIndex 65), (blockIndex 288), mark65, mark288, template179, [
       (EN.Certificate.SharedKeys.v35406, maskMove366), (EN.Certificate.SharedKeys.v36346,
       maskMove729)]⟩,
     ⟨(blockIndex 65), (blockIndex 289), mark65, mark289, template179, [
       (EN.Certificate.SharedKeys.v35424, maskMove366), (EN.Certificate.SharedKeys.v36358,
       maskMove727)]⟩,
     ⟨(blockIndex 65), (blockIndex 290), mark65, mark290, template179, [
       (EN.Certificate.SharedKeys.v35425, maskMove366), (EN.Certificate.SharedKeys.v36359,
       maskMove727)]⟩,
     ⟨(blockIndex 65), (blockIndex 292), mark65, mark292, template179, [
       (EN.Certificate.SharedKeys.v35423, maskMove366), (EN.Certificate.SharedKeys.v36357,
       maskMove727)]⟩,
     ⟨(blockIndex 65), (blockIndex 293), mark65, mark293, template179, [
       (EN.Certificate.SharedKeys.v35426, maskMove366), (EN.Certificate.SharedKeys.v36361,
       maskMove727)]⟩,
     ⟨(blockIndex 65), (blockIndex 295), mark65, mark295, template180, [
       (EN.Certificate.SharedKeys.v35776, maskMove394), (EN.Certificate.SharedKeys.v36456,
       maskMove770)]⟩,
     ⟨(blockIndex 65), (blockIndex 296), mark65, mark296, template180, [
       (EN.Certificate.SharedKeys.v35784, maskMove394), (EN.Certificate.SharedKeys.v36465,
       maskMove770)]⟩,
     ⟨(blockIndex 65), (blockIndex 297), mark65, mark297, template180, [
       (EN.Certificate.SharedKeys.v35792, maskMove394), (EN.Certificate.SharedKeys.v36474,
       maskMove770)]⟩,
     ⟨(blockIndex 65), (blockIndex 299), mark65, mark299, template180, [
       (EN.Certificate.SharedKeys.v35793, maskMove394), (EN.Certificate.SharedKeys.v36478,
       maskMove770)]⟩,
     ⟨(blockIndex 65), (blockIndex 300), mark65, mark300, template180, [
       (EN.Certificate.SharedKeys.v35794, maskMove394), (EN.Certificate.SharedKeys.v36479,
       maskMove770)]⟩,
     ⟨(blockIndex 65), (blockIndex 302), mark65, mark302, template180, [
       (EN.Certificate.SharedKeys.v35795, maskMove394), (EN.Certificate.SharedKeys.v36475,
       maskMove770)]⟩,
     ⟨(blockIndex 65), (blockIndex 303), mark65, mark303, template180, [
       (EN.Certificate.SharedKeys.v35796, maskMove394), (EN.Certificate.SharedKeys.v36477,
       maskMove770)]⟩,
     ⟨(blockIndex 65), (blockIndex 305), mark65, mark305, template181, [
       (EN.Certificate.SharedKeys.v35828, maskMove398), (EN.Certificate.SharedKeys.v36528,
       maskMove774)]⟩,
     ⟨(blockIndex 65), (blockIndex 306), mark65, mark306, template181, [
       (EN.Certificate.SharedKeys.v35836, maskMove398), (EN.Certificate.SharedKeys.v36537,
       maskMove774)]⟩,
     ⟨(blockIndex 65), (blockIndex 307), mark65, mark307, template181, [
       (EN.Certificate.SharedKeys.v35842, maskMove398), (EN.Certificate.SharedKeys.v36546,
       maskMove774)]⟩,
     ⟨(blockIndex 65), (blockIndex 309), mark65, mark309, template181, [
       (EN.Certificate.SharedKeys.v35828, maskMove400), (EN.Certificate.SharedKeys.v36518,
       maskMove774)]⟩,
     ⟨(blockIndex 65), (blockIndex 310), mark65, mark310, template181, [
       (EN.Certificate.SharedKeys.v35843, maskMove398), (EN.Certificate.SharedKeys.v36550,
       maskMove774)]⟩] (by checked_rfl)

end Representatives3424

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3456


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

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
    [⟨(blockIndex 65), (blockIndex 311), mark65, mark311, template181, [
      (EN.Certificate.SharedKeys.v35844, maskMove398), (EN.Certificate.SharedKeys.v36551,
      maskMove774)]⟩,
     ⟨(blockIndex 65), (blockIndex 313), mark65, mark313, template181, [
       (EN.Certificate.SharedKeys.v35843, maskMove400), (EN.Certificate.SharedKeys.v36547,
       maskMove774)]⟩,
     ⟨(blockIndex 65), (blockIndex 314), mark65, mark314, template181, [
       (EN.Certificate.SharedKeys.v35844, maskMove400), (EN.Certificate.SharedKeys.v36549,
       maskMove774)]⟩,
     ⟨(blockIndex 65), (blockIndex 316), mark65, mark316, template182, [
       (EN.Certificate.SharedKeys.v36035, maskMove407), (EN.Certificate.SharedKeys.v36589,
       maskMove785)]⟩,
     ⟨(blockIndex 65), (blockIndex 317), mark65, mark317, template182, [
       (EN.Certificate.SharedKeys.v36044, maskMove407), (EN.Certificate.SharedKeys.v36599,
       maskMove785)]⟩,
     ⟨(blockIndex 65), (blockIndex 318), mark65, mark318, template182, [
       (EN.Certificate.SharedKeys.v36053, maskMove407), (EN.Certificate.SharedKeys.v36608,
       maskMove785)]⟩,
     ⟨(blockIndex 65), (blockIndex 320), mark65, mark320, template182, [
       (EN.Certificate.SharedKeys.v36055, maskMove407), (EN.Certificate.SharedKeys.v36611,
       maskMove785)]⟩,
     ⟨(blockIndex 65), (blockIndex 321), mark65, mark321, template182, [
       (EN.Certificate.SharedKeys.v36056, maskMove407), (EN.Certificate.SharedKeys.v36612,
       maskMove785)]⟩,
     ⟨(blockIndex 65), (blockIndex 323), mark65, mark323, template182, [
       (EN.Certificate.SharedKeys.v36054, maskMove407), (EN.Certificate.SharedKeys.v36593,
       maskMove787)]⟩,
     ⟨(blockIndex 65), (blockIndex 324), mark65, mark324, template182, [
       (EN.Certificate.SharedKeys.v36057, maskMove407), (EN.Certificate.SharedKeys.v36602,
       maskMove787)]⟩,
     ⟨(blockIndex 65), (blockIndex 325), mark65, mark325, template182, [
       (EN.Certificate.SharedKeys.v36058, maskMove407), (EN.Certificate.SharedKeys.v36610,
       maskMove785)]⟩,
     ⟨(blockIndex 65), (blockIndex 327), mark65, mark327, template183, [
       (EN.Certificate.SharedKeys.v36097, maskMove414), (EN.Certificate.SharedKeys.v36639,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 328), mark65, mark328, template183, [
       (EN.Certificate.SharedKeys.v36106, maskMove414), (EN.Certificate.SharedKeys.v36649,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 329), mark65, mark329, template183, [
       (EN.Certificate.SharedKeys.v36113, maskMove414), (EN.Certificate.SharedKeys.v36658,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 331), mark65, mark331, template183, [
       (EN.Certificate.SharedKeys.v36097, maskMove416), (EN.Certificate.SharedKeys.v36632,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 332), mark65, mark332, template183, [
       (EN.Certificate.SharedKeys.v36115, maskMove414), (EN.Certificate.SharedKeys.v36661,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 333), mark65, mark333, template183, [
       (EN.Certificate.SharedKeys.v36116, maskMove414), (EN.Certificate.SharedKeys.v36662,
       maskMove792)]⟩,
     ⟨(blockIndex 65), (blockIndex 335), mark65, mark335, template183, [
       (EN.Certificate.SharedKeys.v36114, maskMove414), (EN.Certificate.SharedKeys.v36643,
       maskMove794)]⟩,
     ⟨(blockIndex 65), (blockIndex 336), mark65, mark336, template183, [
       (EN.Certificate.SharedKeys.v36115, maskMove416), (EN.Certificate.SharedKeys.v36652,
       maskMove794)]⟩,
     ⟨(blockIndex 65), (blockIndex 337), mark65, mark337, template183, [
       (EN.Certificate.SharedKeys.v36116, maskMove416), (EN.Certificate.SharedKeys.v36660,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 66), mark66, mark66, template166, [
       (EN.Certificate.SharedKeys.v19993, maskMove170), (EN.Certificate.SharedKeys.v23901,
       maskMove536)]⟩,
     ⟨(blockIndex 66), (blockIndex 67), mark66, mark67, template166, [
       (EN.Certificate.SharedKeys.v19994, maskMove170), (EN.Certificate.SharedKeys.v23902,
       maskMove536)]⟩,
     ⟨(blockIndex 66), (blockIndex 69), mark66, mark69, template166, [
       (EN.Certificate.SharedKeys.v19994, maskMove174), (EN.Certificate.SharedKeys.v23903,
       maskMove537)]⟩,
     ⟨(blockIndex 66), (blockIndex 71), mark66, mark71, template167, [
       (EN.Certificate.SharedKeys.v20444, maskMove177), (EN.Certificate.SharedKeys.v23992,
       maskMove540)]⟩,
     ⟨(blockIndex 66), (blockIndex 72), mark66, mark72, template167, [
       (EN.Certificate.SharedKeys.v20446, maskMove179), (EN.Certificate.SharedKeys.v23994,
       maskMove542)]⟩,
     ⟨(blockIndex 66), (blockIndex 78), mark66, mark78, template167, [
       (EN.Certificate.SharedKeys.v20448, maskMove179), (EN.Certificate.SharedKeys.v23996,
       maskMove542)]⟩,
     ⟨(blockIndex 66), (blockIndex 79), mark66, mark79, template168, [
       (EN.Certificate.SharedKeys.v20603, maskMove182), (EN.Certificate.SharedKeys.v24057,
       maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 80), mark66, mark80, template168, [
       (EN.Certificate.SharedKeys.v20612, maskMove182), (EN.Certificate.SharedKeys.v24065,
       maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 81), mark66, mark81, template168, [
       (EN.Certificate.SharedKeys.v20634, maskMove182), (EN.Certificate.SharedKeys.v24079,
       maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 83), mark66, mark83, template168, [
       (EN.Certificate.SharedKeys.v20620, maskMove182), (EN.Certificate.SharedKeys.v24066,
       maskMove549)]⟩,
     ⟨(blockIndex 66), (blockIndex 84), mark66, mark84, template168, [
       (EN.Certificate.SharedKeys.v20640, maskMove182), (EN.Certificate.SharedKeys.v24084,
       maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 85), mark66, mark85, template168, [
       (EN.Certificate.SharedKeys.v20642, maskMove182), (EN.Certificate.SharedKeys.v24086,
       maskMove547)]⟩] (by checked_rfl)

end Representatives3456

namespace Representatives3488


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
    [⟨(blockIndex 66), (blockIndex 87), mark66, mark87, template168, [
      (EN.Certificate.SharedKeys.v20641, maskMove182), (EN.Certificate.SharedKeys.v24085,
      maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 88), mark66, mark88, template168, [
       (EN.Certificate.SharedKeys.v20643, maskMove182), (EN.Certificate.SharedKeys.v24087,
       maskMove547)]⟩,
     ⟨(blockIndex 66), (blockIndex 109), mark66, mark109, template169, [
       (EN.Certificate.SharedKeys.v25046, maskMove209), (EN.Certificate.SharedKeys.v29891,
       maskMove575)]⟩,
     ⟨(blockIndex 66), (blockIndex 110), mark66, mark110, template169, [
       (EN.Certificate.SharedKeys.v25047, maskMove209), (EN.Certificate.SharedKeys.v29892,
       maskMove576)]⟩,
     ⟨(blockIndex 66), (blockIndex 111), mark66, mark111, template169, [
       (EN.Certificate.SharedKeys.v25048, maskMove209), (EN.Certificate.SharedKeys.v29893,
       maskMove575)]⟩,
     ⟨(blockIndex 66), (blockIndex 112), mark66, mark112, template169, [
       (EN.Certificate.SharedKeys.v25050, maskMove209), (EN.Certificate.SharedKeys.v29895,
       maskMove575)]⟩,
     ⟨(blockIndex 66), (blockIndex 114), mark66, mark114, template170, [
       (EN.Certificate.SharedKeys.v25402, maskMove212), (EN.Certificate.SharedKeys.v30045,
       maskMove578)]⟩,
     ⟨(blockIndex 66), (blockIndex 115), mark66, mark115, template170, [
       (EN.Certificate.SharedKeys.v25411, maskMove212), (EN.Certificate.SharedKeys.v30053,
       maskMove578)]⟩,
     ⟨(blockIndex 66), (blockIndex 116), mark66, mark116, template170, [
       (EN.Certificate.SharedKeys.v25413, maskMove213), (EN.Certificate.SharedKeys.v30054,
       maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 121), mark66, mark121, template170, [
       (EN.Certificate.SharedKeys.v25414, maskMove213), (EN.Certificate.SharedKeys.v30057,
       maskMove579)]⟩,
     ⟨(blockIndex 66), (blockIndex 122), mark66, mark122, template171, [
       (EN.Certificate.SharedKeys.v25533, maskMove217), (EN.Certificate.SharedKeys.v30152,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 123), mark66, mark123, template171, [
       (EN.Certificate.SharedKeys.v25542, maskMove217), (EN.Certificate.SharedKeys.v30185,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 124), mark66, mark124, template171, [
       (EN.Certificate.SharedKeys.v25551, maskMove217), (EN.Certificate.SharedKeys.v30194,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 125), mark66, mark125, template171, [
       (EN.Certificate.SharedKeys.v25565, maskMove217), (EN.Certificate.SharedKeys.v30202,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 126), mark66, mark126, template171, [
       (EN.Certificate.SharedKeys.v25551, maskMove218), (EN.Certificate.SharedKeys.v30164,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 127), mark66, mark127, template171, [
       (EN.Certificate.SharedKeys.v25570, maskMove217), (EN.Certificate.SharedKeys.v30215,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 128), mark66, mark128, template171, [
       (EN.Certificate.SharedKeys.v25571, maskMove217), (EN.Certificate.SharedKeys.v30216,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 129), mark66, mark129, template171, [
       (EN.Certificate.SharedKeys.v25572, maskMove217), (EN.Certificate.SharedKeys.v30217,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 130), mark66, mark130, template171, [
       (EN.Certificate.SharedKeys.v25571, maskMove218), (EN.Certificate.SharedKeys.v30209,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 131), mark66, mark131, template171, [
       (EN.Certificate.SharedKeys.v25574, maskMove217), (EN.Certificate.SharedKeys.v30219,
       maskMove582)]⟩,
     ⟨(blockIndex 66), (blockIndex 132), mark66, mark132, template172, [
       (EN.Certificate.SharedKeys.v27883, maskMove247), (EN.Certificate.SharedKeys.v33589,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 133), mark66, mark133, template172, [
       (EN.Certificate.SharedKeys.v27873, maskMove247), (EN.Certificate.SharedKeys.v33600,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 134), mark66, mark134, template172, [
       (EN.Certificate.SharedKeys.v27892, maskMove247), (EN.Certificate.SharedKeys.v33619,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 135), mark66, mark135, template172, [
       (EN.Certificate.SharedKeys.v27900, maskMove247), (EN.Certificate.SharedKeys.v33627,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 136), mark66, mark136, template172, [
       (EN.Certificate.SharedKeys.v27913, maskMove247), (EN.Certificate.SharedKeys.v33634,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 137), mark66, mark137, template172, [
       (EN.Certificate.SharedKeys.v27916, maskMove247), (EN.Certificate.SharedKeys.v33635,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 138), mark66, mark138, template172, [
       (EN.Certificate.SharedKeys.v27917, maskMove247), (EN.Certificate.SharedKeys.v33636,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 139), mark66, mark139, template172, [
       (EN.Certificate.SharedKeys.v27914, maskMove247), (EN.Certificate.SharedKeys.v33637,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 140), mark66, mark140, template172, [
       (EN.Certificate.SharedKeys.v27918, maskMove247), (EN.Certificate.SharedKeys.v33639,
       maskMove613)]⟩,
     ⟨(blockIndex 66), (blockIndex 141), mark66, mark141, template173, [
       (EN.Certificate.SharedKeys.v28037, maskMove249), (EN.Certificate.SharedKeys.v33746,
       maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 142), mark66, mark142, template173, [
       (EN.Certificate.SharedKeys.v28037, maskMove250), (EN.Certificate.SharedKeys.v33769,
       maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 143), mark66, mark143, template173, [
       (EN.Certificate.SharedKeys.v28047, maskMove250), (EN.Certificate.SharedKeys.v33788,
       maskMove615)]⟩] (by checked_rfl)

end Representatives3488

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3520


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 144), mark66, mark144, template173, [
      (EN.Certificate.SharedKeys.v28055, maskMove250), (EN.Certificate.SharedKeys.v33796,
      maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 145), mark66, mark145, template173, [
       (EN.Certificate.SharedKeys.v28047, maskMove249), (EN.Certificate.SharedKeys.v33758,
       maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 146), mark66, mark146, template173, [
       (EN.Certificate.SharedKeys.v28061, maskMove249), (EN.Certificate.SharedKeys.v33803,
       maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 147), mark66, mark147, template173, [
       (EN.Certificate.SharedKeys.v28062, maskMove249), (EN.Certificate.SharedKeys.v33804,
       maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 148), mark66, mark148, template173, [
       (EN.Certificate.SharedKeys.v28063, maskMove249), (EN.Certificate.SharedKeys.v33805,
       maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 149), mark66, mark149, template173, [
       (EN.Certificate.SharedKeys.v28062, maskMove250), (EN.Certificate.SharedKeys.v33806,
       maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 150), mark66, mark150, template173, [
       (EN.Certificate.SharedKeys.v28064, maskMove249), (EN.Certificate.SharedKeys.v33808,
       maskMove615)]⟩,
     ⟨(blockIndex 66), (blockIndex 151), mark66, mark151, template174, [
       (EN.Certificate.SharedKeys.v29274, maskMove255), (EN.Certificate.SharedKeys.v34110,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 152), mark66, mark152, template174, [
       (EN.Certificate.SharedKeys.v29285, maskMove255), (EN.Certificate.SharedKeys.v34122,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 153), mark66, mark153, template174, [
       (EN.Certificate.SharedKeys.v29295, maskMove255), (EN.Certificate.SharedKeys.v34143,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 154), mark66, mark154, template174, [
       (EN.Certificate.SharedKeys.v29312, maskMove255), (EN.Certificate.SharedKeys.v34152,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 155), mark66, mark155, template174, [
       (EN.Certificate.SharedKeys.v29319, maskMove255), (EN.Certificate.SharedKeys.v34167,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 156), mark66, mark156, template174, [
       (EN.Certificate.SharedKeys.v29321, maskMove255), (EN.Certificate.SharedKeys.v34168,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 157), mark66, mark157, template174, [
       (EN.Certificate.SharedKeys.v29322, maskMove255), (EN.Certificate.SharedKeys.v34169,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 158), mark66, mark158, template174, [
       (EN.Certificate.SharedKeys.v29320, maskMove255), (EN.Certificate.SharedKeys.v34160,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 159), mark66, mark159, template174, [
       (EN.Certificate.SharedKeys.v29323, maskMove255), (EN.Certificate.SharedKeys.v34170,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 160), mark66, mark160, template174, [
       (EN.Certificate.SharedKeys.v29325, maskMove255), (EN.Certificate.SharedKeys.v34172,
       maskMove622)]⟩,
     ⟨(blockIndex 66), (blockIndex 161), mark66, mark161, template175, [
       (EN.Certificate.SharedKeys.v29575, maskMove258), (EN.Certificate.SharedKeys.v34293,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 162), mark66, mark162, template175, [
       (EN.Certificate.SharedKeys.v29587, maskMove258), (EN.Certificate.SharedKeys.v34318,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 163), mark66, mark163, template175, [
       (EN.Certificate.SharedKeys.v29608, maskMove258), (EN.Certificate.SharedKeys.v34339,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 164), mark66, mark164, template175, [
       (EN.Certificate.SharedKeys.v29625, maskMove258), (EN.Certificate.SharedKeys.v34348,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 165), mark66, mark165, template175, [
       (EN.Certificate.SharedKeys.v29598, maskMove258), (EN.Certificate.SharedKeys.v34306,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 166), mark66, mark166, template175, [
       (EN.Certificate.SharedKeys.v29632, maskMove258), (EN.Certificate.SharedKeys.v34363,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 167), mark66, mark167, template175, [
       (EN.Certificate.SharedKeys.v29634, maskMove258), (EN.Certificate.SharedKeys.v34364,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 168), mark66, mark168, template175, [
       (EN.Certificate.SharedKeys.v29635, maskMove258), (EN.Certificate.SharedKeys.v34365,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 169), mark66, mark169, template175, [
       (EN.Certificate.SharedKeys.v29633, maskMove258), (EN.Certificate.SharedKeys.v34356,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 170), mark66, mark170, template175, [
       (EN.Certificate.SharedKeys.v29636, maskMove258), (EN.Certificate.SharedKeys.v34366,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 171), mark66, mark171, template175, [
       (EN.Certificate.SharedKeys.v29638, maskMove258), (EN.Certificate.SharedKeys.v34368,
       maskMove625)]⟩,
     ⟨(blockIndex 66), (blockIndex 255), mark66, mark255, template176, [
       (EN.Certificate.SharedKeys.v35007, maskMove350), (EN.Certificate.SharedKeys.v36169,
       maskMove710)]⟩,
     ⟨(blockIndex 66), (blockIndex 256), mark66, mark256, template176, [
       (EN.Certificate.SharedKeys.v35014, maskMove350), (EN.Certificate.SharedKeys.v36184,
       maskMove710)]⟩,
     ⟨(blockIndex 66), (blockIndex 257), mark66, mark257, template176, [
       (EN.Certificate.SharedKeys.v35026, maskMove350), (EN.Certificate.SharedKeys.v36191,
       maskMove710)]⟩,
     ⟨(blockIndex 66), (blockIndex 259), mark66, mark259, template176, [
       (EN.Certificate.SharedKeys.v35032, maskMove350), (EN.Certificate.SharedKeys.v36198,
       maskMove710)]⟩] (by checked_rfl)

end Representatives3520

namespace Representatives3552


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 260), mark66, mark260, template176, [
      (EN.Certificate.SharedKeys.v35033, maskMove350), (EN.Certificate.SharedKeys.v36199,
      maskMove710)]⟩,
     ⟨(blockIndex 66), (blockIndex 262), mark66, mark262, template176, [
       (EN.Certificate.SharedKeys.v35034, maskMove350), (EN.Certificate.SharedKeys.v36201,
       maskMove710)]⟩,
     ⟨(blockIndex 66), (blockIndex 264), mark66, mark264, template177, [
       (EN.Certificate.SharedKeys.v35092, maskMove353), (EN.Certificate.SharedKeys.v36221,
       maskMove714)]⟩,
     ⟨(blockIndex 66), (blockIndex 265), mark66, mark265, template177, [
       (EN.Certificate.SharedKeys.v35107, maskMove353), (EN.Certificate.SharedKeys.v36231,
       maskMove716)]⟩,
     ⟨(blockIndex 66), (blockIndex 266), mark66, mark266, template177, [
       (EN.Certificate.SharedKeys.v35119, maskMove353), (EN.Certificate.SharedKeys.v36236,
       maskMove714)]⟩,
     ⟨(blockIndex 66), (blockIndex 268), mark66, mark268, template177, [
       (EN.Certificate.SharedKeys.v35100, maskMove353), (EN.Certificate.SharedKeys.v36223,
       maskMove716)]⟩,
     ⟨(blockIndex 66), (blockIndex 269), mark66, mark269, template177, [
       (EN.Certificate.SharedKeys.v35125, maskMove353), (EN.Certificate.SharedKeys.v36240,
       maskMove714)]⟩,
     ⟨(blockIndex 66), (blockIndex 270), mark66, mark270, template177, [
       (EN.Certificate.SharedKeys.v35126, maskMove353), (EN.Certificate.SharedKeys.v36241,
       maskMove714)]⟩,
     ⟨(blockIndex 66), (blockIndex 272), mark66, mark272, template177, [
       (EN.Certificate.SharedKeys.v35127, maskMove353), (EN.Certificate.SharedKeys.v36243,
       maskMove714)]⟩,
     ⟨(blockIndex 66), (blockIndex 274), mark66, mark274, template178, [
       (EN.Certificate.SharedKeys.v35297, maskMove362), (EN.Certificate.SharedKeys.v36287,
       maskMove722)]⟩,
     ⟨(blockIndex 66), (blockIndex 275), mark66, mark275, template178, [
       (EN.Certificate.SharedKeys.v35305, maskMove362), (EN.Certificate.SharedKeys.v36304,
       maskMove722)]⟩,
     ⟨(blockIndex 66), (blockIndex 276), mark66, mark276, template178, [
       (EN.Certificate.SharedKeys.v35319, maskMove362), (EN.Certificate.SharedKeys.v36312,
       maskMove722)]⟩,
     ⟨(blockIndex 66), (blockIndex 278), mark66, mark278, template178, [
       (EN.Certificate.SharedKeys.v35330, maskMove362), (EN.Certificate.SharedKeys.v36325,
       maskMove722)]⟩,
     ⟨(blockIndex 66), (blockIndex 279), mark66, mark279, template178, [
       (EN.Certificate.SharedKeys.v35331, maskMove362), (EN.Certificate.SharedKeys.v36326,
       maskMove722)]⟩,
     ⟨(blockIndex 66), (blockIndex 281), mark66, mark281, template178, [
       (EN.Certificate.SharedKeys.v35326, maskMove362), (EN.Certificate.SharedKeys.v36320,
       maskMove722)]⟩,
     ⟨(blockIndex 66), (blockIndex 282), mark66, mark282, template178, [
       (EN.Certificate.SharedKeys.v35332, maskMove362), (EN.Certificate.SharedKeys.v36328,
       maskMove722)]⟩,
     ⟨(blockIndex 66), (blockIndex 284), mark66, mark284, template179, [
       (EN.Certificate.SharedKeys.v35400, maskMove366), (EN.Certificate.SharedKeys.v36349,
       maskMove727)]⟩,
     ⟨(blockIndex 66), (blockIndex 285), mark66, mark285, template179, [
       (EN.Certificate.SharedKeys.v35417, maskMove366), (EN.Certificate.SharedKeys.v36360,
       maskMove729)]⟩,
     ⟨(blockIndex 66), (blockIndex 286), mark66, mark286, template179, [
       (EN.Certificate.SharedKeys.v35431, maskMove366), (EN.Certificate.SharedKeys.v36366,
       maskMove727)]⟩,
     ⟨(blockIndex 66), (blockIndex 288), mark66, mark288, template179, [
       (EN.Certificate.SharedKeys.v35409, maskMove366), (EN.Certificate.SharedKeys.v36351,
       maskMove729)]⟩,
     ⟨(blockIndex 66), (blockIndex 289), mark66, mark289, template179, [
       (EN.Certificate.SharedKeys.v35442, maskMove366), (EN.Certificate.SharedKeys.v36374,
       maskMove727)]⟩,
     ⟨(blockIndex 66), (blockIndex 290), mark66, mark290, template179, [
       (EN.Certificate.SharedKeys.v35443, maskMove366), (EN.Certificate.SharedKeys.v36375,
       maskMove727)]⟩,
     ⟨(blockIndex 66), (blockIndex 292), mark66, mark292, template179, [
       (EN.Certificate.SharedKeys.v35438, maskMove366), (EN.Certificate.SharedKeys.v36371,
       maskMove727)]⟩,
     ⟨(blockIndex 66), (blockIndex 293), mark66, mark293, template179, [
       (EN.Certificate.SharedKeys.v35444, maskMove366), (EN.Certificate.SharedKeys.v36377,
       maskMove727)]⟩,
     ⟨(blockIndex 66), (blockIndex 295), mark66, mark295, template180, [
       (EN.Certificate.SharedKeys.v35778, maskMove394), (EN.Certificate.SharedKeys.v36461,
       maskMove770)]⟩,
     ⟨(blockIndex 66), (blockIndex 296), mark66, mark296, template180, [
       (EN.Certificate.SharedKeys.v35786, maskMove394), (EN.Certificate.SharedKeys.v36470,
       maskMove770)]⟩,
     ⟨(blockIndex 66), (blockIndex 297), mark66, mark297, template180, [
       (EN.Certificate.SharedKeys.v35800, maskMove394), (EN.Certificate.SharedKeys.v36487,
       maskMove770)]⟩,
     ⟨(blockIndex 66), (blockIndex 299), mark66, mark299, template180, [
       (EN.Certificate.SharedKeys.v35807, maskMove394), (EN.Certificate.SharedKeys.v36508,
       maskMove770)]⟩,
     ⟨(blockIndex 66), (blockIndex 300), mark66, mark300, template180, [
       (EN.Certificate.SharedKeys.v35808, maskMove394), (EN.Certificate.SharedKeys.v36509,
       maskMove770)]⟩,
     ⟨(blockIndex 66), (blockIndex 302), mark66, mark302, template180, [
       (EN.Certificate.SharedKeys.v35809, maskMove394), (EN.Certificate.SharedKeys.v36494,
       maskMove770)]⟩,
     ⟨(blockIndex 66), (blockIndex 303), mark66, mark303, template180, [
       (EN.Certificate.SharedKeys.v35810, maskMove394), (EN.Certificate.SharedKeys.v36504,
       maskMove770)]⟩,
     ⟨(blockIndex 66), (blockIndex 305), mark66, mark305, template181, [
       (EN.Certificate.SharedKeys.v35830, maskMove398), (EN.Certificate.SharedKeys.v36533,
       maskMove774)]⟩] (by checked_rfl)

end Representatives3552

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3584


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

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
    [⟨(blockIndex 66), (blockIndex 306), mark66, mark306, template181, [
      (EN.Certificate.SharedKeys.v35838, maskMove398), (EN.Certificate.SharedKeys.v36542,
      maskMove774)]⟩,
     ⟨(blockIndex 66), (blockIndex 307), mark66, mark307, template181, [
       (EN.Certificate.SharedKeys.v35848, maskMove398), (EN.Certificate.SharedKeys.v36559,
       maskMove774)]⟩,
     ⟨(blockIndex 66), (blockIndex 309), mark66, mark309, template181, [
       (EN.Certificate.SharedKeys.v35832, maskMove400), (EN.Certificate.SharedKeys.v36523,
       maskMove774)]⟩,
     ⟨(blockIndex 66), (blockIndex 310), mark66, mark310, template181, [
       (EN.Certificate.SharedKeys.v35852, maskMove398), (EN.Certificate.SharedKeys.v36580,
       maskMove774)]⟩,
     ⟨(blockIndex 66), (blockIndex 311), mark66, mark311, template181, [
       (EN.Certificate.SharedKeys.v35853, maskMove398), (EN.Certificate.SharedKeys.v36581,
       maskMove774)]⟩,
     ⟨(blockIndex 66), (blockIndex 313), mark66, mark313, template181, [
       (EN.Certificate.SharedKeys.v35854, maskMove398), (EN.Certificate.SharedKeys.v36566,
       maskMove774)]⟩,
     ⟨(blockIndex 66), (blockIndex 314), mark66, mark314, template181, [
       (EN.Certificate.SharedKeys.v35855, maskMove398), (EN.Certificate.SharedKeys.v36576,
       maskMove774)]⟩,
     ⟨(blockIndex 66), (blockIndex 316), mark66, mark316, template182, [
       (EN.Certificate.SharedKeys.v36038, maskMove407), (EN.Certificate.SharedKeys.v36595,
       maskMove785)]⟩,
     ⟨(blockIndex 66), (blockIndex 317), mark66, mark317, template182, [
       (EN.Certificate.SharedKeys.v36047, maskMove407), (EN.Certificate.SharedKeys.v36604,
       maskMove785)]⟩,
     ⟨(blockIndex 66), (blockIndex 318), mark66, mark318, template182, [
       (EN.Certificate.SharedKeys.v36063, maskMove407), (EN.Certificate.SharedKeys.v36618,
       maskMove785)]⟩,
     ⟨(blockIndex 66), (blockIndex 320), mark66, mark320, template182, [
       (EN.Certificate.SharedKeys.v36076, maskMove407), (EN.Certificate.SharedKeys.v36622,
       maskMove785)]⟩,
     ⟨(blockIndex 66), (blockIndex 321), mark66, mark321, template182, [
       (EN.Certificate.SharedKeys.v36077, maskMove407), (EN.Certificate.SharedKeys.v36623,
       maskMove785)]⟩,
     ⟨(blockIndex 66), (blockIndex 323), mark66, mark323, template182, [
       (EN.Certificate.SharedKeys.v36071, maskMove407), (EN.Certificate.SharedKeys.v36595,
       maskMove787)]⟩,
     ⟨(blockIndex 66), (blockIndex 324), mark66, mark324, template182, [
       (EN.Certificate.SharedKeys.v36078, maskMove407), (EN.Certificate.SharedKeys.v36604,
       maskMove787)]⟩,
     ⟨(blockIndex 66), (blockIndex 325), mark66, mark325, template182, [
       (EN.Certificate.SharedKeys.v36079, maskMove407), (EN.Certificate.SharedKeys.v36618,
       maskMove787)]⟩,
     ⟨(blockIndex 66), (blockIndex 327), mark66, mark327, template183, [
       (EN.Certificate.SharedKeys.v36100, maskMove414), (EN.Certificate.SharedKeys.v36645,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 328), mark66, mark328, template183, [
       (EN.Certificate.SharedKeys.v36109, maskMove414), (EN.Certificate.SharedKeys.v36654,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 329), mark66, mark329, template183, [
       (EN.Certificate.SharedKeys.v36121, maskMove414), (EN.Certificate.SharedKeys.v36668,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 331), mark66, mark331, template183, [
       (EN.Certificate.SharedKeys.v36102, maskMove416), (EN.Certificate.SharedKeys.v36634,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 332), mark66, mark332, template183, [
       (EN.Certificate.SharedKeys.v36129, maskMove414), (EN.Certificate.SharedKeys.v36672,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 333), mark66, mark333, template183, [
       (EN.Certificate.SharedKeys.v36130, maskMove414), (EN.Certificate.SharedKeys.v36673,
       maskMove792)]⟩,
     ⟨(blockIndex 66), (blockIndex 335), mark66, mark335, template183, [
       (EN.Certificate.SharedKeys.v36126, maskMove414), (EN.Certificate.SharedKeys.v36645,
       maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 336), mark66, mark336, template183, [
       (EN.Certificate.SharedKeys.v36131, maskMove414), (EN.Certificate.SharedKeys.v36654,
       maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 337), mark66, mark337, template183, [
       (EN.Certificate.SharedKeys.v36132, maskMove414), (EN.Certificate.SharedKeys.v36668,
       maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 67), mark67, mark67, template166, [
       (EN.Certificate.SharedKeys.v19995, maskMove170), (EN.Certificate.SharedKeys.v23905,
       maskMove536)]⟩,
     ⟨(blockIndex 67), (blockIndex 68), mark67, mark68, template166, [
       (EN.Certificate.SharedKeys.v19996, maskMove170), (EN.Certificate.SharedKeys.v23906,
       maskMove536)]⟩,
     ⟨(blockIndex 67), (blockIndex 69), mark67, mark69, template166, [
       (EN.Certificate.SharedKeys.v19997, maskMove171), (EN.Certificate.SharedKeys.v23907,
       maskMove537)]⟩,
     ⟨(blockIndex 67), (blockIndex 72), mark67, mark72, template167, [
       (EN.Certificate.SharedKeys.v20457, maskMove177), (EN.Certificate.SharedKeys.v24007,
       maskMove540)]⟩,
     ⟨(blockIndex 67), (blockIndex 73), mark67, mark73, template167, [
       (EN.Certificate.SharedKeys.v20458, maskMove178), (EN.Certificate.SharedKeys.v24008,
       maskMove541)]⟩,
     ⟨(blockIndex 67), (blockIndex 78), mark67, mark78, template167, [
       (EN.Certificate.SharedKeys.v20460, maskMove179), (EN.Certificate.SharedKeys.v24010,
       maskMove542)]⟩,
     ⟨(blockIndex 67), (blockIndex 79), mark67, mark79, template168, [
       (EN.Certificate.SharedKeys.v20605, maskMove182), (EN.Certificate.SharedKeys.v24058,
       maskMove547)]⟩,
     ⟨(blockIndex 67), (blockIndex 80), mark67, mark80, template168, [
       (EN.Certificate.SharedKeys.v20614, maskMove182), (EN.Certificate.SharedKeys.v24067,
       maskMove547)]⟩] (by checked_rfl)

end Representatives3584

namespace Representatives3616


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
    [⟨(blockIndex 67), (blockIndex 81), mark67, mark81, template168, [
      (EN.Certificate.SharedKeys.v20636, maskMove182), (EN.Certificate.SharedKeys.v24080,
      maskMove547)]⟩,
     ⟨(blockIndex 67), (blockIndex 82), mark67, mark82, template168, [
       (EN.Certificate.SharedKeys.v20637, maskMove183), (EN.Certificate.SharedKeys.v24081,
       maskMove548)]⟩,
     ⟨(blockIndex 67), (blockIndex 83), mark67, mark83, template168, [
       (EN.Certificate.SharedKeys.v20622, maskMove182), (EN.Certificate.SharedKeys.v24067,
       maskMove549)]⟩,
     ⟨(blockIndex 67), (blockIndex 84), mark67, mark84, template168, [
       (EN.Certificate.SharedKeys.v20642, maskMove182), (EN.Certificate.SharedKeys.v24086,
       maskMove547)]⟩,
     ⟨(blockIndex 67), (blockIndex 85), mark67, mark85, template168, [
       (EN.Certificate.SharedKeys.v20649, maskMove182), (EN.Certificate.SharedKeys.v24090,
       maskMove547)]⟩,
     ⟨(blockIndex 67), (blockIndex 86), mark67, mark86, template168, [
       (EN.Certificate.SharedKeys.v20650, maskMove182), (EN.Certificate.SharedKeys.v24091,
       maskMove547)]⟩,
     ⟨(blockIndex 67), (blockIndex 87), mark67, mark87, template168, [
       (EN.Certificate.SharedKeys.v20646, maskMove182), (EN.Certificate.SharedKeys.v24086,
       maskMove549)]⟩,
     ⟨(blockIndex 67), (blockIndex 88), mark67, mark88, template168, [
       (EN.Certificate.SharedKeys.v20651, maskMove182), (EN.Certificate.SharedKeys.v24092,
       maskMove547)]⟩,
     ⟨(blockIndex 67), (blockIndex 109), mark67, mark109, template169, [
       (EN.Certificate.SharedKeys.v25047, maskMove209), (EN.Certificate.SharedKeys.v29892,
       maskMove576)]⟩,
     ⟨(blockIndex 67), (blockIndex 111), mark67, mark111, template169, [
       (EN.Certificate.SharedKeys.v25048, maskMove210), (EN.Certificate.SharedKeys.v29893,
       maskMove576)]⟩,
     ⟨(blockIndex 67), (blockIndex 112), mark67, mark112, template169, [
       (EN.Certificate.SharedKeys.v25049, maskMove210), (EN.Certificate.SharedKeys.v29896,
       maskMove576)]⟩,
     ⟨(blockIndex 67), (blockIndex 114), mark67, mark114, template170, [
       (EN.Certificate.SharedKeys.v25403, maskMove212), (EN.Certificate.SharedKeys.v30046,
       maskMove578)]⟩,
     ⟨(blockIndex 67), (blockIndex 116), mark67, mark116, template170, [
       (EN.Certificate.SharedKeys.v25405, maskMove213), (EN.Certificate.SharedKeys.v30047,
       maskMove579)]⟩,
     ⟨(blockIndex 67), (blockIndex 121), mark67, mark121, template170, [
       (EN.Certificate.SharedKeys.v25406, maskMove213), (EN.Certificate.SharedKeys.v30050,
       maskMove579)]⟩,
     ⟨(blockIndex 67), (blockIndex 122), mark67, mark122, template171, [
       (EN.Certificate.SharedKeys.v25534, maskMove217), (EN.Certificate.SharedKeys.v30153,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 123), mark67, mark123, template171, [
       (EN.Certificate.SharedKeys.v25543, maskMove217), (EN.Certificate.SharedKeys.v30186,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 124), mark67, mark124, template171, [
       (EN.Certificate.SharedKeys.v25552, maskMove217), (EN.Certificate.SharedKeys.v30195,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 125), mark67, mark125, template171, [
       (EN.Certificate.SharedKeys.v25566, maskMove217), (EN.Certificate.SharedKeys.v30203,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 126), mark67, mark126, template171, [
       (EN.Certificate.SharedKeys.v25553, maskMove218), (EN.Certificate.SharedKeys.v30165,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 127), mark67, mark127, template171, [
       (EN.Certificate.SharedKeys.v25571, maskMove217), (EN.Certificate.SharedKeys.v30216,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 128), mark67, mark128, template171, [
       (EN.Certificate.SharedKeys.v25575, maskMove217), (EN.Certificate.SharedKeys.v30221,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 129), mark67, mark129, template171, [
       (EN.Certificate.SharedKeys.v25577, maskMove217), (EN.Certificate.SharedKeys.v30222,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 130), mark67, mark130, template171, [
       (EN.Certificate.SharedKeys.v25576, maskMove217), (EN.Certificate.SharedKeys.v30210,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 131), mark67, mark131, template171, [
       (EN.Certificate.SharedKeys.v25579, maskMove217), (EN.Certificate.SharedKeys.v30224,
       maskMove582)]⟩,
     ⟨(blockIndex 67), (blockIndex 132), mark67, mark132, template172, [
       (EN.Certificate.SharedKeys.v27886, maskMove247), (EN.Certificate.SharedKeys.v33590,
       maskMove613)]⟩,
     ⟨(blockIndex 67), (blockIndex 133), mark67, mark133, template172, [
       (EN.Certificate.SharedKeys.v27876, maskMove247), (EN.Certificate.SharedKeys.v33601,
       maskMove613)]⟩,
     ⟨(blockIndex 67), (blockIndex 134), mark67, mark134, template172, [
       (EN.Certificate.SharedKeys.v27895, maskMove247), (EN.Certificate.SharedKeys.v33620,
       maskMove613)]⟩,
     ⟨(blockIndex 67), (blockIndex 135), mark67, mark135, template172, [
       (EN.Certificate.SharedKeys.v27903, maskMove247), (EN.Certificate.SharedKeys.v33628,
       maskMove613)]⟩,
     ⟨(blockIndex 67), (blockIndex 136), mark67, mark136, template172, [
       (EN.Certificate.SharedKeys.v27916, maskMove247), (EN.Certificate.SharedKeys.v33635,
       maskMove613)]⟩,
     ⟨(blockIndex 67), (blockIndex 137), mark67, mark137, template172, [
       (EN.Certificate.SharedKeys.v27928, maskMove247), (EN.Certificate.SharedKeys.v33641,
       maskMove613)]⟩,
     ⟨(blockIndex 67), (blockIndex 138), mark67, mark138, template172, [
       (EN.Certificate.SharedKeys.v27929, maskMove247), (EN.Certificate.SharedKeys.v33642,
       maskMove613)]⟩,
     ⟨(blockIndex 67), (blockIndex 139), mark67, mark139, template172, [
       (EN.Certificate.SharedKeys.v27921, maskMove247), (EN.Certificate.SharedKeys.v33643,
       maskMove613)]⟩] (by checked_rfl)

end Representatives3616

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3648


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 140), mark67, mark140, template172, [
      (EN.Certificate.SharedKeys.v27930, maskMove247), (EN.Certificate.SharedKeys.v33645,
      maskMove613)]⟩,
     ⟨(blockIndex 67), (blockIndex 141), mark67, mark141, template173, [
       (EN.Certificate.SharedKeys.v28038, maskMove249), (EN.Certificate.SharedKeys.v33747,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 142), mark67, mark142, template173, [
       (EN.Certificate.SharedKeys.v28040, maskMove250), (EN.Certificate.SharedKeys.v33770,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 143), mark67, mark143, template173, [
       (EN.Certificate.SharedKeys.v28050, maskMove250), (EN.Certificate.SharedKeys.v33789,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 144), mark67, mark144, template173, [
       (EN.Certificate.SharedKeys.v28058, maskMove250), (EN.Certificate.SharedKeys.v33797,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 145), mark67, mark145, template173, [
       (EN.Certificate.SharedKeys.v28048, maskMove249), (EN.Certificate.SharedKeys.v33759,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 146), mark67, mark146, template173, [
       (EN.Certificate.SharedKeys.v28062, maskMove249), (EN.Certificate.SharedKeys.v33804,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 147), mark67, mark147, template173, [
       (EN.Certificate.SharedKeys.v28065, maskMove249), (EN.Certificate.SharedKeys.v33810,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 148), mark67, mark148, template173, [
       (EN.Certificate.SharedKeys.v28066, maskMove249), (EN.Certificate.SharedKeys.v33811,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 149), mark67, mark149, template173, [
       (EN.Certificate.SharedKeys.v28067, maskMove249), (EN.Certificate.SharedKeys.v33812,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 150), mark67, mark150, template173, [
       (EN.Certificate.SharedKeys.v28069, maskMove249), (EN.Certificate.SharedKeys.v33814,
       maskMove615)]⟩,
     ⟨(blockIndex 67), (blockIndex 151), mark67, mark151, template174, [
       (EN.Certificate.SharedKeys.v29276, maskMove255), (EN.Certificate.SharedKeys.v34111,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 152), mark67, mark152, template174, [
       (EN.Certificate.SharedKeys.v29287, maskMove255), (EN.Certificate.SharedKeys.v34123,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 153), mark67, mark153, template174, [
       (EN.Certificate.SharedKeys.v29297, maskMove255), (EN.Certificate.SharedKeys.v34144,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 154), mark67, mark154, template174, [
       (EN.Certificate.SharedKeys.v29314, maskMove255), (EN.Certificate.SharedKeys.v34153,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 155), mark67, mark155, template174, [
       (EN.Certificate.SharedKeys.v29321, maskMove255), (EN.Certificate.SharedKeys.v34168,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 156), mark67, mark156, template174, [
       (EN.Certificate.SharedKeys.v29332, maskMove255), (EN.Certificate.SharedKeys.v34174,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 157), mark67, mark157, template174, [
       (EN.Certificate.SharedKeys.v29333, maskMove255), (EN.Certificate.SharedKeys.v34175,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 158), mark67, mark158, template174, [
       (EN.Certificate.SharedKeys.v29327, maskMove255), (EN.Certificate.SharedKeys.v34161,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 159), mark67, mark159, template174, [
       (EN.Certificate.SharedKeys.v29334, maskMove255), (EN.Certificate.SharedKeys.v34176,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 160), mark67, mark160, template174, [
       (EN.Certificate.SharedKeys.v29336, maskMove255), (EN.Certificate.SharedKeys.v34178,
       maskMove622)]⟩,
     ⟨(blockIndex 67), (blockIndex 161), mark67, mark161, template175, [
       (EN.Certificate.SharedKeys.v29577, maskMove258), (EN.Certificate.SharedKeys.v34294,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 162), mark67, mark162, template175, [
       (EN.Certificate.SharedKeys.v29589, maskMove258), (EN.Certificate.SharedKeys.v34319,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 163), mark67, mark163, template175, [
       (EN.Certificate.SharedKeys.v29610, maskMove258), (EN.Certificate.SharedKeys.v34340,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 164), mark67, mark164, template175, [
       (EN.Certificate.SharedKeys.v29627, maskMove258), (EN.Certificate.SharedKeys.v34349,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 165), mark67, mark165, template175, [
       (EN.Certificate.SharedKeys.v29600, maskMove258), (EN.Certificate.SharedKeys.v34307,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 166), mark67, mark166, template175, [
       (EN.Certificate.SharedKeys.v29634, maskMove258), (EN.Certificate.SharedKeys.v34364,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 167), mark67, mark167, template175, [
       (EN.Certificate.SharedKeys.v29645, maskMove258), (EN.Certificate.SharedKeys.v34370,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 168), mark67, mark168, template175, [
       (EN.Certificate.SharedKeys.v29646, maskMove258), (EN.Certificate.SharedKeys.v34371,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 169), mark67, mark169, template175, [
       (EN.Certificate.SharedKeys.v29640, maskMove258), (EN.Certificate.SharedKeys.v34357,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 170), mark67, mark170, template175, [
       (EN.Certificate.SharedKeys.v29647, maskMove258), (EN.Certificate.SharedKeys.v34372,
       maskMove625)]⟩,
     ⟨(blockIndex 67), (blockIndex 171), mark67, mark171, template175, [
       (EN.Certificate.SharedKeys.v29649, maskMove258), (EN.Certificate.SharedKeys.v34374,
       maskMove625)]⟩] (by checked_rfl)

end Representatives3648

namespace Representatives3680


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
    [⟨(blockIndex 67), (blockIndex 193), mark67, mark193, template184, [
      (EN.Certificate.SharedKeys.v25051, maskMove288), (EN.Certificate.SharedKeys.v29897,
      maskMove655)]⟩,
     ⟨(blockIndex 67), (blockIndex 195), mark67, mark195, template184, [
       (EN.Certificate.SharedKeys.v25052, maskMove289), (EN.Certificate.SharedKeys.v29899,
       maskMove654)]⟩,
     ⟨(blockIndex 67), (blockIndex 198), mark67, mark198, template185, [
       (EN.Certificate.SharedKeys.v25423, maskMove291), (EN.Certificate.SharedKeys.v30059,
       maskMove657)]⟩,
     ⟨(blockIndex 67), (blockIndex 204), mark67, mark204, template185, [
       (EN.Certificate.SharedKeys.v25424, maskMove292), (EN.Certificate.SharedKeys.v30062,
       maskMove658)]⟩,
     ⟨(blockIndex 67), (blockIndex 205), mark67, mark205, template186, [
       (EN.Certificate.SharedKeys.v25535, maskMove297), (EN.Certificate.SharedKeys.v30154,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 206), mark67, mark206, template186, [
       (EN.Certificate.SharedKeys.v25544, maskMove297), (EN.Certificate.SharedKeys.v30187,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 207), mark67, mark207, template186, [
       (EN.Certificate.SharedKeys.v25567, maskMove297), (EN.Certificate.SharedKeys.v30204,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 208), mark67, mark208, template186, [
       (EN.Certificate.SharedKeys.v25554, maskMove297), (EN.Certificate.SharedKeys.v30196,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 209), mark67, mark209, template186, [
       (EN.Certificate.SharedKeys.v25554, maskMove298), (EN.Certificate.SharedKeys.v30166,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 210), mark67, mark210, template186, [
       (EN.Certificate.SharedKeys.v25572, maskMove297), (EN.Certificate.SharedKeys.v30217,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 211), mark67, mark211, template186, [
       (EN.Certificate.SharedKeys.v25580, maskMove297), (EN.Certificate.SharedKeys.v30226,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 212), mark67, mark212, template186, [
       (EN.Certificate.SharedKeys.v25577, maskMove297), (EN.Certificate.SharedKeys.v30222,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 213), mark67, mark213, template186, [
       (EN.Certificate.SharedKeys.v25577, maskMove298), (EN.Certificate.SharedKeys.v30211,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 214), mark67, mark214, template186, [
       (EN.Certificate.SharedKeys.v25582, maskMove297), (EN.Certificate.SharedKeys.v30228,
       maskMove661)]⟩,
     ⟨(blockIndex 67), (blockIndex 215), mark67, mark215, template187, [
       (EN.Certificate.SharedKeys.v27887, maskMove304), (EN.Certificate.SharedKeys.v33591,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 216), mark67, mark216, template187, [
       (EN.Certificate.SharedKeys.v27877, maskMove304), (EN.Certificate.SharedKeys.v33602,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 217), mark67, mark217, template187, [
       (EN.Certificate.SharedKeys.v27904, maskMove304), (EN.Certificate.SharedKeys.v33629,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 218), mark67, mark218, template187, [
       (EN.Certificate.SharedKeys.v27896, maskMove304), (EN.Certificate.SharedKeys.v33621,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 219), mark67, mark219, template187, [
       (EN.Certificate.SharedKeys.v27917, maskMove304), (EN.Certificate.SharedKeys.v33636,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 220), mark67, mark220, template187, [
       (EN.Certificate.SharedKeys.v27931, maskMove304), (EN.Certificate.SharedKeys.v33647,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 221), mark67, mark221, template187, [
       (EN.Certificate.SharedKeys.v27929, maskMove304), (EN.Certificate.SharedKeys.v33642,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 222), mark67, mark222, template187, [
       (EN.Certificate.SharedKeys.v27922, maskMove304), (EN.Certificate.SharedKeys.v33648,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 223), mark67, mark223, template187, [
       (EN.Certificate.SharedKeys.v27932, maskMove304), (EN.Certificate.SharedKeys.v33650,
       maskMove667)]⟩,
     ⟨(blockIndex 67), (blockIndex 224), mark67, mark224, template188, [
       (EN.Certificate.SharedKeys.v28039, maskMove306), (EN.Certificate.SharedKeys.v33748,
       maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 225), mark67, mark225, template188, [
       (EN.Certificate.SharedKeys.v28041, maskMove307), (EN.Certificate.SharedKeys.v33771,
       maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 226), mark67, mark226, template188, [
       (EN.Certificate.SharedKeys.v28059, maskMove307), (EN.Certificate.SharedKeys.v33798,
       maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 227), mark67, mark227, template188, [
       (EN.Certificate.SharedKeys.v28051, maskMove307), (EN.Certificate.SharedKeys.v33790,
       maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 228), mark67, mark228, template188, [
       (EN.Certificate.SharedKeys.v28049, maskMove306), (EN.Certificate.SharedKeys.v33760,
       maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 229), mark67, mark229, template188, [
       (EN.Certificate.SharedKeys.v28063, maskMove306), (EN.Certificate.SharedKeys.v33805,
       maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 230), mark67, mark230, template188, [
       (EN.Certificate.SharedKeys.v28070, maskMove306), (EN.Certificate.SharedKeys.v33816,
       maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 231), mark67, mark231, template188, [
       (EN.Certificate.SharedKeys.v28066, maskMove306), (EN.Certificate.SharedKeys.v33811,
       maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 232), mark67, mark232, template188, [
       (EN.Certificate.SharedKeys.v28068, maskMove307), (EN.Certificate.SharedKeys.v33817,
       maskMove669)]⟩] (by checked_rfl)

end Representatives3680

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3712


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 233), mark67, mark233, template188, [
      (EN.Certificate.SharedKeys.v28072, maskMove306), (EN.Certificate.SharedKeys.v33819,
      maskMove669)]⟩,
     ⟨(blockIndex 67), (blockIndex 234), mark67, mark234, template189, [
       (EN.Certificate.SharedKeys.v29277, maskMove312), (EN.Certificate.SharedKeys.v34112,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 235), mark67, mark235, template189, [
       (EN.Certificate.SharedKeys.v29288, maskMove312), (EN.Certificate.SharedKeys.v34124,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 236), mark67, mark236, template189, [
       (EN.Certificate.SharedKeys.v29315, maskMove312), (EN.Certificate.SharedKeys.v34154,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 237), mark67, mark237, template189, [
       (EN.Certificate.SharedKeys.v29298, maskMove312), (EN.Certificate.SharedKeys.v34145,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 238), mark67, mark238, template189, [
       (EN.Certificate.SharedKeys.v29322, maskMove312), (EN.Certificate.SharedKeys.v34169,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 239), mark67, mark239, template189, [
       (EN.Certificate.SharedKeys.v29337, maskMove312), (EN.Certificate.SharedKeys.v34180,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 240), mark67, mark240, template189, [
       (EN.Certificate.SharedKeys.v29333, maskMove312), (EN.Certificate.SharedKeys.v34175,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 241), mark67, mark241, template189, [
       (EN.Certificate.SharedKeys.v29328, maskMove312), (EN.Certificate.SharedKeys.v34162,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 242), mark67, mark242, template189, [
       (EN.Certificate.SharedKeys.v29338, maskMove312), (EN.Certificate.SharedKeys.v34181,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 243), mark67, mark243, template189, [
       (EN.Certificate.SharedKeys.v29340, maskMove312), (EN.Certificate.SharedKeys.v34183,
       maskMove674)]⟩,
     ⟨(blockIndex 67), (blockIndex 244), mark67, mark244, template190, [
       (EN.Certificate.SharedKeys.v29578, maskMove315), (EN.Certificate.SharedKeys.v34295,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 245), mark67, mark245, template190, [
       (EN.Certificate.SharedKeys.v29590, maskMove315), (EN.Certificate.SharedKeys.v34320,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 246), mark67, mark246, template190, [
       (EN.Certificate.SharedKeys.v29628, maskMove315), (EN.Certificate.SharedKeys.v34350,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 247), mark67, mark247, template190, [
       (EN.Certificate.SharedKeys.v29611, maskMove315), (EN.Certificate.SharedKeys.v34341,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 248), mark67, mark248, template190, [
       (EN.Certificate.SharedKeys.v29601, maskMove315), (EN.Certificate.SharedKeys.v34308,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 249), mark67, mark249, template190, [
       (EN.Certificate.SharedKeys.v29635, maskMove315), (EN.Certificate.SharedKeys.v34365,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 250), mark67, mark250, template190, [
       (EN.Certificate.SharedKeys.v29650, maskMove315), (EN.Certificate.SharedKeys.v34376,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 251), mark67, mark251, template190, [
       (EN.Certificate.SharedKeys.v29646, maskMove315), (EN.Certificate.SharedKeys.v34371,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 252), mark67, mark252, template190, [
       (EN.Certificate.SharedKeys.v29641, maskMove315), (EN.Certificate.SharedKeys.v34358,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 253), mark67, mark253, template190, [
       (EN.Certificate.SharedKeys.v29651, maskMove315), (EN.Certificate.SharedKeys.v34377,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 254), mark67, mark254, template190, [
       (EN.Certificate.SharedKeys.v29653, maskMove315), (EN.Certificate.SharedKeys.v34379,
       maskMove677)]⟩,
     ⟨(blockIndex 67), (blockIndex 255), mark67, mark255, template176, [
       (EN.Certificate.SharedKeys.v35008, maskMove350), (EN.Certificate.SharedKeys.v36170,
       maskMove710)]⟩,
     ⟨(blockIndex 67), (blockIndex 256), mark67, mark256, template176, [
       (EN.Certificate.SharedKeys.v35015, maskMove350), (EN.Certificate.SharedKeys.v36185,
       maskMove710)]⟩,
     ⟨(blockIndex 67), (blockIndex 257), mark67, mark257, template176, [
       (EN.Certificate.SharedKeys.v35027, maskMove350), (EN.Certificate.SharedKeys.v36192,
       maskMove710)]⟩,
     ⟨(blockIndex 67), (blockIndex 258), mark67, mark258, template176, [
       (EN.Certificate.SharedKeys.v35028, maskMove351), (EN.Certificate.SharedKeys.v36193,
       maskMove711)]⟩,
     ⟨(blockIndex 67), (blockIndex 259), mark67, mark259, template176, [
       (EN.Certificate.SharedKeys.v35033, maskMove350), (EN.Certificate.SharedKeys.v36199,
       maskMove710)]⟩,
     ⟨(blockIndex 67), (blockIndex 260), mark67, mark260, template176, [
       (EN.Certificate.SharedKeys.v35036, maskMove350), (EN.Certificate.SharedKeys.v36203,
       maskMove710)]⟩,
     ⟨(blockIndex 67), (blockIndex 261), mark67, mark261, template176, [
       (EN.Certificate.SharedKeys.v35037, maskMove350), (EN.Certificate.SharedKeys.v36204,
       maskMove710)]⟩,
     ⟨(blockIndex 67), (blockIndex 262), mark67, mark262, template176, [
       (EN.Certificate.SharedKeys.v35038, maskMove350), (EN.Certificate.SharedKeys.v36206,
       maskMove710)]⟩,
     ⟨(blockIndex 67), (blockIndex 263), mark67, mark263, template176, [
       (EN.Certificate.SharedKeys.v35039, maskMove350), (EN.Certificate.SharedKeys.v36207,
       maskMove710)]⟩,
     ⟨(blockIndex 67), (blockIndex 264), mark67, mark264, template177, [
       (EN.Certificate.SharedKeys.v35093, maskMove353), (EN.Certificate.SharedKeys.v36222,
       maskMove714)]⟩] (by checked_rfl)

end Representatives3712

namespace Representatives3744


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 265), mark67, mark265, template177, [
      (EN.Certificate.SharedKeys.v35108, maskMove353), (EN.Certificate.SharedKeys.v36232,
      maskMove716)]⟩,
     ⟨(blockIndex 67), (blockIndex 266), mark67, mark266, template177, [
       (EN.Certificate.SharedKeys.v35120, maskMove353), (EN.Certificate.SharedKeys.v36237,
       maskMove714)]⟩,
     ⟨(blockIndex 67), (blockIndex 267), mark67, mark267, template177, [
       (EN.Certificate.SharedKeys.v35121, maskMove354), (EN.Certificate.SharedKeys.v36238,
       maskMove715)]⟩,
     ⟨(blockIndex 67), (blockIndex 268), mark67, mark268, template177, [
       (EN.Certificate.SharedKeys.v35101, maskMove353), (EN.Certificate.SharedKeys.v36224,
       maskMove716)]⟩,
     ⟨(blockIndex 67), (blockIndex 269), mark67, mark269, template177, [
       (EN.Certificate.SharedKeys.v35126, maskMove353), (EN.Certificate.SharedKeys.v36241,
       maskMove714)]⟩,
     ⟨(blockIndex 67), (blockIndex 270), mark67, mark270, template177, [
       (EN.Certificate.SharedKeys.v35129, maskMove353), (EN.Certificate.SharedKeys.v36245,
       maskMove714)]⟩,
     ⟨(blockIndex 67), (blockIndex 271), mark67, mark271, template177, [
       (EN.Certificate.SharedKeys.v35130, maskMove353), (EN.Certificate.SharedKeys.v36246,
       maskMove714)]⟩,
     ⟨(blockIndex 67), (blockIndex 272), mark67, mark272, template177, [
       (EN.Certificate.SharedKeys.v35131, maskMove353), (EN.Certificate.SharedKeys.v36247,
       maskMove714)]⟩,
     ⟨(blockIndex 67), (blockIndex 273), mark67, mark273, template177, [
       (EN.Certificate.SharedKeys.v35132, maskMove353), (EN.Certificate.SharedKeys.v36248,
       maskMove714)]⟩,
     ⟨(blockIndex 67), (blockIndex 274), mark67, mark274, template178, [
       (EN.Certificate.SharedKeys.v35298, maskMove362), (EN.Certificate.SharedKeys.v36288,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 275), mark67, mark275, template178, [
       (EN.Certificate.SharedKeys.v35306, maskMove362), (EN.Certificate.SharedKeys.v36305,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 276), mark67, mark276, template178, [
       (EN.Certificate.SharedKeys.v35320, maskMove362), (EN.Certificate.SharedKeys.v36313,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 277), mark67, mark277, template178, [
       (EN.Certificate.SharedKeys.v35321, maskMove363), (EN.Certificate.SharedKeys.v36314,
       maskMove723)]⟩,
     ⟨(blockIndex 67), (blockIndex 278), mark67, mark278, template178, [
       (EN.Certificate.SharedKeys.v35331, maskMove362), (EN.Certificate.SharedKeys.v36326,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 279), mark67, mark279, template178, [
       (EN.Certificate.SharedKeys.v35334, maskMove362), (EN.Certificate.SharedKeys.v36330,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 280), mark67, mark280, template178, [
       (EN.Certificate.SharedKeys.v35335, maskMove362), (EN.Certificate.SharedKeys.v36331,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 281), mark67, mark281, template178, [
       (EN.Certificate.SharedKeys.v35327, maskMove362), (EN.Certificate.SharedKeys.v36321,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 282), mark67, mark282, template178, [
       (EN.Certificate.SharedKeys.v35336, maskMove362), (EN.Certificate.SharedKeys.v36333,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 283), mark67, mark283, template178, [
       (EN.Certificate.SharedKeys.v35337, maskMove362), (EN.Certificate.SharedKeys.v36334,
       maskMove722)]⟩,
     ⟨(blockIndex 67), (blockIndex 284), mark67, mark284, template179, [
       (EN.Certificate.SharedKeys.v35401, maskMove366), (EN.Certificate.SharedKeys.v36350,
       maskMove727)]⟩,
     ⟨(blockIndex 67), (blockIndex 285), mark67, mark285, template179, [
       (EN.Certificate.SharedKeys.v35418, maskMove366), (EN.Certificate.SharedKeys.v36361,
       maskMove729)]⟩,
     ⟨(blockIndex 67), (blockIndex 286), mark67, mark286, template179, [
       (EN.Certificate.SharedKeys.v35432, maskMove366), (EN.Certificate.SharedKeys.v36367,
       maskMove727)]⟩,
     ⟨(blockIndex 67), (blockIndex 287), mark67, mark287, template179, [
       (EN.Certificate.SharedKeys.v35433, maskMove367), (EN.Certificate.SharedKeys.v36368,
       maskMove728)]⟩,
     ⟨(blockIndex 67), (blockIndex 288), mark67, mark288, template179, [
       (EN.Certificate.SharedKeys.v35410, maskMove366), (EN.Certificate.SharedKeys.v36352,
       maskMove729)]⟩,
     ⟨(blockIndex 67), (blockIndex 289), mark67, mark289, template179, [
       (EN.Certificate.SharedKeys.v35443, maskMove366), (EN.Certificate.SharedKeys.v36375,
       maskMove727)]⟩,
     ⟨(blockIndex 67), (blockIndex 290), mark67, mark290, template179, [
       (EN.Certificate.SharedKeys.v35446, maskMove366), (EN.Certificate.SharedKeys.v36379,
       maskMove727)]⟩,
     ⟨(blockIndex 67), (blockIndex 291), mark67, mark291, template179, [
       (EN.Certificate.SharedKeys.v35447, maskMove366), (EN.Certificate.SharedKeys.v36380,
       maskMove727)]⟩,
     ⟨(blockIndex 67), (blockIndex 292), mark67, mark292, template179, [
       (EN.Certificate.SharedKeys.v35439, maskMove366), (EN.Certificate.SharedKeys.v36372,
       maskMove727)]⟩,
     ⟨(blockIndex 67), (blockIndex 293), mark67, mark293, template179, [
       (EN.Certificate.SharedKeys.v35448, maskMove366), (EN.Certificate.SharedKeys.v36381,
       maskMove727)]⟩,
     ⟨(blockIndex 67), (blockIndex 294), mark67, mark294, template179, [
       (EN.Certificate.SharedKeys.v35449, maskMove366), (EN.Certificate.SharedKeys.v36382,
       maskMove727)]⟩,
     ⟨(blockIndex 67), (blockIndex 295), mark67, mark295, template180, [
       (EN.Certificate.SharedKeys.v35779, maskMove394), (EN.Certificate.SharedKeys.v36462,
       maskMove770)]⟩,
     ⟨(blockIndex 67), (blockIndex 296), mark67, mark296, template180, [
       (EN.Certificate.SharedKeys.v35787, maskMove394), (EN.Certificate.SharedKeys.v36471,
       maskMove770)]⟩] (by checked_rfl)

end Representatives3744

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3776


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 297), mark67, mark297, template180, [
      (EN.Certificate.SharedKeys.v35801, maskMove394), (EN.Certificate.SharedKeys.v36488,
      maskMove770)]⟩,
     ⟨(blockIndex 67), (blockIndex 298), mark67, mark298, template180, [
       (EN.Certificate.SharedKeys.v35802, maskMove395), (EN.Certificate.SharedKeys.v36489,
       maskMove771)]⟩,
     ⟨(blockIndex 67), (blockIndex 299), mark67, mark299, template180, [
       (EN.Certificate.SharedKeys.v35808, maskMove394), (EN.Certificate.SharedKeys.v36509,
       maskMove770)]⟩,
     ⟨(blockIndex 67), (blockIndex 300), mark67, mark300, template180, [
       (EN.Certificate.SharedKeys.v35812, maskMove394), (EN.Certificate.SharedKeys.v36511,
       maskMove770)]⟩,
     ⟨(blockIndex 67), (blockIndex 301), mark67, mark301, template180, [
       (EN.Certificate.SharedKeys.v35813, maskMove394), (EN.Certificate.SharedKeys.v36512,
       maskMove770)]⟩,
     ⟨(blockIndex 67), (blockIndex 302), mark67, mark302, template180, [
       (EN.Certificate.SharedKeys.v35814, maskMove394), (EN.Certificate.SharedKeys.v36495,
       maskMove770)]⟩,
     ⟨(blockIndex 67), (blockIndex 303), mark67, mark303, template180, [
       (EN.Certificate.SharedKeys.v35815, maskMove394), (EN.Certificate.SharedKeys.v36505,
       maskMove770)]⟩,
     ⟨(blockIndex 67), (blockIndex 304), mark67, mark304, template180, [
       (EN.Certificate.SharedKeys.v35816, maskMove394), (EN.Certificate.SharedKeys.v36506,
       maskMove771)]⟩,
     ⟨(blockIndex 67), (blockIndex 305), mark67, mark305, template181, [
       (EN.Certificate.SharedKeys.v35831, maskMove398), (EN.Certificate.SharedKeys.v36534,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 306), mark67, mark306, template181, [
       (EN.Certificate.SharedKeys.v35839, maskMove398), (EN.Certificate.SharedKeys.v36543,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 307), mark67, mark307, template181, [
       (EN.Certificate.SharedKeys.v35849, maskMove398), (EN.Certificate.SharedKeys.v36560,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 308), mark67, mark308, template181, [
       (EN.Certificate.SharedKeys.v35850, maskMove399), (EN.Certificate.SharedKeys.v36561,
       maskMove775)]⟩,
     ⟨(blockIndex 67), (blockIndex 309), mark67, mark309, template181, [
       (EN.Certificate.SharedKeys.v35833, maskMove400), (EN.Certificate.SharedKeys.v36524,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 310), mark67, mark310, template181, [
       (EN.Certificate.SharedKeys.v35853, maskMove398), (EN.Certificate.SharedKeys.v36581,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 311), mark67, mark311, template181, [
       (EN.Certificate.SharedKeys.v35857, maskMove398), (EN.Certificate.SharedKeys.v36583,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 312), mark67, mark312, template181, [
       (EN.Certificate.SharedKeys.v35858, maskMove398), (EN.Certificate.SharedKeys.v36584,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 313), mark67, mark313, template181, [
       (EN.Certificate.SharedKeys.v35855, maskMove400), (EN.Certificate.SharedKeys.v36567,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 314), mark67, mark314, template181, [
       (EN.Certificate.SharedKeys.v35859, maskMove398), (EN.Certificate.SharedKeys.v36577,
       maskMove774)]⟩,
     ⟨(blockIndex 67), (blockIndex 315), mark67, mark315, template181, [
       (EN.Certificate.SharedKeys.v35860, maskMove398), (EN.Certificate.SharedKeys.v36578,
       maskMove775)]⟩,
     ⟨(blockIndex 67), (blockIndex 316), mark67, mark316, template182, [
       (EN.Certificate.SharedKeys.v36039, maskMove407), (EN.Certificate.SharedKeys.v36596,
       maskMove785)]⟩,
     ⟨(blockIndex 67), (blockIndex 317), mark67, mark317, template182, [
       (EN.Certificate.SharedKeys.v36048, maskMove407), (EN.Certificate.SharedKeys.v36605,
       maskMove785)]⟩,
     ⟨(blockIndex 67), (blockIndex 318), mark67, mark318, template182, [
       (EN.Certificate.SharedKeys.v36064, maskMove407), (EN.Certificate.SharedKeys.v36619,
       maskMove785)]⟩,
     ⟨(blockIndex 67), (blockIndex 319), mark67, mark319, template182, [
       (EN.Certificate.SharedKeys.v36065, maskMove408), (EN.Certificate.SharedKeys.v36620,
       maskMove786)]⟩,
     ⟨(blockIndex 67), (blockIndex 320), mark67, mark320, template182, [
       (EN.Certificate.SharedKeys.v36077, maskMove407), (EN.Certificate.SharedKeys.v36623,
       maskMove785)]⟩,
     ⟨(blockIndex 67), (blockIndex 321), mark67, mark321, template182, [
       (EN.Certificate.SharedKeys.v36081, maskMove407), (EN.Certificate.SharedKeys.v36625,
       maskMove785)]⟩,
     ⟨(blockIndex 67), (blockIndex 322), mark67, mark322, template182, [
       (EN.Certificate.SharedKeys.v36082, maskMove407), (EN.Certificate.SharedKeys.v36626,
       maskMove785)]⟩,
     ⟨(blockIndex 67), (blockIndex 323), mark67, mark323, template182, [
       (EN.Certificate.SharedKeys.v36072, maskMove407), (EN.Certificate.SharedKeys.v36596,
       maskMove787)]⟩,
     ⟨(blockIndex 67), (blockIndex 324), mark67, mark324, template182, [
       (EN.Certificate.SharedKeys.v36083, maskMove407), (EN.Certificate.SharedKeys.v36605,
       maskMove787)]⟩,
     ⟨(blockIndex 67), (blockIndex 325), mark67, mark325, template182, [
       (EN.Certificate.SharedKeys.v36084, maskMove407), (EN.Certificate.SharedKeys.v36619,
       maskMove787)]⟩,
     ⟨(blockIndex 67), (blockIndex 326), mark67, mark326, template182, [
       (EN.Certificate.SharedKeys.v36085, maskMove407), (EN.Certificate.SharedKeys.v36620,
       maskMove788)]⟩,
     ⟨(blockIndex 67), (blockIndex 327), mark67, mark327, template183, [
       (EN.Certificate.SharedKeys.v36101, maskMove414), (EN.Certificate.SharedKeys.v36646,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 328), mark67, mark328, template183, [
       (EN.Certificate.SharedKeys.v36110, maskMove414), (EN.Certificate.SharedKeys.v36655,
       maskMove792)]⟩] (by checked_rfl)

end Representatives3776

namespace Representatives3808


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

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
    [⟨(blockIndex 67), (blockIndex 329), mark67, mark329, template183, [
      (EN.Certificate.SharedKeys.v36122, maskMove414), (EN.Certificate.SharedKeys.v36669,
      maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 330), mark67, mark330, template183, [
       (EN.Certificate.SharedKeys.v36123, maskMove415), (EN.Certificate.SharedKeys.v36670,
       maskMove793)]⟩,
     ⟨(blockIndex 67), (blockIndex 331), mark67, mark331, template183, [
       (EN.Certificate.SharedKeys.v36103, maskMove416), (EN.Certificate.SharedKeys.v36635,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 332), mark67, mark332, template183, [
       (EN.Certificate.SharedKeys.v36130, maskMove414), (EN.Certificate.SharedKeys.v36673,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 333), mark67, mark333, template183, [
       (EN.Certificate.SharedKeys.v36134, maskMove414), (EN.Certificate.SharedKeys.v36675,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 334), mark67, mark334, template183, [
       (EN.Certificate.SharedKeys.v36135, maskMove414), (EN.Certificate.SharedKeys.v36676,
       maskMove792)]⟩,
     ⟨(blockIndex 67), (blockIndex 335), mark67, mark335, template183, [
       (EN.Certificate.SharedKeys.v36127, maskMove414), (EN.Certificate.SharedKeys.v36646,
       maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 336), mark67, mark336, template183, [
       (EN.Certificate.SharedKeys.v36132, maskMove416), (EN.Certificate.SharedKeys.v36655,
       maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 337), mark67, mark337, template183, [
       (EN.Certificate.SharedKeys.v36136, maskMove414), (EN.Certificate.SharedKeys.v36669,
       maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 338), mark67, mark338, template183, [
       (EN.Certificate.SharedKeys.v36137, maskMove414), (EN.Certificate.SharedKeys.v36670,
       maskMove795)]⟩,
     ⟨(blockIndex 69), (blockIndex 69), mark69, mark69, template166, [
       (EN.Certificate.SharedKeys.v19996, maskMove172), (EN.Certificate.SharedKeys.v23910,
       maskMove536)]⟩,
     ⟨(blockIndex 69), (blockIndex 78), mark69, mark78, template167, [
       (EN.Certificate.SharedKeys.v20462, maskMove177), (EN.Certificate.SharedKeys.v24013,
       maskMove540)]⟩,
     ⟨(blockIndex 69), (blockIndex 79), mark69, mark79, template168, [
       (EN.Certificate.SharedKeys.v20607, maskMove182), (EN.Certificate.SharedKeys.v24060,
       maskMove547)]⟩,
     ⟨(blockIndex 69), (blockIndex 80), mark69, mark80, template168, [
       (EN.Certificate.SharedKeys.v20616, maskMove182), (EN.Certificate.SharedKeys.v24069,
       maskMove547)]⟩,
     ⟨(blockIndex 69), (blockIndex 81), mark69, mark81, template168, [
       (EN.Certificate.SharedKeys.v20639, maskMove182), (EN.Certificate.SharedKeys.v24083,
       maskMove547)]⟩,
     ⟨(blockIndex 69), (blockIndex 83), mark69, mark83, template168, [
       (EN.Certificate.SharedKeys.v20624, maskMove182), (EN.Certificate.SharedKeys.v24070,
       maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 84), mark69, mark84, template168, [
       (EN.Certificate.SharedKeys.v20644, maskMove182), (EN.Certificate.SharedKeys.v24088,
       maskMove547)]⟩,
     ⟨(blockIndex 69), (blockIndex 85), mark69, mark85, template168, [
       (EN.Certificate.SharedKeys.v20652, maskMove182), (EN.Certificate.SharedKeys.v24093,
       maskMove547)]⟩,
     ⟨(blockIndex 69), (blockIndex 87), mark69, mark87, template168, [
       (EN.Certificate.SharedKeys.v20648, maskMove182), (EN.Certificate.SharedKeys.v24089,
       maskMove549)]⟩,
     ⟨(blockIndex 69), (blockIndex 88), mark69, mark88, template168, [
       (EN.Certificate.SharedKeys.v20654, maskMove182), (EN.Certificate.SharedKeys.v24095,
       maskMove547)]⟩,
     ⟨(blockIndex 69), (blockIndex 112), mark69, mark112, template169, [
       (EN.Certificate.SharedKeys.v25054, maskMove209), (EN.Certificate.SharedKeys.v29903,
       maskMove576)]⟩,
     ⟨(blockIndex 69), (blockIndex 121), mark69, mark121, template170, [
       (EN.Certificate.SharedKeys.v25427, maskMove212), (EN.Certificate.SharedKeys.v30066,
       maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 122), mark69, mark122, template171, [
       (EN.Certificate.SharedKeys.v25536, maskMove217), (EN.Certificate.SharedKeys.v30157,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 123), mark69, mark123, template171, [
       (EN.Certificate.SharedKeys.v25545, maskMove217), (EN.Certificate.SharedKeys.v30190,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 124), mark69, mark124, template171, [
       (EN.Certificate.SharedKeys.v25555, maskMove217), (EN.Certificate.SharedKeys.v30199,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 125), mark69, mark125, template171, [
       (EN.Certificate.SharedKeys.v25568, maskMove217), (EN.Certificate.SharedKeys.v30207,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 126), mark69, mark126, template171, [
       (EN.Certificate.SharedKeys.v25555, maskMove218), (EN.Certificate.SharedKeys.v30169,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 127), mark69, mark127, template171, [
       (EN.Certificate.SharedKeys.v25573, maskMove217), (EN.Certificate.SharedKeys.v30220,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 128), mark69, mark128, template171, [
       (EN.Certificate.SharedKeys.v25578, maskMove217), (EN.Certificate.SharedKeys.v30225,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 129), mark69, mark129, template171, [
       (EN.Certificate.SharedKeys.v25581, maskMove217), (EN.Certificate.SharedKeys.v30229,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 130), mark69, mark130, template171, [
       (EN.Certificate.SharedKeys.v25578, maskMove218), (EN.Certificate.SharedKeys.v30214,
       maskMove582)]⟩,
     ⟨(blockIndex 69), (blockIndex 131), mark69, mark131, template171, [
       (EN.Certificate.SharedKeys.v25584, maskMove217), (EN.Certificate.SharedKeys.v30234,
       maskMove582)]⟩] (by checked_rfl)

end Representatives3808

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3840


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
    [⟨(blockIndex 69), (blockIndex 132), mark69, mark132, template172, [
      (EN.Certificate.SharedKeys.v27885, maskMove247), (EN.Certificate.SharedKeys.v33595,
      maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 133), mark69, mark133, template172, [
       (EN.Certificate.SharedKeys.v27875, maskMove247), (EN.Certificate.SharedKeys.v33606,
       maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 134), mark69, mark134, template172, [
       (EN.Certificate.SharedKeys.v27894, maskMove247), (EN.Certificate.SharedKeys.v33625,
       maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 135), mark69, mark135, template172, [
       (EN.Certificate.SharedKeys.v27902, maskMove247), (EN.Certificate.SharedKeys.v33633,
       maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 136), mark69, mark136, template172, [
       (EN.Certificate.SharedKeys.v27915, maskMove247), (EN.Certificate.SharedKeys.v33640,
       maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 137), mark69, mark137, template172, [
       (EN.Certificate.SharedKeys.v27925, maskMove247), (EN.Certificate.SharedKeys.v33646,
       maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 138), mark69, mark138, template172, [
       (EN.Certificate.SharedKeys.v27926, maskMove247), (EN.Certificate.SharedKeys.v33651,
       maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 139), mark69, mark139, template172, [
       (EN.Certificate.SharedKeys.v27920, maskMove247), (EN.Certificate.SharedKeys.v33655,
       maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 140), mark69, mark140, template172, [
       (EN.Certificate.SharedKeys.v27927, maskMove247), (EN.Certificate.SharedKeys.v33660,
       maskMove613)]⟩,
     ⟨(blockIndex 69), (blockIndex 141), mark69, mark141, template173, [
       (EN.Certificate.SharedKeys.v28041, maskMove249), (EN.Certificate.SharedKeys.v33752,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 142), mark69, mark142, template173, [
       (EN.Certificate.SharedKeys.v28039, maskMove250), (EN.Certificate.SharedKeys.v33775,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 143), mark69, mark143, template173, [
       (EN.Certificate.SharedKeys.v28049, maskMove250), (EN.Certificate.SharedKeys.v33794,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 144), mark69, mark144, template173, [
       (EN.Certificate.SharedKeys.v28057, maskMove250), (EN.Certificate.SharedKeys.v33802,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 145), mark69, mark145, template173, [
       (EN.Certificate.SharedKeys.v28051, maskMove249), (EN.Certificate.SharedKeys.v33764,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 146), mark69, mark146, template173, [
       (EN.Certificate.SharedKeys.v28063, maskMove250), (EN.Certificate.SharedKeys.v33809,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 147), mark69, mark147, template173, [
       (EN.Certificate.SharedKeys.v28068, maskMove249), (EN.Certificate.SharedKeys.v33815,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 148), mark69, mark148, template173, [
       (EN.Certificate.SharedKeys.v28071, maskMove249), (EN.Certificate.SharedKeys.v33820,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 149), mark69, mark149, template173, [
       (EN.Certificate.SharedKeys.v28066, maskMove250), (EN.Certificate.SharedKeys.v33824,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 150), mark69, mark150, template173, [
       (EN.Certificate.SharedKeys.v28072, maskMove250), (EN.Certificate.SharedKeys.v33829,
       maskMove615)]⟩,
     ⟨(blockIndex 69), (blockIndex 151), mark69, mark151, template174, [
       (EN.Certificate.SharedKeys.v29279, maskMove255), (EN.Certificate.SharedKeys.v34116,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 152), mark69, mark152, template174, [
       (EN.Certificate.SharedKeys.v29290, maskMove255), (EN.Certificate.SharedKeys.v34128,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 153), mark69, mark153, template174, [
       (EN.Certificate.SharedKeys.v29300, maskMove255), (EN.Certificate.SharedKeys.v34149,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 154), mark69, mark154, template174, [
       (EN.Certificate.SharedKeys.v29317, maskMove255), (EN.Certificate.SharedKeys.v34158,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 155), mark69, mark155, template174, [
       (EN.Certificate.SharedKeys.v29324, maskMove255), (EN.Certificate.SharedKeys.v34173,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 156), mark69, mark156, template174, [
       (EN.Certificate.SharedKeys.v29335, maskMove255), (EN.Certificate.SharedKeys.v34179,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 157), mark69, mark157, template174, [
       (EN.Certificate.SharedKeys.v29339, maskMove255), (EN.Certificate.SharedKeys.v34184,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 158), mark69, mark158, template174, [
       (EN.Certificate.SharedKeys.v29330, maskMove255), (EN.Certificate.SharedKeys.v34166,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 159), mark69, mark159, template174, [
       (EN.Certificate.SharedKeys.v29342, maskMove255), (EN.Certificate.SharedKeys.v34188,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 160), mark69, mark160, template174, [
       (EN.Certificate.SharedKeys.v29345, maskMove255), (EN.Certificate.SharedKeys.v34193,
       maskMove622)]⟩,
     ⟨(blockIndex 69), (blockIndex 161), mark69, mark161, template175, [
       (EN.Certificate.SharedKeys.v29580, maskMove258), (EN.Certificate.SharedKeys.v34299,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 162), mark69, mark162, template175, [
       (EN.Certificate.SharedKeys.v29592, maskMove258), (EN.Certificate.SharedKeys.v34324,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 163), mark69, mark163, template175, [
       (EN.Certificate.SharedKeys.v29613, maskMove258), (EN.Certificate.SharedKeys.v34345,
       maskMove625)]⟩] (by checked_rfl)

end Representatives3840

namespace Representatives3872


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
    [⟨(blockIndex 69), (blockIndex 164), mark69, mark164, template175, [
      (EN.Certificate.SharedKeys.v29630, maskMove258), (EN.Certificate.SharedKeys.v34354,
      maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 165), mark69, mark165, template175, [
       (EN.Certificate.SharedKeys.v29603, maskMove258), (EN.Certificate.SharedKeys.v34312,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 166), mark69, mark166, template175, [
       (EN.Certificate.SharedKeys.v29637, maskMove258), (EN.Certificate.SharedKeys.v34369,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 167), mark69, mark167, template175, [
       (EN.Certificate.SharedKeys.v29648, maskMove258), (EN.Certificate.SharedKeys.v34375,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 168), mark69, mark168, template175, [
       (EN.Certificate.SharedKeys.v29652, maskMove258), (EN.Certificate.SharedKeys.v34380,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 169), mark69, mark169, template175, [
       (EN.Certificate.SharedKeys.v29643, maskMove258), (EN.Certificate.SharedKeys.v34362,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 170), mark69, mark170, template175, [
       (EN.Certificate.SharedKeys.v29655, maskMove258), (EN.Certificate.SharedKeys.v34384,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 171), mark69, mark171, template175, [
       (EN.Certificate.SharedKeys.v29658, maskMove258), (EN.Certificate.SharedKeys.v34389,
       maskMove625)]⟩,
     ⟨(blockIndex 69), (blockIndex 255), mark69, mark255, template176, [
       (EN.Certificate.SharedKeys.v35010, maskMove350), (EN.Certificate.SharedKeys.v36173,
       maskMove710)]⟩,
     ⟨(blockIndex 69), (blockIndex 256), mark69, mark256, template176, [
       (EN.Certificate.SharedKeys.v35017, maskMove350), (EN.Certificate.SharedKeys.v36188,
       maskMove710)]⟩,
     ⟨(blockIndex 69), (blockIndex 257), mark69, mark257, template176, [
       (EN.Certificate.SharedKeys.v35031, maskMove350), (EN.Certificate.SharedKeys.v36197,
       maskMove710)]⟩,
     ⟨(blockIndex 69), (blockIndex 259), mark69, mark259, template176, [
       (EN.Certificate.SharedKeys.v35035, maskMove350), (EN.Certificate.SharedKeys.v36202,
       maskMove710)]⟩,
     ⟨(blockIndex 69), (blockIndex 260), mark69, mark260, template176, [
       (EN.Certificate.SharedKeys.v35040, maskMove350), (EN.Certificate.SharedKeys.v36208,
       maskMove710)]⟩,
     ⟨(blockIndex 69), (blockIndex 262), mark69, mark262, template176, [
       (EN.Certificate.SharedKeys.v35043, maskMove350), (EN.Certificate.SharedKeys.v36214,
       maskMove710)]⟩,
     ⟨(blockIndex 69), (blockIndex 264), mark69, mark264, template177, [
       (EN.Certificate.SharedKeys.v35095, maskMove353), (EN.Certificate.SharedKeys.v36225,
       maskMove714)]⟩,
     ⟨(blockIndex 69), (blockIndex 265), mark69, mark265, template177, [
       (EN.Certificate.SharedKeys.v35110, maskMove353), (EN.Certificate.SharedKeys.v36233,
       maskMove716)]⟩,
     ⟨(blockIndex 69), (blockIndex 266), mark69, mark266, template177, [
       (EN.Certificate.SharedKeys.v35124, maskMove353), (EN.Certificate.SharedKeys.v36239,
       maskMove714)]⟩,
     ⟨(blockIndex 69), (blockIndex 268), mark69, mark268, template177, [
       (EN.Certificate.SharedKeys.v35103, maskMove353), (EN.Certificate.SharedKeys.v36225,
       maskMove716)]⟩,
     ⟨(blockIndex 69), (blockIndex 269), mark69, mark269, template177, [
       (EN.Certificate.SharedKeys.v35128, maskMove353), (EN.Certificate.SharedKeys.v36244,
       maskMove714)]⟩,
     ⟨(blockIndex 69), (blockIndex 270), mark69, mark270, template177, [
       (EN.Certificate.SharedKeys.v35133, maskMove353), (EN.Certificate.SharedKeys.v36249,
       maskMove714)]⟩,
     ⟨(blockIndex 69), (blockIndex 272), mark69, mark272, template177, [
       (EN.Certificate.SharedKeys.v35136, maskMove353), (EN.Certificate.SharedKeys.v36249,
       maskMove716)]⟩,
     ⟨(blockIndex 69), (blockIndex 274), mark69, mark274, template178, [
       (EN.Certificate.SharedKeys.v35300, maskMove362), (EN.Certificate.SharedKeys.v36291,
       maskMove722)]⟩,
     ⟨(blockIndex 69), (blockIndex 275), mark69, mark275, template178, [
       (EN.Certificate.SharedKeys.v35308, maskMove362), (EN.Certificate.SharedKeys.v36308,
       maskMove722)]⟩,
     ⟨(blockIndex 69), (blockIndex 276), mark69, mark276, template178, [
       (EN.Certificate.SharedKeys.v35324, maskMove362), (EN.Certificate.SharedKeys.v36318,
       maskMove722)]⟩,
     ⟨(blockIndex 69), (blockIndex 278), mark69, mark278, template178, [
       (EN.Certificate.SharedKeys.v35333, maskMove362), (EN.Certificate.SharedKeys.v36329,
       maskMove722)]⟩,
     ⟨(blockIndex 69), (blockIndex 279), mark69, mark279, template178, [
       (EN.Certificate.SharedKeys.v35338, maskMove362), (EN.Certificate.SharedKeys.v36335,
       maskMove722)]⟩,
     ⟨(blockIndex 69), (blockIndex 281), mark69, mark281, template178, [
       (EN.Certificate.SharedKeys.v35329, maskMove362), (EN.Certificate.SharedKeys.v36324,
       maskMove722)]⟩,
     ⟨(blockIndex 69), (blockIndex 282), mark69, mark282, template178, [
       (EN.Certificate.SharedKeys.v35341, maskMove362), (EN.Certificate.SharedKeys.v36341,
       maskMove722)]⟩,
     ⟨(blockIndex 69), (blockIndex 284), mark69, mark284, template179, [
       (EN.Certificate.SharedKeys.v35403, maskMove366), (EN.Certificate.SharedKeys.v36353,
       maskMove727)]⟩,
     ⟨(blockIndex 69), (blockIndex 285), mark69, mark285, template179, [
       (EN.Certificate.SharedKeys.v35420, maskMove366), (EN.Certificate.SharedKeys.v36362,
       maskMove729)]⟩,
     ⟨(blockIndex 69), (blockIndex 286), mark69, mark286, template179, [
       (EN.Certificate.SharedKeys.v35436, maskMove366), (EN.Certificate.SharedKeys.v36369,
       maskMove727)]⟩,
     ⟨(blockIndex 69), (blockIndex 288), mark69, mark288, template179, [
       (EN.Certificate.SharedKeys.v35412, maskMove366), (EN.Certificate.SharedKeys.v36353,
       maskMove729)]⟩] (by checked_rfl)

end Representatives3872

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3904


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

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
    [⟨(blockIndex 69), (blockIndex 289), mark69, mark289, template179, [
      (EN.Certificate.SharedKeys.v35445, maskMove366), (EN.Certificate.SharedKeys.v36378,
      maskMove727)]⟩,
     ⟨(blockIndex 69), (blockIndex 290), mark69, mark290, template179, [
       (EN.Certificate.SharedKeys.v35450, maskMove366), (EN.Certificate.SharedKeys.v36383,
       maskMove727)]⟩,
     ⟨(blockIndex 69), (blockIndex 292), mark69, mark292, template179, [
       (EN.Certificate.SharedKeys.v35441, maskMove366), (EN.Certificate.SharedKeys.v36373,
       maskMove727)]⟩,
     ⟨(blockIndex 69), (blockIndex 293), mark69, mark293, template179, [
       (EN.Certificate.SharedKeys.v35453, maskMove366), (EN.Certificate.SharedKeys.v36383,
       maskMove729)]⟩,
     ⟨(blockIndex 69), (blockIndex 295), mark69, mark295, template180, [
       (EN.Certificate.SharedKeys.v35782, maskMove394), (EN.Certificate.SharedKeys.v36463,
       maskMove770)]⟩,
     ⟨(blockIndex 69), (blockIndex 296), mark69, mark296, template180, [
       (EN.Certificate.SharedKeys.v35790, maskMove394), (EN.Certificate.SharedKeys.v36472,
       maskMove770)]⟩,
     ⟨(blockIndex 69), (blockIndex 297), mark69, mark297, template180, [
       (EN.Certificate.SharedKeys.v35806, maskMove394), (EN.Certificate.SharedKeys.v36490,
       maskMove770)]⟩,
     ⟨(blockIndex 69), (blockIndex 299), mark69, mark299, template180, [
       (EN.Certificate.SharedKeys.v35811, maskMove394), (EN.Certificate.SharedKeys.v36510,
       maskMove770)]⟩,
     ⟨(blockIndex 69), (blockIndex 300), mark69, mark300, template180, [
       (EN.Certificate.SharedKeys.v35817, maskMove394), (EN.Certificate.SharedKeys.v36513,
       maskMove770)]⟩,
     ⟨(blockIndex 69), (blockIndex 302), mark69, mark302, template180, [
       (EN.Certificate.SharedKeys.v35820, maskMove394), (EN.Certificate.SharedKeys.v36496,
       maskMove770)]⟩,
     ⟨(blockIndex 69), (blockIndex 303), mark69, mark303, template180, [
       (EN.Certificate.SharedKeys.v35823, maskMove394), (EN.Certificate.SharedKeys.v36507,
       maskMove770)]⟩,
     ⟨(blockIndex 69), (blockIndex 305), mark69, mark305, template181, [
       (EN.Certificate.SharedKeys.v35834, maskMove398), (EN.Certificate.SharedKeys.v36535,
       maskMove774)]⟩,
     ⟨(blockIndex 69), (blockIndex 306), mark69, mark306, template181, [
       (EN.Certificate.SharedKeys.v35840, maskMove398), (EN.Certificate.SharedKeys.v36544,
       maskMove774)]⟩,
     ⟨(blockIndex 69), (blockIndex 307), mark69, mark307, template181, [
       (EN.Certificate.SharedKeys.v35851, maskMove398), (EN.Certificate.SharedKeys.v36562,
       maskMove774)]⟩,
     ⟨(blockIndex 69), (blockIndex 309), mark69, mark309, template181, [
       (EN.Certificate.SharedKeys.v35834, maskMove400), (EN.Certificate.SharedKeys.v36525,
       maskMove774)]⟩,
     ⟨(blockIndex 69), (blockIndex 310), mark69, mark310, template181, [
       (EN.Certificate.SharedKeys.v35856, maskMove398), (EN.Certificate.SharedKeys.v36582,
       maskMove774)]⟩,
     ⟨(blockIndex 69), (blockIndex 311), mark69, mark311, template181, [
       (EN.Certificate.SharedKeys.v35861, maskMove398), (EN.Certificate.SharedKeys.v36585,
       maskMove774)]⟩,
     ⟨(blockIndex 69), (blockIndex 313), mark69, mark313, template181, [
       (EN.Certificate.SharedKeys.v35856, maskMove400), (EN.Certificate.SharedKeys.v36568,
       maskMove774)]⟩,
     ⟨(blockIndex 69), (blockIndex 314), mark69, mark314, template181, [
       (EN.Certificate.SharedKeys.v35861, maskMove400), (EN.Certificate.SharedKeys.v36579,
       maskMove774)]⟩,
     ⟨(blockIndex 69), (blockIndex 316), mark69, mark316, template182, [
       (EN.Certificate.SharedKeys.v36042, maskMove407), (EN.Certificate.SharedKeys.v36597,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 317), mark69, mark317, template182, [
       (EN.Certificate.SharedKeys.v36051, maskMove407), (EN.Certificate.SharedKeys.v36606,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 318), mark69, mark318, template182, [
       (EN.Certificate.SharedKeys.v36069, maskMove407), (EN.Certificate.SharedKeys.v36621,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 320), mark69, mark320, template182, [
       (EN.Certificate.SharedKeys.v36080, maskMove407), (EN.Certificate.SharedKeys.v36624,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 321), mark69, mark321, template182, [
       (EN.Certificate.SharedKeys.v36086, maskMove407), (EN.Certificate.SharedKeys.v36627,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 323), mark69, mark323, template182, [
       (EN.Certificate.SharedKeys.v36075, maskMove407), (EN.Certificate.SharedKeys.v36597,
       maskMove787)]⟩,
     ⟨(blockIndex 69), (blockIndex 324), mark69, mark324, template182, [
       (EN.Certificate.SharedKeys.v36089, maskMove407), (EN.Certificate.SharedKeys.v36606,
       maskMove787)]⟩,
     ⟨(blockIndex 69), (blockIndex 325), mark69, mark325, template182, [
       (EN.Certificate.SharedKeys.v36092, maskMove407), (EN.Certificate.SharedKeys.v36621,
       maskMove787)]⟩,
     ⟨(blockIndex 69), (blockIndex 327), mark69, mark327, template183, [
       (EN.Certificate.SharedKeys.v36104, maskMove414), (EN.Certificate.SharedKeys.v36647,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 328), mark69, mark328, template183, [
       (EN.Certificate.SharedKeys.v36111, maskMove414), (EN.Certificate.SharedKeys.v36656,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 329), mark69, mark329, template183, [
       (EN.Certificate.SharedKeys.v36124, maskMove414), (EN.Certificate.SharedKeys.v36671,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 331), mark69, mark331, template183, [
       (EN.Certificate.SharedKeys.v36104, maskMove416), (EN.Certificate.SharedKeys.v36636,
       maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 332), mark69, mark332, template183, [
       (EN.Certificate.SharedKeys.v36133, maskMove414), (EN.Certificate.SharedKeys.v36674,
       maskMove792)]⟩] (by checked_rfl)

end Representatives3904

namespace Representatives3936


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 333), mark69, mark333, template183, [
      (EN.Certificate.SharedKeys.v36138, maskMove414), (EN.Certificate.SharedKeys.v36677,
      maskMove792)]⟩,
     ⟨(blockIndex 69), (blockIndex 335), mark69, mark335, template183, [
       (EN.Certificate.SharedKeys.v36128, maskMove414), (EN.Certificate.SharedKeys.v36647,
       maskMove794)]⟩,
     ⟨(blockIndex 69), (blockIndex 336), mark69, mark336, template183, [
       (EN.Certificate.SharedKeys.v36133, maskMove416), (EN.Certificate.SharedKeys.v36656,
       maskMove794)]⟩,
     ⟨(blockIndex 69), (blockIndex 337), mark69, mark337, template183, [
       (EN.Certificate.SharedKeys.v36138, maskMove416), (EN.Certificate.SharedKeys.v36671,
       maskMove794)]⟩,
     ⟨(blockIndex 79), (blockIndex 79), mark79, mark79, template191, [
       (EN.Certificate.SharedKeys.v20779, maskMove184), (EN.Certificate.SharedKeys.v24113,
       maskMove550)]⟩,
     ⟨(blockIndex 79), (blockIndex 80), mark79, mark80, template191, [
       (EN.Certificate.SharedKeys.v20780, maskMove184), (EN.Certificate.SharedKeys.v24114,
       maskMove550)]⟩,
     ⟨(blockIndex 79), (blockIndex 81), mark79, mark81, template191, [
       (EN.Certificate.SharedKeys.v20782, maskMove184), (EN.Certificate.SharedKeys.v24115,
       maskMove550)]⟩,
     ⟨(blockIndex 79), (blockIndex 83), mark79, mark83, template191, [
       (EN.Certificate.SharedKeys.v20781, maskMove185), (EN.Certificate.SharedKeys.v24114,
       maskMove553)]⟩,
     ⟨(blockIndex 79), (blockIndex 88), mark79, mark88, template191, [
       (EN.Certificate.SharedKeys.v20783, maskMove185), (EN.Certificate.SharedKeys.v24116,
       maskMove551)]⟩,
     ⟨(blockIndex 79), (blockIndex 122), mark79, mark122, template192, [
       (EN.Certificate.SharedKeys.v25601, maskMove221), (EN.Certificate.SharedKeys.v30266,
       maskMove584)]⟩,
     ⟨(blockIndex 79), (blockIndex 123), mark79, mark123, template192, [
       (EN.Certificate.SharedKeys.v25602, maskMove219), (EN.Certificate.SharedKeys.v30268,
       maskMove583)]⟩,
     ⟨(blockIndex 79), (blockIndex 124), mark79, mark124, template192, [
       (EN.Certificate.SharedKeys.v25602, maskMove221), (EN.Certificate.SharedKeys.v30268,
       maskMove584)]⟩,
     ⟨(blockIndex 79), (blockIndex 125), mark79, mark125, template192, [
       (EN.Certificate.SharedKeys.v25603, maskMove221), (EN.Certificate.SharedKeys.v30269,
       maskMove584)]⟩,
     ⟨(blockIndex 79), (blockIndex 126), mark79, mark126, template192, [
       (EN.Certificate.SharedKeys.v25602, maskMove222), (EN.Certificate.SharedKeys.v30267,
       maskMove583)]⟩,
     ⟨(blockIndex 79), (blockIndex 131), mark79, mark131, template192, [
       (EN.Certificate.SharedKeys.v25604, maskMove221), (EN.Certificate.SharedKeys.v30271,
       maskMove583)]⟩,
     ⟨(blockIndex 79), (blockIndex 132), mark79, mark132, template193, [
       (EN.Certificate.SharedKeys.v29942, maskMove251), (EN.Certificate.SharedKeys.v34422,
       maskMove616)]⟩,
     ⟨(blockIndex 79), (blockIndex 133), mark79, mark133, template193, [
       (EN.Certificate.SharedKeys.v29943, maskMove251), (EN.Certificate.SharedKeys.v34423,
       maskMove616)]⟩,
     ⟨(blockIndex 79), (blockIndex 134), mark79, mark134, template193, [
       (EN.Certificate.SharedKeys.v29944, maskMove251), (EN.Certificate.SharedKeys.v34424,
       maskMove616)]⟩,
     ⟨(blockIndex 79), (blockIndex 135), mark79, mark135, template193, [
       (EN.Certificate.SharedKeys.v29946, maskMove251), (EN.Certificate.SharedKeys.v34425,
       maskMove616)]⟩,
     ⟨(blockIndex 79), (blockIndex 139), mark79, mark139, template193, [
       (EN.Certificate.SharedKeys.v29947, maskMove251), (EN.Certificate.SharedKeys.v34426,
       maskMove616)]⟩,
     ⟨(blockIndex 79), (blockIndex 140), mark79, mark140, template193, [
       (EN.Certificate.SharedKeys.v29949, maskMove251), (EN.Certificate.SharedKeys.v34427,
       maskMove616)]⟩,
     ⟨(blockIndex 79), (blockIndex 141), mark79, mark141, template194, [
       (EN.Certificate.SharedKeys.v30145, maskMove253), (EN.Certificate.SharedKeys.v34521,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 142), mark79, mark142, template194, [
       (EN.Certificate.SharedKeys.v30146, maskMove253), (EN.Certificate.SharedKeys.v34523,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 143), mark79, mark143, template194, [
       (EN.Certificate.SharedKeys.v30148, maskMove253), (EN.Certificate.SharedKeys.v34524,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 144), mark79, mark144, template194, [
       (EN.Certificate.SharedKeys.v30150, maskMove253), (EN.Certificate.SharedKeys.v34525,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 145), mark79, mark145, template194, [
       (EN.Certificate.SharedKeys.v30147, maskMove253), (EN.Certificate.SharedKeys.v34522,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 146), mark79, mark146, template194, [
       (EN.Certificate.SharedKeys.v30151, maskMove253), (EN.Certificate.SharedKeys.v34526,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 147), mark79, mark147, template194, [
       (EN.Certificate.SharedKeys.v30152, maskMove253), (EN.Certificate.SharedKeys.v34527,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 148), mark79, mark148, template194, [
       (EN.Certificate.SharedKeys.v30154, maskMove253), (EN.Certificate.SharedKeys.v34528,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 149), mark79, mark149, template194, [
       (EN.Certificate.SharedKeys.v30155, maskMove253), (EN.Certificate.SharedKeys.v34529,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 150), mark79, mark150, template194, [
       (EN.Certificate.SharedKeys.v30157, maskMove253), (EN.Certificate.SharedKeys.v34530,
       maskMove619)]⟩,
     ⟨(blockIndex 79), (blockIndex 161), mark79, mark161, template195, [
       (EN.Certificate.SharedKeys.v30266, maskMove260), (EN.Certificate.SharedKeys.v34635,
       maskMove628)]⟩] (by checked_rfl)

end Representatives3936

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives3968


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 162), mark79, mark162, template195, [
      (EN.Certificate.SharedKeys.v30267, maskMove260), (EN.Certificate.SharedKeys.v34637,
      maskMove628)]⟩,
     ⟨(blockIndex 79), (blockIndex 163), mark79, mark163, template195, [
       (EN.Certificate.SharedKeys.v30268, maskMove260), (EN.Certificate.SharedKeys.v34638,
       maskMove628)]⟩,
     ⟨(blockIndex 79), (blockIndex 164), mark79, mark164, template195, [
       (EN.Certificate.SharedKeys.v30269, maskMove260), (EN.Certificate.SharedKeys.v34639,
       maskMove628)]⟩,
     ⟨(blockIndex 79), (blockIndex 165), mark79, mark165, template195, [
       (EN.Certificate.SharedKeys.v30267, maskMove261), (EN.Certificate.SharedKeys.v34636,
       maskMove628)]⟩,
     ⟨(blockIndex 79), (blockIndex 170), mark79, mark170, template195, [
       (EN.Certificate.SharedKeys.v30270, maskMove260), (EN.Certificate.SharedKeys.v34640,
       maskMove628)]⟩,
     ⟨(blockIndex 79), (blockIndex 171), mark79, mark171, template195, [
       (EN.Certificate.SharedKeys.v30271, maskMove261), (EN.Certificate.SharedKeys.v34641,
       maskMove628)]⟩,
     ⟨(blockIndex 79), (blockIndex 255), mark79, mark255, template196, [
       (EN.Certificate.SharedKeys.v35474, maskMove355), (EN.Certificate.SharedKeys.v36416,
       maskMove717)]⟩,
     ⟨(blockIndex 79), (blockIndex 256), mark79, mark256, template196, [
       (EN.Certificate.SharedKeys.v35475, maskMove355), (EN.Certificate.SharedKeys.v36418,
       maskMove717)]⟩,
     ⟨(blockIndex 79), (blockIndex 257), mark79, mark257, template196, [
       (EN.Certificate.SharedKeys.v35476, maskMove355), (EN.Certificate.SharedKeys.v36419,
       maskMove717)]⟩,
     ⟨(blockIndex 79), (blockIndex 262), mark79, mark262, template196, [
       (EN.Certificate.SharedKeys.v35477, maskMove355), (EN.Certificate.SharedKeys.v36421,
       maskMove717)]⟩,
     ⟨(blockIndex 79), (blockIndex 264), mark79, mark264, template197, [
       (EN.Certificate.SharedKeys.v35535, maskMove358), (EN.Certificate.SharedKeys.v36515,
       maskMove719)]⟩,
     ⟨(blockIndex 79), (blockIndex 265), mark79, mark265, template197, [
       (EN.Certificate.SharedKeys.v35537, maskMove358), (EN.Certificate.SharedKeys.v36518,
       maskMove719)]⟩,
     ⟨(blockIndex 79), (blockIndex 266), mark79, mark266, template197, [
       (EN.Certificate.SharedKeys.v35538, maskMove358), (EN.Certificate.SharedKeys.v36519,
       maskMove719)]⟩,
     ⟨(blockIndex 79), (blockIndex 268), mark79, mark268, template197, [
       (EN.Certificate.SharedKeys.v35536, maskMove358), (EN.Certificate.SharedKeys.v36516,
       maskMove719)]⟩,
     ⟨(blockIndex 79), (blockIndex 269), mark79, mark269, template197, [
       (EN.Certificate.SharedKeys.v35539, maskMove358), (EN.Certificate.SharedKeys.v36521,
       maskMove719)]⟩,
     ⟨(blockIndex 79), (blockIndex 270), mark79, mark270, template197, [
       (EN.Certificate.SharedKeys.v35540, maskMove358), (EN.Certificate.SharedKeys.v36522,
       maskMove719)]⟩,
     ⟨(blockIndex 79), (blockIndex 272), mark79, mark272, template197, [
       (EN.Certificate.SharedKeys.v35541, maskMove358), (EN.Certificate.SharedKeys.v36524,
       maskMove719)]⟩,
     ⟨(blockIndex 79), (blockIndex 284), mark79, mark284, template198, [
       (EN.Certificate.SharedKeys.v35607, maskMove371), (EN.Certificate.SharedKeys.v36629,
       maskMove732)]⟩,
     ⟨(blockIndex 79), (blockIndex 285), mark79, mark285, template198, [
       (EN.Certificate.SharedKeys.v35609, maskMove371), (EN.Certificate.SharedKeys.v36632,
       maskMove732)]⟩,
     ⟨(blockIndex 79), (blockIndex 286), mark79, mark286, template198, [
       (EN.Certificate.SharedKeys.v35610, maskMove371), (EN.Certificate.SharedKeys.v36633,
       maskMove732)]⟩,
     ⟨(blockIndex 79), (blockIndex 288), mark79, mark288, template198, [
       (EN.Certificate.SharedKeys.v35608, maskMove371), (EN.Certificate.SharedKeys.v36630,
       maskMove732)]⟩,
     ⟨(blockIndex 79), (blockIndex 293), mark79, mark293, template198, [
       (EN.Certificate.SharedKeys.v35611, maskMove371), (EN.Certificate.SharedKeys.v36635,
       maskMove732)]⟩,
     ⟨(blockIndex 79), (blockIndex 295), mark79, mark295, template199, [
       (EN.Certificate.SharedKeys.v36416, maskMove401), (EN.Certificate.SharedKeys.v36692,
       maskMove776)]⟩,
     ⟨(blockIndex 79), (blockIndex 296), mark79, mark296, template199, [
       (EN.Certificate.SharedKeys.v36417, maskMove401), (EN.Certificate.SharedKeys.v36693,
       maskMove776)]⟩,
     ⟨(blockIndex 79), (blockIndex 297), mark79, mark297, template199, [
       (EN.Certificate.SharedKeys.v36419, maskMove401), (EN.Certificate.SharedKeys.v36694,
       maskMove776)]⟩,
     ⟨(blockIndex 79), (blockIndex 302), mark79, mark302, template199, [
       (EN.Certificate.SharedKeys.v36420, maskMove401), (EN.Certificate.SharedKeys.v36695,
       maskMove776)]⟩,
     ⟨(blockIndex 79), (blockIndex 303), mark79, mark303, template199, [
       (EN.Certificate.SharedKeys.v36421, maskMove401), (EN.Certificate.SharedKeys.v36696,
       maskMove776)]⟩,
     ⟨(blockIndex 79), (blockIndex 305), mark79, mark305, template200, [
       (EN.Certificate.SharedKeys.v36515, maskMove403), (EN.Certificate.SharedKeys.v36724,
       maskMove779)]⟩,
     ⟨(blockIndex 79), (blockIndex 306), mark79, mark306, template200, [
       (EN.Certificate.SharedKeys.v36517, maskMove403), (EN.Certificate.SharedKeys.v36726,
       maskMove779)]⟩,
     ⟨(blockIndex 79), (blockIndex 307), mark79, mark307, template200, [
       (EN.Certificate.SharedKeys.v36519, maskMove403), (EN.Certificate.SharedKeys.v36727,
       maskMove779)]⟩,
     ⟨(blockIndex 79), (blockIndex 309), mark79, mark309, template200, [
       (EN.Certificate.SharedKeys.v36516, maskMove403), (EN.Certificate.SharedKeys.v36725,
       maskMove779)]⟩,
     ⟨(blockIndex 79), (blockIndex 310), mark79, mark310, template200, [
       (EN.Certificate.SharedKeys.v36520, maskMove403), (EN.Certificate.SharedKeys.v36728,
       maskMove779)]⟩] (by checked_rfl)

end Representatives3968

namespace Representatives4000


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 79), (blockIndex 311), mark79, mark311, template200, [
      (EN.Certificate.SharedKeys.v36522, maskMove403), (EN.Certificate.SharedKeys.v36729,
      maskMove779)]⟩,
     ⟨(blockIndex 79), (blockIndex 313), mark79, mark313, template200, [
       (EN.Certificate.SharedKeys.v36523, maskMove403), (EN.Certificate.SharedKeys.v36730,
       maskMove779)]⟩,
     ⟨(blockIndex 79), (blockIndex 314), mark79, mark314, template200, [
       (EN.Certificate.SharedKeys.v36524, maskMove403), (EN.Certificate.SharedKeys.v36731,
       maskMove779)]⟩,
     ⟨(blockIndex 79), (blockIndex 327), mark79, mark327, template201, [
       (EN.Certificate.SharedKeys.v36629, maskMove419), (EN.Certificate.SharedKeys.v36759,
       maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 328), mark79, mark328, template201, [
       (EN.Certificate.SharedKeys.v36631, maskMove419), (EN.Certificate.SharedKeys.v36761,
       maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 329), mark79, mark329, template201, [
       (EN.Certificate.SharedKeys.v36633, maskMove419), (EN.Certificate.SharedKeys.v36762,
       maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 331), mark79, mark331, template201, [
       (EN.Certificate.SharedKeys.v36630, maskMove419), (EN.Certificate.SharedKeys.v36760,
       maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 336), mark79, mark336, template201, [
       (EN.Certificate.SharedKeys.v36634, maskMove419), (EN.Certificate.SharedKeys.v36763,
       maskMove801)]⟩,
     ⟨(blockIndex 79), (blockIndex 337), mark79, mark337, template201, [
       (EN.Certificate.SharedKeys.v36635, maskMove419), (EN.Certificate.SharedKeys.v36764,
       maskMove801)]⟩,
     ⟨(blockIndex 80), (blockIndex 80), mark80, mark80, template191, [
       (EN.Certificate.SharedKeys.v20784, maskMove184), (EN.Certificate.SharedKeys.v24117,
       maskMove550)]⟩,
     ⟨(blockIndex 80), (blockIndex 81), mark80, mark81, template191, [
       (EN.Certificate.SharedKeys.v20786, maskMove184), (EN.Certificate.SharedKeys.v24119,
       maskMove550)]⟩,
     ⟨(blockIndex 80), (blockIndex 83), mark80, mark83, template191, [
       (EN.Certificate.SharedKeys.v20785, maskMove185), (EN.Certificate.SharedKeys.v24118,
       maskMove551)]⟩,
     ⟨(blockIndex 80), (blockIndex 84), mark80, mark84, template191, [
       (EN.Certificate.SharedKeys.v20787, maskMove184), (EN.Certificate.SharedKeys.v24120,
       maskMove550)]⟩,
     ⟨(blockIndex 80), (blockIndex 85), mark80, mark85, template191, [
       (EN.Certificate.SharedKeys.v20789, maskMove184), (EN.Certificate.SharedKeys.v24122,
       maskMove550)]⟩,
     ⟨(blockIndex 80), (blockIndex 87), mark80, mark87, template191, [
       (EN.Certificate.SharedKeys.v20788, maskMove185), (EN.Certificate.SharedKeys.v24121,
       maskMove551)]⟩,
     ⟨(blockIndex 80), (blockIndex 88), mark80, mark88, template191, [
       (EN.Certificate.SharedKeys.v20790, maskMove185), (EN.Certificate.SharedKeys.v24123,
       maskMove551)]⟩,
     ⟨(blockIndex 80), (blockIndex 123), mark80, mark123, template192, [
       (EN.Certificate.SharedKeys.v25605, maskMove219), (EN.Certificate.SharedKeys.v30285,
       maskMove583)]⟩,
     ⟨(blockIndex 80), (blockIndex 124), mark80, mark124, template192, [
       (EN.Certificate.SharedKeys.v25606, maskMove221), (EN.Certificate.SharedKeys.v30286,
       maskMove584)]⟩,
     ⟨(blockIndex 80), (blockIndex 125), mark80, mark125, template192, [
       (EN.Certificate.SharedKeys.v25608, maskMove219), (EN.Certificate.SharedKeys.v30287,
       maskMove583)]⟩,
     ⟨(blockIndex 80), (blockIndex 126), mark80, mark126, template192, [
       (EN.Certificate.SharedKeys.v25606, maskMove220), (EN.Certificate.SharedKeys.v30274,
       maskMove583)]⟩,
     ⟨(blockIndex 80), (blockIndex 127), mark80, mark127, template192, [
       (EN.Certificate.SharedKeys.v25609, maskMove219), (EN.Certificate.SharedKeys.v30288,
       maskMove583)]⟩,
     ⟨(blockIndex 80), (blockIndex 128), mark80, mark128, template192, [
       (EN.Certificate.SharedKeys.v25610, maskMove219), (EN.Certificate.SharedKeys.v30289,
       maskMove583)]⟩,
     ⟨(blockIndex 80), (blockIndex 129), mark80, mark129, template192, [
       (EN.Certificate.SharedKeys.v25612, maskMove219), (EN.Certificate.SharedKeys.v30290,
       maskMove583)]⟩,
     ⟨(blockIndex 80), (blockIndex 130), mark80, mark130, template192, [
       (EN.Certificate.SharedKeys.v25610, maskMove220), (EN.Certificate.SharedKeys.v30279,
       maskMove585)]⟩,
     ⟨(blockIndex 80), (blockIndex 131), mark80, mark131, template192, [
       (EN.Certificate.SharedKeys.v25614, maskMove219), (EN.Certificate.SharedKeys.v30292,
       maskMove583)]⟩,
     ⟨(blockIndex 80), (blockIndex 132), mark80, mark132, template193, [
       (EN.Certificate.SharedKeys.v29943, maskMove251), (EN.Certificate.SharedKeys.v34423,
       maskMove616)]⟩,
     ⟨(blockIndex 80), (blockIndex 133), mark80, mark133, template193, [
       (EN.Certificate.SharedKeys.v29950, maskMove251), (EN.Certificate.SharedKeys.v34429,
       maskMove616)]⟩,
     ⟨(blockIndex 80), (blockIndex 134), mark80, mark134, template193, [
       (EN.Certificate.SharedKeys.v29951, maskMove251), (EN.Certificate.SharedKeys.v34431,
       maskMove616)]⟩,
     ⟨(blockIndex 80), (blockIndex 135), mark80, mark135, template193, [
       (EN.Certificate.SharedKeys.v29953, maskMove251), (EN.Certificate.SharedKeys.v34432,
       maskMove616)]⟩,
     ⟨(blockIndex 80), (blockIndex 136), mark80, mark136, template193, [
       (EN.Certificate.SharedKeys.v29954, maskMove251), (EN.Certificate.SharedKeys.v34433,
       maskMove616)]⟩,
     ⟨(blockIndex 80), (blockIndex 137), mark80, mark137, template193, [
       (EN.Certificate.SharedKeys.v29955, maskMove251), (EN.Certificate.SharedKeys.v34435,
       maskMove616)]⟩,
     ⟨(blockIndex 80), (blockIndex 138), mark80, mark138, template193, [
       (EN.Certificate.SharedKeys.v29957, maskMove251), (EN.Certificate.SharedKeys.v34436,
       maskMove616)]⟩] (by checked_rfl)

end Representatives4000

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4032


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 139), mark80, mark139, template193, [
      (EN.Certificate.SharedKeys.v29958, maskMove251), (EN.Certificate.SharedKeys.v34437,
      maskMove616)]⟩,
     ⟨(blockIndex 80), (blockIndex 140), mark80, mark140, template193, [
       (EN.Certificate.SharedKeys.v29960, maskMove251), (EN.Certificate.SharedKeys.v34439,
       maskMove616)]⟩,
     ⟨(blockIndex 80), (blockIndex 141), mark80, mark141, template194, [
       (EN.Certificate.SharedKeys.v30146, maskMove253), (EN.Certificate.SharedKeys.v34523,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 142), mark80, mark142, template194, [
       (EN.Certificate.SharedKeys.v30158, maskMove253), (EN.Certificate.SharedKeys.v34542,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 143), mark80, mark143, template194, [
       (EN.Certificate.SharedKeys.v30160, maskMove253), (EN.Certificate.SharedKeys.v34544,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 144), mark80, mark144, template194, [
       (EN.Certificate.SharedKeys.v30162, maskMove253), (EN.Certificate.SharedKeys.v34545,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 145), mark80, mark145, template194, [
       (EN.Certificate.SharedKeys.v30159, maskMove253), (EN.Certificate.SharedKeys.v34533,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 146), mark80, mark146, template194, [
       (EN.Certificate.SharedKeys.v30163, maskMove253), (EN.Certificate.SharedKeys.v34546,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 147), mark80, mark147, template194, [
       (EN.Certificate.SharedKeys.v30164, maskMove253), (EN.Certificate.SharedKeys.v34548,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 148), mark80, mark148, template194, [
       (EN.Certificate.SharedKeys.v30166, maskMove253), (EN.Certificate.SharedKeys.v34549,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 149), mark80, mark149, template194, [
       (EN.Certificate.SharedKeys.v30167, maskMove253), (EN.Certificate.SharedKeys.v34550,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 150), mark80, mark150, template194, [
       (EN.Certificate.SharedKeys.v30169, maskMove253), (EN.Certificate.SharedKeys.v34552,
       maskMove619)]⟩,
     ⟨(blockIndex 80), (blockIndex 151), mark80, mark151, template202, [
       (EN.Certificate.SharedKeys.v30151, maskMove259), (EN.Certificate.SharedKeys.v34526,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 152), mark80, mark152, template202, [
       (EN.Certificate.SharedKeys.v30208, maskMove259), (EN.Certificate.SharedKeys.v34569,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 153), mark80, mark153, template202, [
       (EN.Certificate.SharedKeys.v30209, maskMove259), (EN.Certificate.SharedKeys.v34571,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 154), mark80, mark154, template202, [
       (EN.Certificate.SharedKeys.v30211, maskMove259), (EN.Certificate.SharedKeys.v34572,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 155), mark80, mark155, template202, [
       (EN.Certificate.SharedKeys.v30163, maskMove259), (EN.Certificate.SharedKeys.v34546,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 156), mark80, mark156, template202, [
       (EN.Certificate.SharedKeys.v30184, maskMove259), (EN.Certificate.SharedKeys.v34556,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 157), mark80, mark157, template202, [
       (EN.Certificate.SharedKeys.v30201, maskMove259), (EN.Certificate.SharedKeys.v34563,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 158), mark80, mark158, template202, [
       (EN.Certificate.SharedKeys.v30174, maskMove259), (EN.Certificate.SharedKeys.v34536,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 159), mark80, mark159, template202, [
       (EN.Certificate.SharedKeys.v30212, maskMove259), (EN.Certificate.SharedKeys.v34573,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 160), mark80, mark160, template202, [
       (EN.Certificate.SharedKeys.v30214, maskMove259), (EN.Certificate.SharedKeys.v34575,
       maskMove626)]⟩,
     ⟨(blockIndex 80), (blockIndex 161), mark80, mark161, template195, [
       (EN.Certificate.SharedKeys.v30267, maskMove260), (EN.Certificate.SharedKeys.v34637,
       maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 162), mark80, mark162, template195, [
       (EN.Certificate.SharedKeys.v30272, maskMove260), (EN.Certificate.SharedKeys.v34654,
       maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 163), mark80, mark163, template195, [
       (EN.Certificate.SharedKeys.v30274, maskMove260), (EN.Certificate.SharedKeys.v34656,
       maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 164), mark80, mark164, template195, [
       (EN.Certificate.SharedKeys.v30276, maskMove260), (EN.Certificate.SharedKeys.v34657,
       maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 165), mark80, mark165, template195, [
       (EN.Certificate.SharedKeys.v30273, maskMove260), (EN.Certificate.SharedKeys.v34644,
       maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 166), mark80, mark166, template195, [
       (EN.Certificate.SharedKeys.v30277, maskMove260), (EN.Certificate.SharedKeys.v34658,
       maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 167), mark80, mark167, template195, [
       (EN.Certificate.SharedKeys.v30279, maskMove260), (EN.Certificate.SharedKeys.v34660,
       maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 168), mark80, mark168, template195, [
       (EN.Certificate.SharedKeys.v30281, maskMove260), (EN.Certificate.SharedKeys.v34661,
       maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 169), mark80, mark169, template195, [
       (EN.Certificate.SharedKeys.v30278, maskMove260), (EN.Certificate.SharedKeys.v34648,
       maskMove630)]⟩,
     ⟨(blockIndex 80), (blockIndex 170), mark80, mark170, template195, [
       (EN.Certificate.SharedKeys.v30282, maskMove260), (EN.Certificate.SharedKeys.v34662,
       maskMove628)]⟩] (by checked_rfl)

end Representatives4032

namespace Representatives4064


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 171), mark80, mark171, template195, [
      (EN.Certificate.SharedKeys.v30284, maskMove260), (EN.Certificate.SharedKeys.v34664,
      maskMove628)]⟩,
     ⟨(blockIndex 80), (blockIndex 255), mark80, mark255, template196, [
       (EN.Certificate.SharedKeys.v35475, maskMove355), (EN.Certificate.SharedKeys.v36418,
       maskMove717)]⟩,
     ⟨(blockIndex 80), (blockIndex 256), mark80, mark256, template196, [
       (EN.Certificate.SharedKeys.v35479, maskMove355), (EN.Certificate.SharedKeys.v36432,
       maskMove717)]⟩,
     ⟨(blockIndex 80), (blockIndex 257), mark80, mark257, template196, [
       (EN.Certificate.SharedKeys.v35481, maskMove355), (EN.Certificate.SharedKeys.v36433,
       maskMove717)]⟩,
     ⟨(blockIndex 80), (blockIndex 259), mark80, mark259, template196, [
       (EN.Certificate.SharedKeys.v35482, maskMove355), (EN.Certificate.SharedKeys.v36434,
       maskMove717)]⟩,
     ⟨(blockIndex 80), (blockIndex 260), mark80, mark260, template196, [
       (EN.Certificate.SharedKeys.v35484, maskMove355), (EN.Certificate.SharedKeys.v36435,
       maskMove717)]⟩,
     ⟨(blockIndex 80), (blockIndex 262), mark80, mark262, template196, [
       (EN.Certificate.SharedKeys.v35485, maskMove355), (EN.Certificate.SharedKeys.v36437,
       maskMove717)]⟩,
     ⟨(blockIndex 80), (blockIndex 264), mark80, mark264, template197, [
       (EN.Certificate.SharedKeys.v35537, maskMove358), (EN.Certificate.SharedKeys.v36518,
       maskMove719)]⟩,
     ⟨(blockIndex 80), (blockIndex 265), mark80, mark265, template197, [
       (EN.Certificate.SharedKeys.v35550, maskMove358), (EN.Certificate.SharedKeys.v36545,
       maskMove719)]⟩,
     ⟨(blockIndex 80), (blockIndex 266), mark80, mark266, template197, [
       (EN.Certificate.SharedKeys.v35552, maskMove358), (EN.Certificate.SharedKeys.v36546,
       maskMove719)]⟩,
     ⟨(blockIndex 80), (blockIndex 268), mark80, mark268, template197, [
       (EN.Certificate.SharedKeys.v35544, maskMove358), (EN.Certificate.SharedKeys.v36528,
       maskMove719)]⟩,
     ⟨(blockIndex 80), (blockIndex 269), mark80, mark269, template197, [
       (EN.Certificate.SharedKeys.v35553, maskMove358), (EN.Certificate.SharedKeys.v36548,
       maskMove719)]⟩,
     ⟨(blockIndex 80), (blockIndex 270), mark80, mark270, template197, [
       (EN.Certificate.SharedKeys.v35555, maskMove358), (EN.Certificate.SharedKeys.v36549,
       maskMove719)]⟩,
     ⟨(blockIndex 80), (blockIndex 272), mark80, mark272, template197, [
       (EN.Certificate.SharedKeys.v35556, maskMove358), (EN.Certificate.SharedKeys.v36551,
       maskMove719)]⟩,
     ⟨(blockIndex 80), (blockIndex 274), mark80, mark274, template203, [
       (EN.Certificate.SharedKeys.v35539, maskMove368), (EN.Certificate.SharedKeys.v36521,
       maskMove730)]⟩,
     ⟨(blockIndex 80), (blockIndex 275), mark80, mark275, template203, [
       (EN.Certificate.SharedKeys.v35566, maskMove368), (EN.Certificate.SharedKeys.v36569,
       maskMove730)]⟩,
     ⟨(blockIndex 80), (blockIndex 276), mark80, mark276, template203, [
       (EN.Certificate.SharedKeys.v35568, maskMove368), (EN.Certificate.SharedKeys.v36570,
       maskMove730)]⟩,
     ⟨(blockIndex 80), (blockIndex 278), mark80, mark278, template203, [
       (EN.Certificate.SharedKeys.v35553, maskMove368), (EN.Certificate.SharedKeys.v36548,
       maskMove730)]⟩,
     ⟨(blockIndex 80), (blockIndex 279), mark80, mark279, template203, [
       (EN.Certificate.SharedKeys.v35560, maskMove368), (EN.Certificate.SharedKeys.v36556,
       maskMove730)]⟩,
     ⟨(blockIndex 80), (blockIndex 281), mark80, mark281, template203, [
       (EN.Certificate.SharedKeys.v35546, maskMove368), (EN.Certificate.SharedKeys.v36531,
       maskMove730)]⟩,
     ⟨(blockIndex 80), (blockIndex 282), mark80, mark282, template203, [
       (EN.Certificate.SharedKeys.v35569, maskMove368), (EN.Certificate.SharedKeys.v36572,
       maskMove730)]⟩,
     ⟨(blockIndex 80), (blockIndex 284), mark80, mark284, template198, [
       (EN.Certificate.SharedKeys.v35609, maskMove371), (EN.Certificate.SharedKeys.v36632,
       maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 285), mark80, mark285, template198, [
       (EN.Certificate.SharedKeys.v35621, maskMove371), (EN.Certificate.SharedKeys.v36657,
       maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 286), mark80, mark286, template198, [
       (EN.Certificate.SharedKeys.v35623, maskMove371), (EN.Certificate.SharedKeys.v36658,
       maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 288), mark80, mark288, template198, [
       (EN.Certificate.SharedKeys.v35614, maskMove371), (EN.Certificate.SharedKeys.v36639,
       maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 289), mark80, mark289, template198, [
       (EN.Certificate.SharedKeys.v35624, maskMove371), (EN.Certificate.SharedKeys.v36659,
       maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 290), mark80, mark290, template198, [
       (EN.Certificate.SharedKeys.v35626, maskMove371), (EN.Certificate.SharedKeys.v36660,
       maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 292), mark80, mark292, template198, [
       (EN.Certificate.SharedKeys.v35617, maskMove373), (EN.Certificate.SharedKeys.v36643,
       maskMove733)]⟩,
     ⟨(blockIndex 80), (blockIndex 293), mark80, mark293, template198, [
       (EN.Certificate.SharedKeys.v35627, maskMove371), (EN.Certificate.SharedKeys.v36662,
       maskMove732)]⟩,
     ⟨(blockIndex 80), (blockIndex 295), mark80, mark295, template199, [
       (EN.Certificate.SharedKeys.v36417, maskMove401), (EN.Certificate.SharedKeys.v36693,
       maskMove776)]⟩,
     ⟨(blockIndex 80), (blockIndex 296), mark80, mark296, template199, [
       (EN.Certificate.SharedKeys.v36423, maskMove401), (EN.Certificate.SharedKeys.v36698,
       maskMove776)]⟩,
     ⟨(blockIndex 80), (blockIndex 297), mark80, mark297, template199, [
       (EN.Certificate.SharedKeys.v36425, maskMove401), (EN.Certificate.SharedKeys.v36700,
       maskMove776)]⟩] (by checked_rfl)

end Representatives4064

end EN.Certificate.ReplayFlagActions.Block334
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock334.B0008 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4096


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 80), (blockIndex 299), mark80, mark299, template199, [
      (EN.Certificate.SharedKeys.v36426, maskMove401), (EN.Certificate.SharedKeys.v36701,
      maskMove776)]⟩,
     ⟨(blockIndex 80), (blockIndex 300), mark80, mark300, template199, [
       (EN.Certificate.SharedKeys.v36428, maskMove401), (EN.Certificate.SharedKeys.v36703,
       maskMove776)]⟩,
     ⟨(blockIndex 80), (blockIndex 302), mark80, mark302, template199, [
       (EN.Certificate.SharedKeys.v36429, maskMove401), (EN.Certificate.SharedKeys.v36704,
       maskMove776)]⟩,
     ⟨(blockIndex 80), (blockIndex 303), mark80, mark303, template199, [
       (EN.Certificate.SharedKeys.v36430, maskMove401), (EN.Certificate.SharedKeys.v36706,
       maskMove776)]⟩,
     ⟨(blockIndex 80), (blockIndex 305), mark80, mark305, template200, [
       (EN.Certificate.SharedKeys.v36517, maskMove403), (EN.Certificate.SharedKeys.v36726,
       maskMove779)]⟩,
     ⟨(blockIndex 80), (blockIndex 306), mark80, mark306, template200, [
       (EN.Certificate.SharedKeys.v36536, maskMove403), (EN.Certificate.SharedKeys.v36733,
       maskMove779)]⟩,
     ⟨(blockIndex 80), (blockIndex 307), mark80, mark307, template200, [
       (EN.Certificate.SharedKeys.v36538, maskMove403), (EN.Certificate.SharedKeys.v36735,
       maskMove779)]⟩,
     ⟨(blockIndex 80), (blockIndex 309), mark80, mark309, template200, [
       (EN.Certificate.SharedKeys.v36527, maskMove403), (EN.Certificate.SharedKeys.v36726,
       maskMove781)]⟩,
     ⟨(blockIndex 80), (blockIndex 310), mark80, mark310, template200, [
       (EN.Certificate.SharedKeys.v36539, maskMove403), (EN.Certificate.SharedKeys.v36736,
       maskMove779)]⟩,
     ⟨(blockIndex 80), (blockIndex 311), mark80, mark311, template200, [
       (EN.Certificate.SharedKeys.v36541, maskMove403), (EN.Certificate.SharedKeys.v36738,
       maskMove779)]⟩,
     ⟨(blockIndex 80), (blockIndex 313), mark80, mark313, template200, [
       (EN.Certificate.SharedKeys.v36542, maskMove403), (EN.Certificate.SharedKeys.v36736,
       maskMove781)]⟩,
     ⟨(blockIndex 80), (blockIndex 314), mark80, mark314, template200, [
       (EN.Certificate.SharedKeys.v36543, maskMove403), (EN.Certificate.SharedKeys.v36738,
       maskMove781)]⟩,
     ⟨(blockIndex 80), (blockIndex 316), mark80, mark316, template204, [
       (EN.Certificate.SharedKeys.v36520, maskMove417), (EN.Certificate.SharedKeys.v36728,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 317), mark80, mark317, template204, [
       (EN.Certificate.SharedKeys.v36563, maskMove417), (EN.Certificate.SharedKeys.v36746,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 318), mark80, mark318, template204, [
       (EN.Certificate.SharedKeys.v36565, maskMove417), (EN.Certificate.SharedKeys.v36748,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 320), mark80, mark320, template204, [
       (EN.Certificate.SharedKeys.v36539, maskMove417), (EN.Certificate.SharedKeys.v36736,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 321), mark80, mark321, template204, [
       (EN.Certificate.SharedKeys.v36555, maskMove417), (EN.Certificate.SharedKeys.v36742,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 323), mark80, mark323, template204, [
       (EN.Certificate.SharedKeys.v36530, maskMove417), (EN.Certificate.SharedKeys.v36730,
       maskMove799)]⟩,
     ⟨(blockIndex 80), (blockIndex 324), mark80, mark324, template204, [
       (EN.Certificate.SharedKeys.v36566, maskMove417), (EN.Certificate.SharedKeys.v36749,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 325), mark80, mark325, template204, [
       (EN.Certificate.SharedKeys.v36567, maskMove417), (EN.Certificate.SharedKeys.v36751,
       maskMove796)]⟩,
     ⟨(blockIndex 80), (blockIndex 327), mark80, mark327, template201, [
       (EN.Certificate.SharedKeys.v36631, maskMove419), (EN.Certificate.SharedKeys.v36761,
       maskMove801)]⟩,
     ⟨(blockIndex 80), (blockIndex 328), mark80, mark328, template201, [
       (EN.Certificate.SharedKeys.v36648, maskMove419), (EN.Certificate.SharedKeys.v36766,
       maskMove801)]⟩,
     ⟨(blockIndex 80), (blockIndex 329), mark80, mark329, template201, [
       (EN.Certificate.SharedKeys.v36650, maskMove419), (EN.Certificate.SharedKeys.v36768,
       maskMove801)]⟩,
     ⟨(blockIndex 80), (blockIndex 331), mark80, mark331, template201, [
       (EN.Certificate.SharedKeys.v36638, maskMove419), (EN.Certificate.SharedKeys.v36761,
       maskMove803)]⟩,
     ⟨(blockIndex 80), (blockIndex 332), mark80, mark332, template201, [
       (EN.Certificate.SharedKeys.v36651, maskMove419), (EN.Certificate.SharedKeys.v36769,
       maskMove801)]⟩,
     ⟨(blockIndex 80), (blockIndex 333), mark80, mark333, template201, [
       (EN.Certificate.SharedKeys.v36653, maskMove419), (EN.Certificate.SharedKeys.v36771,
       maskMove801)]⟩,
     ⟨(blockIndex 80), (blockIndex 335), mark80, mark335, template201, [
       (EN.Certificate.SharedKeys.v36642, maskMove420), (EN.Certificate.SharedKeys.v36763,
       maskMove807)]⟩,
     ⟨(blockIndex 80), (blockIndex 336), mark80, mark336, template201, [
       (EN.Certificate.SharedKeys.v36654, maskMove419), (EN.Certificate.SharedKeys.v36769,
       maskMove803)]⟩,
     ⟨(blockIndex 80), (blockIndex 337), mark80, mark337, template201, [
       (EN.Certificate.SharedKeys.v36655, maskMove419), (EN.Certificate.SharedKeys.v36771,
       maskMove803)]⟩,
     ⟨(blockIndex 81), (blockIndex 81), mark81, mark81, template191, [
       (EN.Certificate.SharedKeys.v20799, maskMove184), (EN.Certificate.SharedKeys.v24125,
       maskMove550)]⟩,
     ⟨(blockIndex 81), (blockIndex 82), mark81, mark82, template191, [
       (EN.Certificate.SharedKeys.v20800, maskMove184), (EN.Certificate.SharedKeys.v24126,
       maskMove550)]⟩,
     ⟨(blockIndex 81), (blockIndex 83), mark81, mark83, template191, [
       (EN.Certificate.SharedKeys.v20793, maskMove185), (EN.Certificate.SharedKeys.v24119,
       maskMove553)]⟩] (by checked_rfl)

end Representatives4096

namespace Representatives4128


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 85), mark81, mark85, template191, [
      (EN.Certificate.SharedKeys.v20801, maskMove184), (EN.Certificate.SharedKeys.v24127,
      maskMove550)]⟩,
     ⟨(blockIndex 81), (blockIndex 86), mark81, mark86, template191, [
       (EN.Certificate.SharedKeys.v20802, maskMove184), (EN.Certificate.SharedKeys.v24128,
       maskMove550)]⟩,
     ⟨(blockIndex 81), (blockIndex 87), mark81, mark87, template191, [
       (EN.Certificate.SharedKeys.v20796, maskMove186), (EN.Certificate.SharedKeys.v24122,
       maskMove556)]⟩,
     ⟨(blockIndex 81), (blockIndex 88), mark81, mark88, template191, [
       (EN.Certificate.SharedKeys.v20803, maskMove185), (EN.Certificate.SharedKeys.v24129,
       maskMove551)]⟩,
     ⟨(blockIndex 81), (blockIndex 123), mark81, mark123, template192, [
       (EN.Certificate.SharedKeys.v25606, maskMove221), (EN.Certificate.SharedKeys.v30286,
       maskMove584)]⟩,
     ⟨(blockIndex 81), (blockIndex 125), mark81, mark125, template192, [
       (EN.Certificate.SharedKeys.v25608, maskMove221), (EN.Certificate.SharedKeys.v30287,
       maskMove584)]⟩,
     ⟨(blockIndex 81), (blockIndex 126), mark81, mark126, template192, [
       (EN.Certificate.SharedKeys.v25607, maskMove221), (EN.Certificate.SharedKeys.v30275,
       maskMove583)]⟩,
     ⟨(blockIndex 81), (blockIndex 127), mark81, mark127, template192, [
       (EN.Certificate.SharedKeys.v25610, maskMove221), (EN.Certificate.SharedKeys.v30289,
       maskMove584)]⟩,
     ⟨(blockIndex 81), (blockIndex 129), mark81, mark129, template192, [
       (EN.Certificate.SharedKeys.v25612, maskMove221), (EN.Certificate.SharedKeys.v30290,
       maskMove584)]⟩,
     ⟨(blockIndex 81), (blockIndex 130), mark81, mark130, template192, [
       (EN.Certificate.SharedKeys.v25611, maskMove221), (EN.Certificate.SharedKeys.v30280,
       maskMove585)]⟩,
     ⟨(blockIndex 81), (blockIndex 131), mark81, mark131, template192, [
       (EN.Certificate.SharedKeys.v25613, maskMove221), (EN.Certificate.SharedKeys.v30293,
       maskMove584)]⟩,
     ⟨(blockIndex 81), (blockIndex 132), mark81, mark132, template193, [
       (EN.Certificate.SharedKeys.v29944, maskMove251), (EN.Certificate.SharedKeys.v34424,
       maskMove616)]⟩,
     ⟨(blockIndex 81), (blockIndex 133), mark81, mark133, template193, [
       (EN.Certificate.SharedKeys.v29951, maskMove251), (EN.Certificate.SharedKeys.v34431,
       maskMove616)]⟩,
     ⟨(blockIndex 81), (blockIndex 134), mark81, mark134, template193, [
       (EN.Certificate.SharedKeys.v29961, maskMove251), (EN.Certificate.SharedKeys.v34441,
       maskMove616)]⟩,
     ⟨(blockIndex 81), (blockIndex 135), mark81, mark135, template193, [
       (EN.Certificate.SharedKeys.v29963, maskMove251), (EN.Certificate.SharedKeys.v34442,
       maskMove616)]⟩,
     ⟨(blockIndex 81), (blockIndex 136), mark81, mark136, template193, [
       (EN.Certificate.SharedKeys.v29955, maskMove252), (EN.Certificate.SharedKeys.v34435,
       maskMove618)]⟩,
     ⟨(blockIndex 81), (blockIndex 137), mark81, mark137, template193, [
       (EN.Certificate.SharedKeys.v29964, maskMove251), (EN.Certificate.SharedKeys.v34443,
       maskMove616)]⟩,
     ⟨(blockIndex 81), (blockIndex 138), mark81, mark138, template193, [
       (EN.Certificate.SharedKeys.v29966, maskMove251), (EN.Certificate.SharedKeys.v34444,
       maskMove616)]⟩,
     ⟨(blockIndex 81), (blockIndex 139), mark81, mark139, template193, [
       (EN.Certificate.SharedKeys.v29967, maskMove251), (EN.Certificate.SharedKeys.v34445,
       maskMove616)]⟩,
     ⟨(blockIndex 81), (blockIndex 140), mark81, mark140, template193, [
       (EN.Certificate.SharedKeys.v29969, maskMove251), (EN.Certificate.SharedKeys.v34446,
       maskMove616)]⟩,
     ⟨(blockIndex 81), (blockIndex 141), mark81, mark141, template194, [
       (EN.Certificate.SharedKeys.v30148, maskMove253), (EN.Certificate.SharedKeys.v34524,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 142), mark81, mark142, template194, [
       (EN.Certificate.SharedKeys.v30160, maskMove253), (EN.Certificate.SharedKeys.v34544,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 143), mark81, mark143, template194, [
       (EN.Certificate.SharedKeys.v30181, maskMove253), (EN.Certificate.SharedKeys.v34554,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 144), mark81, mark144, template194, [
       (EN.Certificate.SharedKeys.v30183, maskMove253), (EN.Certificate.SharedKeys.v34555,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 145), mark81, mark145, template194, [
       (EN.Certificate.SharedKeys.v30171, maskMove253), (EN.Certificate.SharedKeys.v34534,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 146), mark81, mark146, template194, [
       (EN.Certificate.SharedKeys.v30184, maskMove253), (EN.Certificate.SharedKeys.v34556,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 147), mark81, mark147, template194, [
       (EN.Certificate.SharedKeys.v30185, maskMove253), (EN.Certificate.SharedKeys.v34557,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 148), mark81, mark148, template194, [
       (EN.Certificate.SharedKeys.v30187, maskMove253), (EN.Certificate.SharedKeys.v34558,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 149), mark81, mark149, template194, [
       (EN.Certificate.SharedKeys.v30188, maskMove253), (EN.Certificate.SharedKeys.v34559,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 150), mark81, mark150, template194, [
       (EN.Certificate.SharedKeys.v30190, maskMove253), (EN.Certificate.SharedKeys.v34560,
       maskMove619)]⟩,
     ⟨(blockIndex 81), (blockIndex 151), mark81, mark151, template202, [
       (EN.Certificate.SharedKeys.v30152, maskMove259), (EN.Certificate.SharedKeys.v34527,
       maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 152), mark81, mark152, template202, [
       (EN.Certificate.SharedKeys.v30209, maskMove259), (EN.Certificate.SharedKeys.v34571,
       maskMove626)]⟩] (by checked_rfl)

end Representatives4128

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4160


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 153), mark81, mark153, template202, [
      (EN.Certificate.SharedKeys.v30215, maskMove259), (EN.Certificate.SharedKeys.v34577,
      maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 154), mark81, mark154, template202, [
       (EN.Certificate.SharedKeys.v30217, maskMove259), (EN.Certificate.SharedKeys.v34578,
       maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 155), mark81, mark155, template202, [
       (EN.Certificate.SharedKeys.v30164, maskMove259), (EN.Certificate.SharedKeys.v34548,
       maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 156), mark81, mark156, template202, [
       (EN.Certificate.SharedKeys.v30185, maskMove259), (EN.Certificate.SharedKeys.v34557,
       maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 157), mark81, mark157, template202, [
       (EN.Certificate.SharedKeys.v30202, maskMove259), (EN.Certificate.SharedKeys.v34564,
       maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 158), mark81, mark158, template202, [
       (EN.Certificate.SharedKeys.v30175, maskMove259), (EN.Certificate.SharedKeys.v34537,
       maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 159), mark81, mark159, template202, [
       (EN.Certificate.SharedKeys.v30218, maskMove259), (EN.Certificate.SharedKeys.v34579,
       maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 160), mark81, mark160, template202, [
       (EN.Certificate.SharedKeys.v30220, maskMove259), (EN.Certificate.SharedKeys.v34580,
       maskMove626)]⟩,
     ⟨(blockIndex 81), (blockIndex 161), mark81, mark161, template195, [
       (EN.Certificate.SharedKeys.v30268, maskMove260), (EN.Certificate.SharedKeys.v34638,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 162), mark81, mark162, template195, [
       (EN.Certificate.SharedKeys.v30274, maskMove260), (EN.Certificate.SharedKeys.v34656,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 163), mark81, mark163, template195, [
       (EN.Certificate.SharedKeys.v30285, maskMove260), (EN.Certificate.SharedKeys.v34666,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 164), mark81, mark164, template195, [
       (EN.Certificate.SharedKeys.v30287, maskMove260), (EN.Certificate.SharedKeys.v34667,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 165), mark81, mark165, template195, [
       (EN.Certificate.SharedKeys.v30275, maskMove261), (EN.Certificate.SharedKeys.v34645,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 166), mark81, mark166, template195, [
       (EN.Certificate.SharedKeys.v30279, maskMove262), (EN.Certificate.SharedKeys.v34660,
       maskMove630)]⟩,
     ⟨(blockIndex 81), (blockIndex 167), mark81, mark167, template195, [
       (EN.Certificate.SharedKeys.v30288, maskMove260), (EN.Certificate.SharedKeys.v34668,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 168), mark81, mark168, template195, [
       (EN.Certificate.SharedKeys.v30290, maskMove260), (EN.Certificate.SharedKeys.v34669,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 169), mark81, mark169, template195, [
       (EN.Certificate.SharedKeys.v30280, maskMove263), (EN.Certificate.SharedKeys.v34649,
       maskMove630)]⟩,
     ⟨(blockIndex 81), (blockIndex 170), mark81, mark170, template195, [
       (EN.Certificate.SharedKeys.v30291, maskMove260), (EN.Certificate.SharedKeys.v34670,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 171), mark81, mark171, template195, [
       (EN.Certificate.SharedKeys.v30293, maskMove260), (EN.Certificate.SharedKeys.v34671,
       maskMove628)]⟩,
     ⟨(blockIndex 81), (blockIndex 207), mark81, mark207, template205, [
       (EN.Certificate.SharedKeys.v25615, maskMove299), (EN.Certificate.SharedKeys.v30294,
       maskMove663)]⟩,
     ⟨(blockIndex 81), (blockIndex 209), mark81, mark209, template205, [
       (EN.Certificate.SharedKeys.v25608, maskMove300), (EN.Certificate.SharedKeys.v30276,
       maskMove662)]⟩,
     ⟨(blockIndex 81), (blockIndex 211), mark81, mark211, template205, [
       (EN.Certificate.SharedKeys.v25616, maskMove299), (EN.Certificate.SharedKeys.v30295,
       maskMove663)]⟩,
     ⟨(blockIndex 81), (blockIndex 213), mark81, mark213, template205, [
       (EN.Certificate.SharedKeys.v25612, maskMove301), (EN.Certificate.SharedKeys.v30281,
       maskMove664)]⟩,
     ⟨(blockIndex 81), (blockIndex 214), mark81, mark214, template205, [
       (EN.Certificate.SharedKeys.v25617, maskMove299), (EN.Certificate.SharedKeys.v30297,
       maskMove662)]⟩,
     ⟨(blockIndex 81), (blockIndex 215), mark81, mark215, template206, [
       (EN.Certificate.SharedKeys.v29946, maskMove308), (EN.Certificate.SharedKeys.v34425,
       maskMove670)]⟩,
     ⟨(blockIndex 81), (blockIndex 216), mark81, mark216, template206, [
       (EN.Certificate.SharedKeys.v29953, maskMove308), (EN.Certificate.SharedKeys.v34432,
       maskMove670)]⟩,
     ⟨(blockIndex 81), (blockIndex 217), mark81, mark217, template206, [
       (EN.Certificate.SharedKeys.v29977, maskMove308), (EN.Certificate.SharedKeys.v34448,
       maskMove670)]⟩,
     ⟨(blockIndex 81), (blockIndex 218), mark81, mark218, template206, [
       (EN.Certificate.SharedKeys.v29963, maskMove308), (EN.Certificate.SharedKeys.v34442,
       maskMove670)]⟩,
     ⟨(blockIndex 81), (blockIndex 219), mark81, mark219, template206, [
       (EN.Certificate.SharedKeys.v29957, maskMove309), (EN.Certificate.SharedKeys.v34436,
       maskMove671)]⟩,
     ⟨(blockIndex 81), (blockIndex 220), mark81, mark220, template206, [
       (EN.Certificate.SharedKeys.v29978, maskMove308), (EN.Certificate.SharedKeys.v34449,
       maskMove670)]⟩,
     ⟨(blockIndex 81), (blockIndex 221), mark81, mark221, template206, [
       (EN.Certificate.SharedKeys.v29966, maskMove309), (EN.Certificate.SharedKeys.v34444,
       maskMove671)]⟩,
     ⟨(blockIndex 81), (blockIndex 222), mark81, mark222, template206, [
       (EN.Certificate.SharedKeys.v29979, maskMove308), (EN.Certificate.SharedKeys.v34450,
       maskMove670)]⟩] (by checked_rfl)

end Representatives4160

namespace Representatives4192


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 223), mark81, mark223, template206, [
      (EN.Certificate.SharedKeys.v29981, maskMove308), (EN.Certificate.SharedKeys.v34451,
      maskMove670)]⟩,
     ⟨(blockIndex 81), (blockIndex 224), mark81, mark224, template207, [
       (EN.Certificate.SharedKeys.v30150, maskMove310), (EN.Certificate.SharedKeys.v34525,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 225), mark81, mark225, template207, [
       (EN.Certificate.SharedKeys.v30162, maskMove310), (EN.Certificate.SharedKeys.v34545,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 226), mark81, mark226, template207, [
       (EN.Certificate.SharedKeys.v30200, maskMove310), (EN.Certificate.SharedKeys.v34562,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 227), mark81, mark227, template207, [
       (EN.Certificate.SharedKeys.v30183, maskMove310), (EN.Certificate.SharedKeys.v34555,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 228), mark81, mark228, template207, [
       (EN.Certificate.SharedKeys.v30173, maskMove310), (EN.Certificate.SharedKeys.v34535,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 229), mark81, mark229, template207, [
       (EN.Certificate.SharedKeys.v30201, maskMove310), (EN.Certificate.SharedKeys.v34563,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 230), mark81, mark230, template207, [
       (EN.Certificate.SharedKeys.v30204, maskMove310), (EN.Certificate.SharedKeys.v34565,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 231), mark81, mark231, template207, [
       (EN.Certificate.SharedKeys.v30202, maskMove310), (EN.Certificate.SharedKeys.v34564,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 232), mark81, mark232, template207, [
       (EN.Certificate.SharedKeys.v30205, maskMove310), (EN.Certificate.SharedKeys.v34566,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 233), mark81, mark233, template207, [
       (EN.Certificate.SharedKeys.v30207, maskMove310), (EN.Certificate.SharedKeys.v34567,
       maskMove672)]⟩,
     ⟨(blockIndex 81), (blockIndex 234), mark81, mark234, template208, [
       (EN.Certificate.SharedKeys.v30154, maskMove316), (EN.Certificate.SharedKeys.v34528,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 235), mark81, mark235, template208, [
       (EN.Certificate.SharedKeys.v30211, maskMove316), (EN.Certificate.SharedKeys.v34572,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 236), mark81, mark236, template208, [
       (EN.Certificate.SharedKeys.v30226, maskMove316), (EN.Certificate.SharedKeys.v34582,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 237), mark81, mark237, template208, [
       (EN.Certificate.SharedKeys.v30217, maskMove316), (EN.Certificate.SharedKeys.v34578,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 238), mark81, mark238, template208, [
       (EN.Certificate.SharedKeys.v30166, maskMove316), (EN.Certificate.SharedKeys.v34549,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 239), mark81, mark239, template208, [
       (EN.Certificate.SharedKeys.v30204, maskMove316), (EN.Certificate.SharedKeys.v34565,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 240), mark81, mark240, template208, [
       (EN.Certificate.SharedKeys.v30187, maskMove316), (EN.Certificate.SharedKeys.v34558,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 241), mark81, mark241, template208, [
       (EN.Certificate.SharedKeys.v30177, maskMove316), (EN.Certificate.SharedKeys.v34538,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 242), mark81, mark242, template208, [
       (EN.Certificate.SharedKeys.v30227, maskMove316), (EN.Certificate.SharedKeys.v34583,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 243), mark81, mark243, template208, [
       (EN.Certificate.SharedKeys.v30229, maskMove316), (EN.Certificate.SharedKeys.v34584,
       maskMove678)]⟩,
     ⟨(blockIndex 81), (blockIndex 244), mark81, mark244, template209, [
       (EN.Certificate.SharedKeys.v30269, maskMove317), (EN.Certificate.SharedKeys.v34639,
       maskMove679)]⟩,
     ⟨(blockIndex 81), (blockIndex 245), mark81, mark245, template209, [
       (EN.Certificate.SharedKeys.v30276, maskMove317), (EN.Certificate.SharedKeys.v34657,
       maskMove679)]⟩,
     ⟨(blockIndex 81), (blockIndex 246), mark81, mark246, template209, [
       (EN.Certificate.SharedKeys.v30294, maskMove317), (EN.Certificate.SharedKeys.v34673,
       maskMove679)]⟩,
     ⟨(blockIndex 81), (blockIndex 247), mark81, mark247, template209, [
       (EN.Certificate.SharedKeys.v30287, maskMove317), (EN.Certificate.SharedKeys.v34667,
       maskMove679)]⟩,
     ⟨(blockIndex 81), (blockIndex 248), mark81, mark248, template209, [
       (EN.Certificate.SharedKeys.v30276, maskMove318), (EN.Certificate.SharedKeys.v34646,
       maskMove679)]⟩,
     ⟨(blockIndex 81), (blockIndex 249), mark81, mark249, template209, [
       (EN.Certificate.SharedKeys.v30281, maskMove319), (EN.Certificate.SharedKeys.v34661,
       maskMove680)]⟩,
     ⟨(blockIndex 81), (blockIndex 250), mark81, mark250, template209, [
       (EN.Certificate.SharedKeys.v30295, maskMove317), (EN.Certificate.SharedKeys.v34674,
       maskMove679)]⟩,
     ⟨(blockIndex 81), (blockIndex 251), mark81, mark251, template209, [
       (EN.Certificate.SharedKeys.v30290, maskMove319), (EN.Certificate.SharedKeys.v34669,
       maskMove680)]⟩,
     ⟨(blockIndex 81), (blockIndex 252), mark81, mark252, template209, [
       (EN.Certificate.SharedKeys.v30281, maskMove320), (EN.Certificate.SharedKeys.v34650,
       maskMove680)]⟩,
     ⟨(blockIndex 81), (blockIndex 253), mark81, mark253, template209, [
       (EN.Certificate.SharedKeys.v30296, maskMove317), (EN.Certificate.SharedKeys.v34675,
       maskMove679)]⟩,
     ⟨(blockIndex 81), (blockIndex 254), mark81, mark254, template209, [
       (EN.Certificate.SharedKeys.v30297, maskMove318), (EN.Certificate.SharedKeys.v34676,
       maskMove679)]⟩] (by checked_rfl)

end Representatives4192

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4224


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 255), mark81, mark255, template196, [
      (EN.Certificate.SharedKeys.v35476, maskMove355), (EN.Certificate.SharedKeys.v36419,
      maskMove717)]⟩,
     ⟨(blockIndex 81), (blockIndex 256), mark81, mark256, template196, [
       (EN.Certificate.SharedKeys.v35481, maskMove355), (EN.Certificate.SharedKeys.v36433,
       maskMove717)]⟩,
     ⟨(blockIndex 81), (blockIndex 257), mark81, mark257, template196, [
       (EN.Certificate.SharedKeys.v35487, maskMove355), (EN.Certificate.SharedKeys.v36439,
       maskMove717)]⟩,
     ⟨(blockIndex 81), (blockIndex 258), mark81, mark258, template196, [
       (EN.Certificate.SharedKeys.v35488, maskMove355), (EN.Certificate.SharedKeys.v36440,
       maskMove717)]⟩,
     ⟨(blockIndex 81), (blockIndex 259), mark81, mark259, template196, [
       (EN.Certificate.SharedKeys.v35484, maskMove357), (EN.Certificate.SharedKeys.v36435,
       maskMove718)]⟩,
     ⟨(blockIndex 81), (blockIndex 260), mark81, mark260, template196, [
       (EN.Certificate.SharedKeys.v35489, maskMove355), (EN.Certificate.SharedKeys.v36441,
       maskMove717)]⟩,
     ⟨(blockIndex 81), (blockIndex 261), mark81, mark261, template196, [
       (EN.Certificate.SharedKeys.v35490, maskMove355), (EN.Certificate.SharedKeys.v36442,
       maskMove717)]⟩,
     ⟨(blockIndex 81), (blockIndex 262), mark81, mark262, template196, [
       (EN.Certificate.SharedKeys.v35491, maskMove355), (EN.Certificate.SharedKeys.v36444,
       maskMove717)]⟩,
     ⟨(blockIndex 81), (blockIndex 263), mark81, mark263, template196, [
       (EN.Certificate.SharedKeys.v35492, maskMove355), (EN.Certificate.SharedKeys.v36445,
       maskMove717)]⟩,
     ⟨(blockIndex 81), (blockIndex 264), mark81, mark264, template197, [
       (EN.Certificate.SharedKeys.v35538, maskMove358), (EN.Certificate.SharedKeys.v36519,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 265), mark81, mark265, template197, [
       (EN.Certificate.SharedKeys.v35552, maskMove358), (EN.Certificate.SharedKeys.v36546,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 266), mark81, mark266, template197, [
       (EN.Certificate.SharedKeys.v35558, maskMove358), (EN.Certificate.SharedKeys.v36553,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 267), mark81, mark267, template197, [
       (EN.Certificate.SharedKeys.v35559, maskMove358), (EN.Certificate.SharedKeys.v36554,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 268), mark81, mark268, template197, [
       (EN.Certificate.SharedKeys.v35545, maskMove358), (EN.Certificate.SharedKeys.v36529,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 269), mark81, mark269, template197, [
       (EN.Certificate.SharedKeys.v35560, maskMove358), (EN.Certificate.SharedKeys.v36556,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 270), mark81, mark270, template197, [
       (EN.Certificate.SharedKeys.v35561, maskMove358), (EN.Certificate.SharedKeys.v36557,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 271), mark81, mark271, template197, [
       (EN.Certificate.SharedKeys.v35562, maskMove358), (EN.Certificate.SharedKeys.v36558,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 272), mark81, mark272, template197, [
       (EN.Certificate.SharedKeys.v35563, maskMove358), (EN.Certificate.SharedKeys.v36560,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 273), mark81, mark273, template197, [
       (EN.Certificate.SharedKeys.v35564, maskMove358), (EN.Certificate.SharedKeys.v36561,
       maskMove719)]⟩,
     ⟨(blockIndex 81), (blockIndex 274), mark81, mark274, template203, [
       (EN.Certificate.SharedKeys.v35540, maskMove368), (EN.Certificate.SharedKeys.v36522,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 275), mark81, mark275, template203, [
       (EN.Certificate.SharedKeys.v35568, maskMove368), (EN.Certificate.SharedKeys.v36570,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 276), mark81, mark276, template203, [
       (EN.Certificate.SharedKeys.v35571, maskMove368), (EN.Certificate.SharedKeys.v36574,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 277), mark81, mark277, template203, [
       (EN.Certificate.SharedKeys.v35572, maskMove368), (EN.Certificate.SharedKeys.v36575,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 278), mark81, mark278, template203, [
       (EN.Certificate.SharedKeys.v35555, maskMove368), (EN.Certificate.SharedKeys.v36549,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 279), mark81, mark279, template203, [
       (EN.Certificate.SharedKeys.v35561, maskMove368), (EN.Certificate.SharedKeys.v36557,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 280), mark81, mark280, template203, [
       (EN.Certificate.SharedKeys.v35562, maskMove369), (EN.Certificate.SharedKeys.v36558,
       maskMove731)]⟩,
     ⟨(blockIndex 81), (blockIndex 281), mark81, mark281, template203, [
       (EN.Certificate.SharedKeys.v35547, maskMove368), (EN.Certificate.SharedKeys.v36532,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 282), mark81, mark282, template203, [
       (EN.Certificate.SharedKeys.v35573, maskMove368), (EN.Certificate.SharedKeys.v36577,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 283), mark81, mark283, template203, [
       (EN.Certificate.SharedKeys.v35574, maskMove368), (EN.Certificate.SharedKeys.v36578,
       maskMove730)]⟩,
     ⟨(blockIndex 81), (blockIndex 284), mark81, mark284, template198, [
       (EN.Certificate.SharedKeys.v35610, maskMove371), (EN.Certificate.SharedKeys.v36633,
       maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 285), mark81, mark285, template198, [
       (EN.Certificate.SharedKeys.v35623, maskMove371), (EN.Certificate.SharedKeys.v36658,
       maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 286), mark81, mark286, template198, [
       (EN.Certificate.SharedKeys.v35629, maskMove371), (EN.Certificate.SharedKeys.v36664,
       maskMove732)]⟩] (by checked_rfl)

end Representatives4224

namespace Representatives4256


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 287), mark81, mark287, template198, [
      (EN.Certificate.SharedKeys.v35630, maskMove371), (EN.Certificate.SharedKeys.v36665,
      maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 288), mark81, mark288, template198, [
       (EN.Certificate.SharedKeys.v35615, maskMove371), (EN.Certificate.SharedKeys.v36640,
       maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 289), mark81, mark289, template198, [
       (EN.Certificate.SharedKeys.v35626, maskMove373), (EN.Certificate.SharedKeys.v36660,
       maskMove733)]⟩,
     ⟨(blockIndex 81), (blockIndex 290), mark81, mark290, template198, [
       (EN.Certificate.SharedKeys.v35631, maskMove371), (EN.Certificate.SharedKeys.v36666,
       maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 291), mark81, mark291, template198, [
       (EN.Certificate.SharedKeys.v35632, maskMove371), (EN.Certificate.SharedKeys.v36667,
       maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 292), mark81, mark292, template198, [
       (EN.Certificate.SharedKeys.v35618, maskMove373), (EN.Certificate.SharedKeys.v36644,
       maskMove733)]⟩,
     ⟨(blockIndex 81), (blockIndex 293), mark81, mark293, template198, [
       (EN.Certificate.SharedKeys.v35633, maskMove371), (EN.Certificate.SharedKeys.v36669,
       maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 294), mark81, mark294, template198, [
       (EN.Certificate.SharedKeys.v35634, maskMove371), (EN.Certificate.SharedKeys.v36670,
       maskMove732)]⟩,
     ⟨(blockIndex 81), (blockIndex 295), mark81, mark295, template199, [
       (EN.Certificate.SharedKeys.v36419, maskMove401), (EN.Certificate.SharedKeys.v36694,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 296), mark81, mark296, template199, [
       (EN.Certificate.SharedKeys.v36425, maskMove401), (EN.Certificate.SharedKeys.v36700,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 297), mark81, mark297, template199, [
       (EN.Certificate.SharedKeys.v36439, maskMove401), (EN.Certificate.SharedKeys.v36708,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 298), mark81, mark298, template199, [
       (EN.Certificate.SharedKeys.v36440, maskMove401), (EN.Certificate.SharedKeys.v36709,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 299), mark81, mark299, template199, [
       (EN.Certificate.SharedKeys.v36428, maskMove402), (EN.Certificate.SharedKeys.v36703,
       maskMove778)]⟩,
     ⟨(blockIndex 81), (blockIndex 300), mark81, mark300, template199, [
       (EN.Certificate.SharedKeys.v36441, maskMove401), (EN.Certificate.SharedKeys.v36710,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 301), mark81, mark301, template199, [
       (EN.Certificate.SharedKeys.v36442, maskMove401), (EN.Certificate.SharedKeys.v36711,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 302), mark81, mark302, template199, [
       (EN.Certificate.SharedKeys.v36443, maskMove401), (EN.Certificate.SharedKeys.v36712,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 303), mark81, mark303, template199, [
       (EN.Certificate.SharedKeys.v36444, maskMove401), (EN.Certificate.SharedKeys.v36713,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 304), mark81, mark304, template199, [
       (EN.Certificate.SharedKeys.v36445, maskMove401), (EN.Certificate.SharedKeys.v36714,
       maskMove776)]⟩,
     ⟨(blockIndex 81), (blockIndex 305), mark81, mark305, template200, [
       (EN.Certificate.SharedKeys.v36519, maskMove403), (EN.Certificate.SharedKeys.v36727,
       maskMove779)]⟩,
     ⟨(blockIndex 81), (blockIndex 306), mark81, mark306, template200, [
       (EN.Certificate.SharedKeys.v36538, maskMove403), (EN.Certificate.SharedKeys.v36735,
       maskMove779)]⟩,
     ⟨(blockIndex 81), (blockIndex 307), mark81, mark307, template200, [
       (EN.Certificate.SharedKeys.v36553, maskMove403), (EN.Certificate.SharedKeys.v36740,
       maskMove779)]⟩,
     ⟨(blockIndex 81), (blockIndex 308), mark81, mark308, template200, [
       (EN.Certificate.SharedKeys.v36554, maskMove403), (EN.Certificate.SharedKeys.v36741,
       maskMove779)]⟩,
     ⟨(blockIndex 81), (blockIndex 309), mark81, mark309, template200, [
       (EN.Certificate.SharedKeys.v36529, maskMove403), (EN.Certificate.SharedKeys.v36727,
       maskMove781)]⟩,
     ⟨(blockIndex 81), (blockIndex 310), mark81, mark310, template200, [
       (EN.Certificate.SharedKeys.v36555, maskMove403), (EN.Certificate.SharedKeys.v36742,
       maskMove779)]⟩,
     ⟨(blockIndex 81), (blockIndex 311), mark81, mark311, template200, [
       (EN.Certificate.SharedKeys.v36557, maskMove403), (EN.Certificate.SharedKeys.v36743,
       maskMove779)]⟩,
     ⟨(blockIndex 81), (blockIndex 312), mark81, mark312, template200, [
       (EN.Certificate.SharedKeys.v36558, maskMove403), (EN.Certificate.SharedKeys.v36744,
       maskMove779)]⟩,
     ⟨(blockIndex 81), (blockIndex 313), mark81, mark313, template200, [
       (EN.Certificate.SharedKeys.v36559, maskMove403), (EN.Certificate.SharedKeys.v36742,
       maskMove781)]⟩,
     ⟨(blockIndex 81), (blockIndex 314), mark81, mark314, template200, [
       (EN.Certificate.SharedKeys.v36560, maskMove403), (EN.Certificate.SharedKeys.v36743,
       maskMove781)]⟩,
     ⟨(blockIndex 81), (blockIndex 315), mark81, mark315, template200, [
       (EN.Certificate.SharedKeys.v36561, maskMove403), (EN.Certificate.SharedKeys.v36744,
       maskMove781)]⟩,
     ⟨(blockIndex 81), (blockIndex 316), mark81, mark316, template204, [
       (EN.Certificate.SharedKeys.v36522, maskMove417), (EN.Certificate.SharedKeys.v36729,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 317), mark81, mark317, template204, [
       (EN.Certificate.SharedKeys.v36565, maskMove417), (EN.Certificate.SharedKeys.v36748,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 318), mark81, mark318, template204, [
       (EN.Certificate.SharedKeys.v36574, maskMove417), (EN.Certificate.SharedKeys.v36753,
       maskMove796)]⟩] (by checked_rfl)

end Representatives4256

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4288


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 81), (blockIndex 319), mark81, mark319, template204, [
      (EN.Certificate.SharedKeys.v36575, maskMove417), (EN.Certificate.SharedKeys.v36754,
      maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 320), mark81, mark320, template204, [
       (EN.Certificate.SharedKeys.v36541, maskMove417), (EN.Certificate.SharedKeys.v36738,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 321), mark81, mark321, template204, [
       (EN.Certificate.SharedKeys.v36557, maskMove417), (EN.Certificate.SharedKeys.v36743,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 322), mark81, mark322, template204, [
       (EN.Certificate.SharedKeys.v36558, maskMove418), (EN.Certificate.SharedKeys.v36744,
       maskMove797)]⟩,
     ⟨(blockIndex 81), (blockIndex 323), mark81, mark323, template204, [
       (EN.Certificate.SharedKeys.v36532, maskMove417), (EN.Certificate.SharedKeys.v36731,
       maskMove799)]⟩,
     ⟨(blockIndex 81), (blockIndex 324), mark81, mark324, template204, [
       (EN.Certificate.SharedKeys.v36576, maskMove417), (EN.Certificate.SharedKeys.v36751,
       maskMove799)]⟩,
     ⟨(blockIndex 81), (blockIndex 325), mark81, mark325, template204, [
       (EN.Certificate.SharedKeys.v36577, maskMove417), (EN.Certificate.SharedKeys.v36755,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 326), mark81, mark326, template204, [
       (EN.Certificate.SharedKeys.v36578, maskMove417), (EN.Certificate.SharedKeys.v36756,
       maskMove796)]⟩,
     ⟨(blockIndex 81), (blockIndex 327), mark81, mark327, template201, [
       (EN.Certificate.SharedKeys.v36633, maskMove419), (EN.Certificate.SharedKeys.v36762,
       maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 328), mark81, mark328, template201, [
       (EN.Certificate.SharedKeys.v36650, maskMove419), (EN.Certificate.SharedKeys.v36768,
       maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 329), mark81, mark329, template201, [
       (EN.Certificate.SharedKeys.v36664, maskMove419), (EN.Certificate.SharedKeys.v36773,
       maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 330), mark81, mark330, template201, [
       (EN.Certificate.SharedKeys.v36665, maskMove419), (EN.Certificate.SharedKeys.v36774,
       maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 331), mark81, mark331, template201, [
       (EN.Certificate.SharedKeys.v36640, maskMove419), (EN.Certificate.SharedKeys.v36762,
       maskMove803)]⟩,
     ⟨(blockIndex 81), (blockIndex 332), mark81, mark332, template201, [
       (EN.Certificate.SharedKeys.v36653, maskMove420), (EN.Certificate.SharedKeys.v36771,
       maskMove805)]⟩,
     ⟨(blockIndex 81), (blockIndex 333), mark81, mark333, template201, [
       (EN.Certificate.SharedKeys.v36666, maskMove419), (EN.Certificate.SharedKeys.v36775,
       maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 334), mark81, mark334, template201, [
       (EN.Certificate.SharedKeys.v36667, maskMove419), (EN.Certificate.SharedKeys.v36776,
       maskMove801)]⟩,
     ⟨(blockIndex 81), (blockIndex 335), mark81, mark335, template201, [
       (EN.Certificate.SharedKeys.v36644, maskMove420), (EN.Certificate.SharedKeys.v36764,
       maskMove807)]⟩,
     ⟨(blockIndex 81), (blockIndex 336), mark81, mark336, template201, [
       (EN.Certificate.SharedKeys.v36668, maskMove419), (EN.Certificate.SharedKeys.v36771,
       maskMove806)]⟩,
     ⟨(blockIndex 81), (blockIndex 337), mark81, mark337, template201, [
       (EN.Certificate.SharedKeys.v36669, maskMove419), (EN.Certificate.SharedKeys.v36775,
       maskMove803)]⟩,
     ⟨(blockIndex 81), (blockIndex 338), mark81, mark338, template201, [
       (EN.Certificate.SharedKeys.v36670, maskMove419), (EN.Certificate.SharedKeys.v36776,
       maskMove803)]⟩,
     ⟨(blockIndex 83), (blockIndex 83), mark83, mark83, template191, [
       (EN.Certificate.SharedKeys.v20792, maskMove184), (EN.Certificate.SharedKeys.v24118,
       maskMove555)]⟩,
     ⟨(blockIndex 83), (blockIndex 87), mark83, mark87, template191, [
       (EN.Certificate.SharedKeys.v20795, maskMove184), (EN.Certificate.SharedKeys.v24121,
       maskMove554)]⟩,
     ⟨(blockIndex 83), (blockIndex 88), mark83, mark88, template191, [
       (EN.Certificate.SharedKeys.v20798, maskMove184), (EN.Certificate.SharedKeys.v24124,
       maskMove552)]⟩,
     ⟨(blockIndex 83), (blockIndex 126), mark83, mark126, template192, [
       (EN.Certificate.SharedKeys.v25606, maskMove224), (EN.Certificate.SharedKeys.v30273,
       maskMove584)]⟩,
     ⟨(blockIndex 83), (blockIndex 130), mark83, mark130, template192, [
       (EN.Certificate.SharedKeys.v25610, maskMove224), (EN.Certificate.SharedKeys.v30278,
       maskMove584)]⟩,
     ⟨(blockIndex 83), (blockIndex 131), mark83, mark131, template192, [
       (EN.Certificate.SharedKeys.v25614, maskMove223), (EN.Certificate.SharedKeys.v30284,
       maskMove584)]⟩,
     ⟨(blockIndex 83), (blockIndex 132), mark83, mark132, template193, [
       (EN.Certificate.SharedKeys.v29945, maskMove251), (EN.Certificate.SharedKeys.v34423,
       maskMove617)]⟩,
     ⟨(blockIndex 83), (blockIndex 133), mark83, mark133, template193, [
       (EN.Certificate.SharedKeys.v29952, maskMove251), (EN.Certificate.SharedKeys.v34430,
       maskMove616)]⟩,
     ⟨(blockIndex 83), (blockIndex 134), mark83, mark134, template193, [
       (EN.Certificate.SharedKeys.v29962, maskMove251), (EN.Certificate.SharedKeys.v34431,
       maskMove617)]⟩,
     ⟨(blockIndex 83), (blockIndex 135), mark83, mark135, template193, [
       (EN.Certificate.SharedKeys.v29971, maskMove251), (EN.Certificate.SharedKeys.v34432,
       maskMove617)]⟩,
     ⟨(blockIndex 83), (blockIndex 136), mark83, mark136, template193, [
       (EN.Certificate.SharedKeys.v29956, maskMove252), (EN.Certificate.SharedKeys.v34434,
       maskMove617)]⟩,
     ⟨(blockIndex 83), (blockIndex 137), mark83, mark137, template193, [
       (EN.Certificate.SharedKeys.v29965, maskMove252), (EN.Certificate.SharedKeys.v34435,
       maskMove617)]⟩] (by checked_rfl)

end Representatives4288

namespace Representatives4320


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 138), mark83, mark138, template193, [
      (EN.Certificate.SharedKeys.v29973, maskMove251), (EN.Certificate.SharedKeys.v34436,
      maskMove617)]⟩,
     ⟨(blockIndex 83), (blockIndex 139), mark83, mark139, template193, [
       (EN.Certificate.SharedKeys.v29974, maskMove251), (EN.Certificate.SharedKeys.v34438,
       maskMove617)]⟩,
     ⟨(blockIndex 83), (blockIndex 140), mark83, mark140, template193, [
       (EN.Certificate.SharedKeys.v29976, maskMove251), (EN.Certificate.SharedKeys.v34439,
       maskMove617)]⟩,
     ⟨(blockIndex 83), (blockIndex 141), mark83, mark141, template194, [
       (EN.Certificate.SharedKeys.v30149, maskMove253), (EN.Certificate.SharedKeys.v34523,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 142), mark83, mark142, template194, [
       (EN.Certificate.SharedKeys.v30161, maskMove253), (EN.Certificate.SharedKeys.v34543,
       maskMove619)]⟩,
     ⟨(blockIndex 83), (blockIndex 143), mark83, mark143, template194, [
       (EN.Certificate.SharedKeys.v30182, maskMove253), (EN.Certificate.SharedKeys.v34544,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 144), mark83, mark144, template194, [
       (EN.Certificate.SharedKeys.v30192, maskMove253), (EN.Certificate.SharedKeys.v34545,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 145), mark83, mark145, template194, [
       (EN.Certificate.SharedKeys.v30172, maskMove253), (EN.Certificate.SharedKeys.v34533,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 146), mark83, mark146, template194, [
       (EN.Certificate.SharedKeys.v30193, maskMove253), (EN.Certificate.SharedKeys.v34547,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 147), mark83, mark147, template194, [
       (EN.Certificate.SharedKeys.v30194, maskMove253), (EN.Certificate.SharedKeys.v34548,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 148), mark83, mark148, template194, [
       (EN.Certificate.SharedKeys.v30196, maskMove253), (EN.Certificate.SharedKeys.v34549,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 149), mark83, mark149, template194, [
       (EN.Certificate.SharedKeys.v30197, maskMove253), (EN.Certificate.SharedKeys.v34551,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 150), mark83, mark150, template194, [
       (EN.Certificate.SharedKeys.v30199, maskMove253), (EN.Certificate.SharedKeys.v34552,
       maskMove620)]⟩,
     ⟨(blockIndex 83), (blockIndex 151), mark83, mark151, template202, [
       (EN.Certificate.SharedKeys.v30153, maskMove259), (EN.Certificate.SharedKeys.v34526,
       maskMove627)]⟩,
     ⟨(blockIndex 83), (blockIndex 152), mark83, mark152, template202, [
       (EN.Certificate.SharedKeys.v30210, maskMove259), (EN.Certificate.SharedKeys.v34570,
       maskMove626)]⟩,
     ⟨(blockIndex 83), (blockIndex 153), mark83, mark153, template202, [
       (EN.Certificate.SharedKeys.v30216, maskMove259), (EN.Certificate.SharedKeys.v34571,
       maskMove627)]⟩,
     ⟨(blockIndex 83), (blockIndex 154), mark83, mark154, template202, [
       (EN.Certificate.SharedKeys.v30222, maskMove259), (EN.Certificate.SharedKeys.v34572,
       maskMove627)]⟩,
     ⟨(blockIndex 83), (blockIndex 155), mark83, mark155, template202, [
       (EN.Certificate.SharedKeys.v30165, maskMove259), (EN.Certificate.SharedKeys.v34547,
       maskMove626)]⟩,
     ⟨(blockIndex 83), (blockIndex 156), mark83, mark156, template202, [
       (EN.Certificate.SharedKeys.v30186, maskMove259), (EN.Certificate.SharedKeys.v34556,
       maskMove627)]⟩,
     ⟨(blockIndex 83), (blockIndex 157), mark83, mark157, template202, [
       (EN.Certificate.SharedKeys.v30203, maskMove259), (EN.Certificate.SharedKeys.v34563,
       maskMove627)]⟩,
     ⟨(blockIndex 83), (blockIndex 158), mark83, mark158, template202, [
       (EN.Certificate.SharedKeys.v30176, maskMove259), (EN.Certificate.SharedKeys.v34536,
       maskMove627)]⟩,
     ⟨(blockIndex 83), (blockIndex 159), mark83, mark159, template202, [
       (EN.Certificate.SharedKeys.v30223, maskMove259), (EN.Certificate.SharedKeys.v34574,
       maskMove627)]⟩,
     ⟨(blockIndex 83), (blockIndex 160), mark83, mark160, template202, [
       (EN.Certificate.SharedKeys.v30225, maskMove259), (EN.Certificate.SharedKeys.v34575,
       maskMove627)]⟩,
     ⟨(blockIndex 83), (blockIndex 161), mark83, mark161, template195, [
       (EN.Certificate.SharedKeys.v30268, maskMove261), (EN.Certificate.SharedKeys.v34637,
       maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 162), mark83, mark162, template195, [
       (EN.Certificate.SharedKeys.v30275, maskMove260), (EN.Certificate.SharedKeys.v34655,
       maskMove628)]⟩,
     ⟨(blockIndex 83), (blockIndex 163), mark83, mark163, template195, [
       (EN.Certificate.SharedKeys.v30286, maskMove260), (EN.Certificate.SharedKeys.v34656,
       maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 164), mark83, mark164, template195, [
       (EN.Certificate.SharedKeys.v30287, maskMove261), (EN.Certificate.SharedKeys.v34657,
       maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 165), mark83, mark165, template195, [
       (EN.Certificate.SharedKeys.v30274, maskMove261), (EN.Certificate.SharedKeys.v34644,
       maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 166), mark83, mark166, template195, [
       (EN.Certificate.SharedKeys.v30280, maskMove262), (EN.Certificate.SharedKeys.v34659,
       maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 167), mark83, mark167, template195, [
       (EN.Certificate.SharedKeys.v30289, maskMove261), (EN.Certificate.SharedKeys.v34660,
       maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 168), mark83, mark168, template195, [
       (EN.Certificate.SharedKeys.v30290, maskMove261), (EN.Certificate.SharedKeys.v34661,
       maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 169), mark83, mark169, template195, [
       (EN.Certificate.SharedKeys.v30279, maskMove263), (EN.Certificate.SharedKeys.v34648,
       maskMove631)]⟩] (by checked_rfl)

end Representatives4320

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4352


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 170), mark83, mark170, template195, [
      (EN.Certificate.SharedKeys.v30291, maskMove261), (EN.Certificate.SharedKeys.v34663,
      maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 171), mark83, mark171, template195, [
       (EN.Certificate.SharedKeys.v30292, maskMove261), (EN.Certificate.SharedKeys.v34664,
       maskMove629)]⟩,
     ⟨(blockIndex 83), (blockIndex 255), mark83, mark255, template196, [
       (EN.Certificate.SharedKeys.v35475, maskMove356), (EN.Certificate.SharedKeys.v36417,
       maskMove717)]⟩,
     ⟨(blockIndex 83), (blockIndex 256), mark83, mark256, template196, [
       (EN.Certificate.SharedKeys.v35480, maskMove355), (EN.Certificate.SharedKeys.v36424,
       maskMove717)]⟩,
     ⟨(blockIndex 83), (blockIndex 257), mark83, mark257, template196, [
       (EN.Certificate.SharedKeys.v35481, maskMove356), (EN.Certificate.SharedKeys.v36425,
       maskMove717)]⟩,
     ⟨(blockIndex 83), (blockIndex 259), mark83, mark259, template196, [
       (EN.Certificate.SharedKeys.v35483, maskMove356), (EN.Certificate.SharedKeys.v36427,
       maskMove717)]⟩,
     ⟨(blockIndex 83), (blockIndex 260), mark83, mark260, template196, [
       (EN.Certificate.SharedKeys.v35484, maskMove356), (EN.Certificate.SharedKeys.v36428,
       maskMove717)]⟩,
     ⟨(blockIndex 83), (blockIndex 262), mark83, mark262, template196, [
       (EN.Certificate.SharedKeys.v35485, maskMove356), (EN.Certificate.SharedKeys.v36430,
       maskMove717)]⟩,
     ⟨(blockIndex 83), (blockIndex 264), mark83, mark264, template197, [
       (EN.Certificate.SharedKeys.v35537, maskMove359), (EN.Certificate.SharedKeys.v36517,
       maskMove719)]⟩,
     ⟨(blockIndex 83), (blockIndex 265), mark83, mark265, template197, [
       (EN.Certificate.SharedKeys.v35551, maskMove358), (EN.Certificate.SharedKeys.v36537,
       maskMove719)]⟩,
     ⟨(blockIndex 83), (blockIndex 266), mark83, mark266, template197, [
       (EN.Certificate.SharedKeys.v35552, maskMove359), (EN.Certificate.SharedKeys.v36538,
       maskMove719)]⟩,
     ⟨(blockIndex 83), (blockIndex 268), mark83, mark268, template197, [
       (EN.Certificate.SharedKeys.v35544, maskMove359), (EN.Certificate.SharedKeys.v36527,
       maskMove719)]⟩,
     ⟨(blockIndex 83), (blockIndex 269), mark83, mark269, template197, [
       (EN.Certificate.SharedKeys.v35554, maskMove359), (EN.Certificate.SharedKeys.v36540,
       maskMove719)]⟩,
     ⟨(blockIndex 83), (blockIndex 270), mark83, mark270, template197, [
       (EN.Certificate.SharedKeys.v35555, maskMove359), (EN.Certificate.SharedKeys.v36541,
       maskMove719)]⟩,
     ⟨(blockIndex 83), (blockIndex 272), mark83, mark272, template197, [
       (EN.Certificate.SharedKeys.v35556, maskMove359), (EN.Certificate.SharedKeys.v36543,
       maskMove719)]⟩,
     ⟨(blockIndex 83), (blockIndex 274), mark83, mark274, template203, [
       (EN.Certificate.SharedKeys.v35539, maskMove370), (EN.Certificate.SharedKeys.v36520,
       maskMove730)]⟩,
     ⟨(blockIndex 83), (blockIndex 275), mark83, mark275, template203, [
       (EN.Certificate.SharedKeys.v35567, maskMove368), (EN.Certificate.SharedKeys.v36564,
       maskMove730)]⟩,
     ⟨(blockIndex 83), (blockIndex 276), mark83, mark276, template203, [
       (EN.Certificate.SharedKeys.v35568, maskMove370), (EN.Certificate.SharedKeys.v36565,
       maskMove730)]⟩,
     ⟨(blockIndex 83), (blockIndex 278), mark83, mark278, template203, [
       (EN.Certificate.SharedKeys.v35554, maskMove368), (EN.Certificate.SharedKeys.v36547,
       maskMove730)]⟩,
     ⟨(blockIndex 83), (blockIndex 279), mark83, mark279, template203, [
       (EN.Certificate.SharedKeys.v35560, maskMove370), (EN.Certificate.SharedKeys.v36555,
       maskMove730)]⟩,
     ⟨(blockIndex 83), (blockIndex 281), mark83, mark281, template203, [
       (EN.Certificate.SharedKeys.v35546, maskMove370), (EN.Certificate.SharedKeys.v36530,
       maskMove730)]⟩,
     ⟨(blockIndex 83), (blockIndex 282), mark83, mark282, template203, [
       (EN.Certificate.SharedKeys.v35569, maskMove370), (EN.Certificate.SharedKeys.v36567,
       maskMove730)]⟩,
     ⟨(blockIndex 83), (blockIndex 284), mark83, mark284, template198, [
       (EN.Certificate.SharedKeys.v35609, maskMove372), (EN.Certificate.SharedKeys.v36631,
       maskMove732)]⟩,
     ⟨(blockIndex 83), (blockIndex 285), mark83, mark285, template198, [
       (EN.Certificate.SharedKeys.v35622, maskMove371), (EN.Certificate.SharedKeys.v36649,
       maskMove732)]⟩,
     ⟨(blockIndex 83), (blockIndex 286), mark83, mark286, template198, [
       (EN.Certificate.SharedKeys.v35623, maskMove372), (EN.Certificate.SharedKeys.v36650,
       maskMove732)]⟩,
     ⟨(blockIndex 83), (blockIndex 288), mark83, mark288, template198, [
       (EN.Certificate.SharedKeys.v35614, maskMove372), (EN.Certificate.SharedKeys.v36638,
       maskMove732)]⟩,
     ⟨(blockIndex 83), (blockIndex 289), mark83, mark289, template198, [
       (EN.Certificate.SharedKeys.v35625, maskMove372), (EN.Certificate.SharedKeys.v36652,
       maskMove732)]⟩,
     ⟨(blockIndex 83), (blockIndex 290), mark83, mark290, template198, [
       (EN.Certificate.SharedKeys.v35626, maskMove372), (EN.Certificate.SharedKeys.v36653,
       maskMove732)]⟩,
     ⟨(blockIndex 83), (blockIndex 292), mark83, mark292, template198, [
       (EN.Certificate.SharedKeys.v35617, maskMove374), (EN.Certificate.SharedKeys.v36642,
       maskMove733)]⟩,
     ⟨(blockIndex 83), (blockIndex 293), mark83, mark293, template198, [
       (EN.Certificate.SharedKeys.v35627, maskMove372), (EN.Certificate.SharedKeys.v36655,
       maskMove732)]⟩,
     ⟨(blockIndex 83), (blockIndex 295), mark83, mark295, template199, [
       (EN.Certificate.SharedKeys.v36418, maskMove401), (EN.Certificate.SharedKeys.v36693,
       maskMove777)]⟩,
     ⟨(blockIndex 83), (blockIndex 296), mark83, mark296, template199, [
       (EN.Certificate.SharedKeys.v36424, maskMove401), (EN.Certificate.SharedKeys.v36699,
       maskMove776)]⟩] (by checked_rfl)

end Representatives4352

namespace Representatives4384


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 83), (blockIndex 297), mark83, mark297, template199, [
      (EN.Certificate.SharedKeys.v36433, maskMove401), (EN.Certificate.SharedKeys.v36700,
      maskMove777)]⟩,
     ⟨(blockIndex 83), (blockIndex 299), mark83, mark299, template199, [
       (EN.Certificate.SharedKeys.v36427, maskMove402), (EN.Certificate.SharedKeys.v36702,
       maskMove777)]⟩,
     ⟨(blockIndex 83), (blockIndex 300), mark83, mark300, template199, [
       (EN.Certificate.SharedKeys.v36435, maskMove401), (EN.Certificate.SharedKeys.v36703,
       maskMove777)]⟩,
     ⟨(blockIndex 83), (blockIndex 302), mark83, mark302, template199, [
       (EN.Certificate.SharedKeys.v36436, maskMove401), (EN.Certificate.SharedKeys.v36705,
       maskMove777)]⟩,
     ⟨(blockIndex 83), (blockIndex 303), mark83, mark303, template199, [
       (EN.Certificate.SharedKeys.v36437, maskMove401), (EN.Certificate.SharedKeys.v36706,
       maskMove777)]⟩,
     ⟨(blockIndex 83), (blockIndex 305), mark83, mark305, template200, [
       (EN.Certificate.SharedKeys.v36518, maskMove403), (EN.Certificate.SharedKeys.v36726,
       maskMove780)]⟩,
     ⟨(blockIndex 83), (blockIndex 306), mark83, mark306, template200, [
       (EN.Certificate.SharedKeys.v36537, maskMove403), (EN.Certificate.SharedKeys.v36734,
       maskMove779)]⟩,
     ⟨(blockIndex 83), (blockIndex 307), mark83, mark307, template200, [
       (EN.Certificate.SharedKeys.v36546, maskMove403), (EN.Certificate.SharedKeys.v36735,
       maskMove780)]⟩,
     ⟨(blockIndex 83), (blockIndex 309), mark83, mark309, template200, [
       (EN.Certificate.SharedKeys.v36528, maskMove403), (EN.Certificate.SharedKeys.v36726,
       maskMove782)]⟩,
     ⟨(blockIndex 83), (blockIndex 310), mark83, mark310, template200, [
       (EN.Certificate.SharedKeys.v36547, maskMove403), (EN.Certificate.SharedKeys.v36737,
       maskMove780)]⟩,
     ⟨(blockIndex 83), (blockIndex 311), mark83, mark311, template200, [
       (EN.Certificate.SharedKeys.v36549, maskMove403), (EN.Certificate.SharedKeys.v36738,
       maskMove780)]⟩,
     ⟨(blockIndex 83), (blockIndex 313), mark83, mark313, template200, [
       (EN.Certificate.SharedKeys.v36550, maskMove403), (EN.Certificate.SharedKeys.v36737,
       maskMove782)]⟩,
     ⟨(blockIndex 83), (blockIndex 314), mark83, mark314, template200, [
       (EN.Certificate.SharedKeys.v36551, maskMove403), (EN.Certificate.SharedKeys.v36738,
       maskMove782)]⟩,
     ⟨(blockIndex 83), (blockIndex 316), mark83, mark316, template204, [
       (EN.Certificate.SharedKeys.v36521, maskMove417), (EN.Certificate.SharedKeys.v36728,
       maskMove798)]⟩,
     ⟨(blockIndex 83), (blockIndex 317), mark83, mark317, template204, [
       (EN.Certificate.SharedKeys.v36564, maskMove417), (EN.Certificate.SharedKeys.v36747,
       maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 318), mark83, mark318, template204, [
       (EN.Certificate.SharedKeys.v36570, maskMove417), (EN.Certificate.SharedKeys.v36748,
       maskMove798)]⟩,
     ⟨(blockIndex 83), (blockIndex 320), mark83, mark320, template204, [
       (EN.Certificate.SharedKeys.v36540, maskMove417), (EN.Certificate.SharedKeys.v36737,
       maskMove796)]⟩,
     ⟨(blockIndex 83), (blockIndex 321), mark83, mark321, template204, [
       (EN.Certificate.SharedKeys.v36556, maskMove417), (EN.Certificate.SharedKeys.v36742,
       maskMove798)]⟩,
     ⟨(blockIndex 83), (blockIndex 323), mark83, mark323, template204, [
       (EN.Certificate.SharedKeys.v36531, maskMove417), (EN.Certificate.SharedKeys.v36730,
       maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 324), mark83, mark324, template204, [
       (EN.Certificate.SharedKeys.v36571, maskMove417), (EN.Certificate.SharedKeys.v36750,
       maskMove798)]⟩,
     ⟨(blockIndex 83), (blockIndex 325), mark83, mark325, template204, [
       (EN.Certificate.SharedKeys.v36572, maskMove417), (EN.Certificate.SharedKeys.v36751,
       maskMove798)]⟩,
     ⟨(blockIndex 83), (blockIndex 327), mark83, mark327, template201, [
       (EN.Certificate.SharedKeys.v36632, maskMove419), (EN.Certificate.SharedKeys.v36761,
       maskMove802)]⟩,
     ⟨(blockIndex 83), (blockIndex 328), mark83, mark328, template201, [
       (EN.Certificate.SharedKeys.v36649, maskMove419), (EN.Certificate.SharedKeys.v36767,
       maskMove801)]⟩,
     ⟨(blockIndex 83), (blockIndex 329), mark83, mark329, template201, [
       (EN.Certificate.SharedKeys.v36658, maskMove419), (EN.Certificate.SharedKeys.v36768,
       maskMove802)]⟩,
     ⟨(blockIndex 83), (blockIndex 331), mark83, mark331, template201, [
       (EN.Certificate.SharedKeys.v36639, maskMove419), (EN.Certificate.SharedKeys.v36761,
       maskMove804)]⟩,
     ⟨(blockIndex 83), (blockIndex 332), mark83, mark332, template201, [
       (EN.Certificate.SharedKeys.v36652, maskMove420), (EN.Certificate.SharedKeys.v36770,
       maskMove802)]⟩,
     ⟨(blockIndex 83), (blockIndex 333), mark83, mark333, template201, [
       (EN.Certificate.SharedKeys.v36660, maskMove419), (EN.Certificate.SharedKeys.v36771,
       maskMove802)]⟩,
     ⟨(blockIndex 83), (blockIndex 335), mark83, mark335, template201, [
       (EN.Certificate.SharedKeys.v36643, maskMove420), (EN.Certificate.SharedKeys.v36763,
       maskMove808)]⟩,
     ⟨(blockIndex 83), (blockIndex 336), mark83, mark336, template201, [
       (EN.Certificate.SharedKeys.v36661, maskMove419), (EN.Certificate.SharedKeys.v36770,
       maskMove804)]⟩,
     ⟨(blockIndex 83), (blockIndex 337), mark83, mark337, template201, [
       (EN.Certificate.SharedKeys.v36662, maskMove419), (EN.Certificate.SharedKeys.v36771,
       maskMove804)]⟩,
     ⟨(blockIndex 88), (blockIndex 88), mark88, mark88, template191, [
       (EN.Certificate.SharedKeys.v20805, maskMove184), (EN.Certificate.SharedKeys.v24131,
       maskMove550)]⟩,
     ⟨(blockIndex 88), (blockIndex 131), mark88, mark131, template192, [
       (EN.Certificate.SharedKeys.v25619, maskMove221), (EN.Certificate.SharedKeys.v30301,
       maskMove584)]⟩] (by checked_rfl)

end Representatives4384

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4416


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 132), mark88, mark132, template193, [
      (EN.Certificate.SharedKeys.v29948, maskMove251), (EN.Certificate.SharedKeys.v34428,
      maskMove616)]⟩,
     ⟨(blockIndex 88), (blockIndex 133), mark88, mark133, template193, [
       (EN.Certificate.SharedKeys.v29959, maskMove251), (EN.Certificate.SharedKeys.v34440,
       maskMove616)]⟩,
     ⟨(blockIndex 88), (blockIndex 134), mark88, mark134, template193, [
       (EN.Certificate.SharedKeys.v29968, maskMove251), (EN.Certificate.SharedKeys.v34447,
       maskMove616)]⟩,
     ⟨(blockIndex 88), (blockIndex 135), mark88, mark135, template193, [
       (EN.Certificate.SharedKeys.v29980, maskMove251), (EN.Certificate.SharedKeys.v34452,
       maskMove616)]⟩,
     ⟨(blockIndex 88), (blockIndex 139), mark88, mark139, template193, [
       (EN.Certificate.SharedKeys.v29983, maskMove251), (EN.Certificate.SharedKeys.v34456,
       maskMove616)]⟩,
     ⟨(blockIndex 88), (blockIndex 140), mark88, mark140, template193, [
       (EN.Certificate.SharedKeys.v29986, maskMove251), (EN.Certificate.SharedKeys.v34458,
       maskMove616)]⟩,
     ⟨(blockIndex 88), (blockIndex 141), mark88, mark141, template194, [
       (EN.Certificate.SharedKeys.v30156, maskMove253), (EN.Certificate.SharedKeys.v34531,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 142), mark88, mark142, template194, [
       (EN.Certificate.SharedKeys.v30168, maskMove253), (EN.Certificate.SharedKeys.v34553,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 143), mark88, mark143, template194, [
       (EN.Certificate.SharedKeys.v30189, maskMove253), (EN.Certificate.SharedKeys.v34561,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 144), mark88, mark144, template194, [
       (EN.Certificate.SharedKeys.v30206, maskMove253), (EN.Certificate.SharedKeys.v34568,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 145), mark88, mark145, template194, [
       (EN.Certificate.SharedKeys.v30179, maskMove253), (EN.Certificate.SharedKeys.v34541,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 146), mark88, mark146, template194, [
       (EN.Certificate.SharedKeys.v30213, maskMove253), (EN.Certificate.SharedKeys.v34576,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 147), mark88, mark147, template194, [
       (EN.Certificate.SharedKeys.v30219, maskMove253), (EN.Certificate.SharedKeys.v34581,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 148), mark88, mark148, template194, [
       (EN.Certificate.SharedKeys.v30228, maskMove253), (EN.Certificate.SharedKeys.v34585,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 149), mark88, mark149, template194, [
       (EN.Certificate.SharedKeys.v30231, maskMove253), (EN.Certificate.SharedKeys.v34589,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 150), mark88, mark150, template194, [
       (EN.Certificate.SharedKeys.v30234, maskMove253), (EN.Certificate.SharedKeys.v34591,
       maskMove619)]⟩,
     ⟨(blockIndex 88), (blockIndex 161), mark88, mark161, template195, [
       (EN.Certificate.SharedKeys.v30271, maskMove260), (EN.Certificate.SharedKeys.v34642,
       maskMove628)]⟩,
     ⟨(blockIndex 88), (blockIndex 162), mark88, mark162, template195, [
       (EN.Certificate.SharedKeys.v30283, maskMove260), (EN.Certificate.SharedKeys.v34665,
       maskMove628)]⟩,
     ⟨(blockIndex 88), (blockIndex 163), mark88, mark163, template195, [
       (EN.Certificate.SharedKeys.v30292, maskMove260), (EN.Certificate.SharedKeys.v34672,
       maskMove628)]⟩,
     ⟨(blockIndex 88), (blockIndex 164), mark88, mark164, template195, [
       (EN.Certificate.SharedKeys.v30297, maskMove260), (EN.Certificate.SharedKeys.v34677,
       maskMove628)]⟩,
     ⟨(blockIndex 88), (blockIndex 165), mark88, mark165, template195, [
       (EN.Certificate.SharedKeys.v30284, maskMove261), (EN.Certificate.SharedKeys.v34653,
       maskMove628)]⟩,
     ⟨(blockIndex 88), (blockIndex 170), mark88, mark170, template195, [
       (EN.Certificate.SharedKeys.v30299, maskMove260), (EN.Certificate.SharedKeys.v34681,
       maskMove628)]⟩,
     ⟨(blockIndex 88), (blockIndex 171), mark88, mark171, template195, [
       (EN.Certificate.SharedKeys.v30301, maskMove260), (EN.Certificate.SharedKeys.v34683,
       maskMove628)]⟩,
     ⟨(blockIndex 88), (blockIndex 255), mark88, mark255, template196, [
       (EN.Certificate.SharedKeys.v35478, maskMove355), (EN.Certificate.SharedKeys.v36422,
       maskMove717)]⟩,
     ⟨(blockIndex 88), (blockIndex 256), mark88, mark256, template196, [
       (EN.Certificate.SharedKeys.v35486, maskMove355), (EN.Certificate.SharedKeys.v36438,
       maskMove717)]⟩,
     ⟨(blockIndex 88), (blockIndex 257), mark88, mark257, template196, [
       (EN.Certificate.SharedKeys.v35493, maskMove355), (EN.Certificate.SharedKeys.v36446,
       maskMove717)]⟩,
     ⟨(blockIndex 88), (blockIndex 262), mark88, mark262, template196, [
       (EN.Certificate.SharedKeys.v35496, maskMove355), (EN.Certificate.SharedKeys.v36452,
       maskMove717)]⟩,
     ⟨(blockIndex 88), (blockIndex 264), mark88, mark264, template197, [
       (EN.Certificate.SharedKeys.v35542, maskMove358), (EN.Certificate.SharedKeys.v36525,
       maskMove719)]⟩,
     ⟨(blockIndex 88), (blockIndex 265), mark88, mark265, template197, [
       (EN.Certificate.SharedKeys.v35557, maskMove358), (EN.Certificate.SharedKeys.v36552,
       maskMove719)]⟩,
     ⟨(blockIndex 88), (blockIndex 266), mark88, mark266, template197, [
       (EN.Certificate.SharedKeys.v35565, maskMove358), (EN.Certificate.SharedKeys.v36562,
       maskMove719)]⟩,
     ⟨(blockIndex 88), (blockIndex 268), mark88, mark268, template197, [
       (EN.Certificate.SharedKeys.v35549, maskMove358), (EN.Certificate.SharedKeys.v36535,
       maskMove719)]⟩,
     ⟨(blockIndex 88), (blockIndex 269), mark88, mark269, template197, [
       (EN.Certificate.SharedKeys.v35570, maskMove358), (EN.Certificate.SharedKeys.v36573,
       maskMove719)]⟩] (by checked_rfl)

end Representatives4416

namespace Representatives4448


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 88), (blockIndex 270), mark88, mark270, template197, [
      (EN.Certificate.SharedKeys.v35575, maskMove358), (EN.Certificate.SharedKeys.v36579,
      maskMove719)]⟩,
     ⟨(blockIndex 88), (blockIndex 272), mark88, mark272, template197, [
       (EN.Certificate.SharedKeys.v35578, maskMove358), (EN.Certificate.SharedKeys.v36585,
       maskMove719)]⟩,
     ⟨(blockIndex 88), (blockIndex 284), mark88, mark284, template198, [
       (EN.Certificate.SharedKeys.v35612, maskMove371), (EN.Certificate.SharedKeys.v36636,
       maskMove732)]⟩,
     ⟨(blockIndex 88), (blockIndex 285), mark88, mark285, template198, [
       (EN.Certificate.SharedKeys.v35628, maskMove371), (EN.Certificate.SharedKeys.v36663,
       maskMove732)]⟩,
     ⟨(blockIndex 88), (blockIndex 286), mark88, mark286, template198, [
       (EN.Certificate.SharedKeys.v35635, maskMove371), (EN.Certificate.SharedKeys.v36671,
       maskMove732)]⟩,
     ⟨(blockIndex 88), (blockIndex 288), mark88, mark288, template198, [
       (EN.Certificate.SharedKeys.v35620, maskMove371), (EN.Certificate.SharedKeys.v36647,
       maskMove732)]⟩,
     ⟨(blockIndex 88), (blockIndex 293), mark88, mark293, template198, [
       (EN.Certificate.SharedKeys.v35638, maskMove371), (EN.Certificate.SharedKeys.v36677,
       maskMove732)]⟩,
     ⟨(blockIndex 88), (blockIndex 295), mark88, mark295, template199, [
       (EN.Certificate.SharedKeys.v36422, maskMove401), (EN.Certificate.SharedKeys.v36697,
       maskMove776)]⟩,
     ⟨(blockIndex 88), (blockIndex 296), mark88, mark296, template199, [
       (EN.Certificate.SharedKeys.v36431, maskMove401), (EN.Certificate.SharedKeys.v36707,
       maskMove776)]⟩,
     ⟨(blockIndex 88), (blockIndex 297), mark88, mark297, template199, [
       (EN.Certificate.SharedKeys.v36446, maskMove401), (EN.Certificate.SharedKeys.v36715,
       maskMove776)]⟩,
     ⟨(blockIndex 88), (blockIndex 302), mark88, mark302, template199, [
       (EN.Certificate.SharedKeys.v36449, maskMove401), (EN.Certificate.SharedKeys.v36719,
       maskMove776)]⟩,
     ⟨(blockIndex 88), (blockIndex 303), mark88, mark303, template199, [
       (EN.Certificate.SharedKeys.v36452, maskMove401), (EN.Certificate.SharedKeys.v36722,
       maskMove776)]⟩,
     ⟨(blockIndex 88), (blockIndex 305), mark88, mark305, template200, [
       (EN.Certificate.SharedKeys.v36525, maskMove403), (EN.Certificate.SharedKeys.v36732,
       maskMove779)]⟩,
     ⟨(blockIndex 88), (blockIndex 306), mark88, mark306, template200, [
       (EN.Certificate.SharedKeys.v36544, maskMove403), (EN.Certificate.SharedKeys.v36739,
       maskMove779)]⟩,
     ⟨(blockIndex 88), (blockIndex 307), mark88, mark307, template200, [
       (EN.Certificate.SharedKeys.v36562, maskMove403), (EN.Certificate.SharedKeys.v36745,
       maskMove779)]⟩,
     ⟨(blockIndex 88), (blockIndex 309), mark88, mark309, template200, [
       (EN.Certificate.SharedKeys.v36535, maskMove403), (EN.Certificate.SharedKeys.v36732,
       maskMove781)]⟩,
     ⟨(blockIndex 88), (blockIndex 310), mark88, mark310, template200, [
       (EN.Certificate.SharedKeys.v36568, maskMove403), (EN.Certificate.SharedKeys.v36752,
       maskMove779)]⟩,
     ⟨(blockIndex 88), (blockIndex 311), mark88, mark311, template200, [
       (EN.Certificate.SharedKeys.v36579, maskMove403), (EN.Certificate.SharedKeys.v36757,
       maskMove779)]⟩,
     ⟨(blockIndex 88), (blockIndex 313), mark88, mark313, template200, [
       (EN.Certificate.SharedKeys.v36582, maskMove403), (EN.Certificate.SharedKeys.v36752,
       maskMove781)]⟩,
     ⟨(blockIndex 88), (blockIndex 314), mark88, mark314, template200, [
       (EN.Certificate.SharedKeys.v36585, maskMove403), (EN.Certificate.SharedKeys.v36757,
       maskMove781)]⟩,
     ⟨(blockIndex 88), (blockIndex 327), mark88, mark327, template201, [
       (EN.Certificate.SharedKeys.v36636, maskMove419), (EN.Certificate.SharedKeys.v36765,
       maskMove801)]⟩,
     ⟨(blockIndex 88), (blockIndex 328), mark88, mark328, template201, [
       (EN.Certificate.SharedKeys.v36656, maskMove419), (EN.Certificate.SharedKeys.v36772,
       maskMove801)]⟩,
     ⟨(blockIndex 88), (blockIndex 329), mark88, mark329, template201, [
       (EN.Certificate.SharedKeys.v36671, maskMove419), (EN.Certificate.SharedKeys.v36777,
       maskMove801)]⟩,
     ⟨(blockIndex 88), (blockIndex 331), mark88, mark331, template201, [
       (EN.Certificate.SharedKeys.v36647, maskMove419), (EN.Certificate.SharedKeys.v36765,
       maskMove803)]⟩,
     ⟨(blockIndex 88), (blockIndex 336), mark88, mark336, template201, [
       (EN.Certificate.SharedKeys.v36674, maskMove419), (EN.Certificate.SharedKeys.v36772,
       maskMove806)]⟩,
     ⟨(blockIndex 88), (blockIndex 337), mark88, mark337, template201, [
       (EN.Certificate.SharedKeys.v36677, maskMove419), (EN.Certificate.SharedKeys.v36777,
       maskMove806)]⟩,
     ⟨(blockIndex 132), (blockIndex 132), mark132, mark132, template210, [
       (EN.Certificate.SharedKeys.v23928, maskMove264), (EN.Certificate.SharedKeys.v40341,
       maskMove632)]⟩,
     ⟨(blockIndex 132), (blockIndex 133), mark132, mark133, template210, [
       (EN.Certificate.SharedKeys.v23919, maskMove264), (EN.Certificate.SharedKeys.v40342,
       maskMove632)]⟩,
     ⟨(blockIndex 132), (blockIndex 135), mark132, mark135, template210, [
       (EN.Certificate.SharedKeys.v23929, maskMove264), (EN.Certificate.SharedKeys.v40343,
       maskMove632)]⟩,
     ⟨(blockIndex 132), (blockIndex 139), mark132, mark139, template210, [
       (EN.Certificate.SharedKeys.v23926, maskMove265), (EN.Certificate.SharedKeys.v40345,
       maskMove633)]⟩,
     ⟨(blockIndex 132), (blockIndex 141), mark132, mark141, template211, [
       (EN.Certificate.SharedKeys.v33867, maskMove266), (EN.Certificate.SharedKeys.v40411,
       maskMove634)]⟩,
     ⟨(blockIndex 132), (blockIndex 142), mark132, mark142, template211, [
       (EN.Certificate.SharedKeys.v33839, maskMove266), (EN.Certificate.SharedKeys.v40413,
       maskMove634)]⟩] (by checked_rfl)

end Representatives4448

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4480


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 132), (blockIndex 144), mark132, mark144, template211, [
      (EN.Certificate.SharedKeys.v33868, maskMove266), (EN.Certificate.SharedKeys.v40414,
      maskMove634)]⟩,
     ⟨(blockIndex 132), (blockIndex 145), mark132, mark145, template211, [
       (EN.Certificate.SharedKeys.v33869, maskMove266), (EN.Certificate.SharedKeys.v40412,
       maskMove634)]⟩,
     ⟨(blockIndex 132), (blockIndex 146), mark132, mark146, template211, [
       (EN.Certificate.SharedKeys.v33849, maskMove266), (EN.Certificate.SharedKeys.v40415,
       maskMove634)]⟩,
     ⟨(blockIndex 132), (blockIndex 148), mark132, mark148, template211, [
       (EN.Certificate.SharedKeys.v33870, maskMove266), (EN.Certificate.SharedKeys.v40416,
       maskMove634)]⟩,
     ⟨(blockIndex 132), (blockIndex 149), mark132, mark149, template211, [
       (EN.Certificate.SharedKeys.v33857, maskMove266), (EN.Certificate.SharedKeys.v40418,
       maskMove634)]⟩,
     ⟨(blockIndex 132), (blockIndex 161), mark132, mark161, template212, [
       (EN.Certificate.SharedKeys.v37511, maskMove275), (EN.Certificate.SharedKeys.v40584,
       maskMove643)]⟩,
     ⟨(blockIndex 132), (blockIndex 162), mark132, mark162, template212, [
       (EN.Certificate.SharedKeys.v37512, maskMove275), (EN.Certificate.SharedKeys.v40586,
       maskMove643)]⟩,
     ⟨(blockIndex 132), (blockIndex 164), mark132, mark164, template212, [
       (EN.Certificate.SharedKeys.v37514, maskMove275), (EN.Certificate.SharedKeys.v40587,
       maskMove643)]⟩,
     ⟨(blockIndex 132), (blockIndex 165), mark132, mark165, template212, [
       (EN.Certificate.SharedKeys.v37513, maskMove275), (EN.Certificate.SharedKeys.v40585,
       maskMove643)]⟩,
     ⟨(blockIndex 132), (blockIndex 170), mark132, mark170, template212, [
       (EN.Certificate.SharedKeys.v37515, maskMove275), (EN.Certificate.SharedKeys.v40589,
       maskMove643)]⟩,
     ⟨(blockIndex 132), (blockIndex 215), mark132, mark215, template213, [
       (EN.Certificate.SharedKeys.v31540, maskMove321), (EN.Certificate.SharedKeys.v42058,
       maskMove682)]⟩,
     ⟨(blockIndex 132), (blockIndex 216), mark132, mark216, template213, [
       (EN.Certificate.SharedKeys.v31522, maskMove321), (EN.Certificate.SharedKeys.v42059,
       maskMove682)]⟩,
     ⟨(blockIndex 132), (blockIndex 217), mark132, mark217, template213, [
       (EN.Certificate.SharedKeys.v31536, maskMove321), (EN.Certificate.SharedKeys.v42060,
       maskMove681)]⟩,
     ⟨(blockIndex 132), (blockIndex 218), mark132, mark218, template213, [
       (EN.Certificate.SharedKeys.v31536, maskMove322), (EN.Certificate.SharedKeys.v42060,
       maskMove682)]⟩,
     ⟨(blockIndex 132), (blockIndex 222), mark132, mark222, template213, [
       (EN.Certificate.SharedKeys.v31529, maskMove321), (EN.Certificate.SharedKeys.v42062,
       maskMove681)]⟩,
     ⟨(blockIndex 132), (blockIndex 223), mark132, mark223, template213, [
       (EN.Certificate.SharedKeys.v31539, maskMove322), (EN.Certificate.SharedKeys.v42063,
       maskMove681)]⟩,
     ⟨(blockIndex 132), (blockIndex 224), mark132, mark224, template214, [
       (EN.Certificate.SharedKeys.v39335, maskMove324), (EN.Certificate.SharedKeys.v42132,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 225), mark132, mark225, template214, [
       (EN.Certificate.SharedKeys.v39275, maskMove324), (EN.Certificate.SharedKeys.v42134,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 226), mark132, mark226, template214, [
       (EN.Certificate.SharedKeys.v39313, maskMove324), (EN.Certificate.SharedKeys.v42135,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 227), mark132, mark227, template214, [
       (EN.Certificate.SharedKeys.v39331, maskMove324), (EN.Certificate.SharedKeys.v42136,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 228), mark132, mark228, template214, [
       (EN.Certificate.SharedKeys.v39336, maskMove324), (EN.Certificate.SharedKeys.v42133,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 229), mark132, mark229, template214, [
       (EN.Certificate.SharedKeys.v39286, maskMove324), (EN.Certificate.SharedKeys.v42137,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 230), mark132, mark230, template214, [
       (EN.Certificate.SharedKeys.v39320, maskMove324), (EN.Certificate.SharedKeys.v42138,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 231), mark132, mark231, template214, [
       (EN.Certificate.SharedKeys.v39337, maskMove324), (EN.Certificate.SharedKeys.v42139,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 232), mark132, mark232, template214, [
       (EN.Certificate.SharedKeys.v39296, maskMove324), (EN.Certificate.SharedKeys.v42141,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 233), mark132, mark233, template214, [
       (EN.Certificate.SharedKeys.v39338, maskMove324), (EN.Certificate.SharedKeys.v42142,
       maskMove683)]⟩,
     ⟨(blockIndex 132), (blockIndex 244), mark132, mark244, template215, [
       (EN.Certificate.SharedKeys.v41491, maskMove332), (EN.Certificate.SharedKeys.v42389,
       maskMove689)]⟩,
     ⟨(blockIndex 132), (blockIndex 245), mark132, mark245, template215, [
       (EN.Certificate.SharedKeys.v41493, maskMove332), (EN.Certificate.SharedKeys.v42391,
       maskMove689)]⟩,
     ⟨(blockIndex 132), (blockIndex 246), mark132, mark246, template215, [
       (EN.Certificate.SharedKeys.v41494, maskMove332), (EN.Certificate.SharedKeys.v42392,
       maskMove689)]⟩,
     ⟨(blockIndex 132), (blockIndex 247), mark132, mark247, template215, [
       (EN.Certificate.SharedKeys.v41495, maskMove332), (EN.Certificate.SharedKeys.v42393,
       maskMove689)]⟩,
     ⟨(blockIndex 132), (blockIndex 248), mark132, mark248, template215, [
       (EN.Certificate.SharedKeys.v41492, maskMove332), (EN.Certificate.SharedKeys.v42390,
       maskMove689)]⟩,
     ⟨(blockIndex 132), (blockIndex 253), mark132, mark253, template215, [
       (EN.Certificate.SharedKeys.v41496, maskMove332), (EN.Certificate.SharedKeys.v42395,
       maskMove689)]⟩] (by checked_rfl)

end Representatives4480

namespace Representatives4512


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 132), (blockIndex 254), mark132, mark254, template215, [
      (EN.Certificate.SharedKeys.v41497, maskMove332), (EN.Certificate.SharedKeys.v42396,
      maskMove689)]⟩,
     ⟨(blockIndex 132), (blockIndex 295), mark132, mark295, template216, [
       (EN.Certificate.SharedKeys.v34421, maskMove434), (EN.Certificate.SharedKeys.v42936,
       maskMove823)]⟩,
     ⟨(blockIndex 132), (blockIndex 296), mark132, mark296, template216, [
       (EN.Certificate.SharedKeys.v34402, maskMove434), (EN.Certificate.SharedKeys.v42937,
       maskMove823)]⟩,
     ⟨(blockIndex 132), (blockIndex 298), mark132, mark298, template216, [
       (EN.Certificate.SharedKeys.v34418, maskMove434), (EN.Certificate.SharedKeys.v42938,
       maskMove823)]⟩,
     ⟨(blockIndex 132), (blockIndex 302), mark132, mark302, template216, [
       (EN.Certificate.SharedKeys.v34409, maskMove434), (EN.Certificate.SharedKeys.v42925,
       maskMove823)]⟩,
     ⟨(blockIndex 132), (blockIndex 304), mark132, mark304, template216, [
       (EN.Certificate.SharedKeys.v34420, maskMove434), (EN.Certificate.SharedKeys.v42932,
       maskMove823)]⟩,
     ⟨(blockIndex 132), (blockIndex 305), mark132, mark305, template217, [
       (EN.Certificate.SharedKeys.v40578, maskMove439), (EN.Certificate.SharedKeys.v42991,
       maskMove828)]⟩,
     ⟨(blockIndex 132), (blockIndex 306), mark132, mark306, template217, [
       (EN.Certificate.SharedKeys.v40557, maskMove439), (EN.Certificate.SharedKeys.v42992,
       maskMove828)]⟩,
     ⟨(blockIndex 132), (blockIndex 308), mark132, mark308, template217, [
       (EN.Certificate.SharedKeys.v40576, maskMove439), (EN.Certificate.SharedKeys.v42993,
       maskMove828)]⟩,
     ⟨(blockIndex 132), (blockIndex 309), mark132, mark309, template217, [
       (EN.Certificate.SharedKeys.v40579, maskMove439), (EN.Certificate.SharedKeys.v42957,
       maskMove828)]⟩,
     ⟨(blockIndex 132), (blockIndex 310), mark132, mark310, template217, [
       (EN.Certificate.SharedKeys.v40566, maskMove439), (EN.Certificate.SharedKeys.v42994,
       maskMove828)]⟩,
     ⟨(blockIndex 132), (blockIndex 312), mark132, mark312, template217, [
       (EN.Certificate.SharedKeys.v40580, maskMove439), (EN.Certificate.SharedKeys.v42995,
       maskMove828)]⟩,
     ⟨(blockIndex 132), (blockIndex 313), mark132, mark313, template217, [
       (EN.Certificate.SharedKeys.v40567, maskMove441), (EN.Certificate.SharedKeys.v42975,
       maskMove828)]⟩,
     ⟨(blockIndex 132), (blockIndex 315), mark132, mark315, template217, [
       (EN.Certificate.SharedKeys.v40581, maskMove439), (EN.Certificate.SharedKeys.v42985,
       maskMove828)]⟩,
     ⟨(blockIndex 132), (blockIndex 327), mark132, mark327, template218, [
       (EN.Certificate.SharedKeys.v42895, maskMove459), (EN.Certificate.SharedKeys.v43050,
       maskMove845)]⟩,
     ⟨(blockIndex 132), (blockIndex 328), mark132, mark328, template218, [
       (EN.Certificate.SharedKeys.v42897, maskMove459), (EN.Certificate.SharedKeys.v43051,
       maskMove845)]⟩,
     ⟨(blockIndex 132), (blockIndex 330), mark132, mark330, template218, [
       (EN.Certificate.SharedKeys.v42898, maskMove459), (EN.Certificate.SharedKeys.v43052,
       maskMove845)]⟩,
     ⟨(blockIndex 132), (blockIndex 331), mark132, mark331, template218, [
       (EN.Certificate.SharedKeys.v42896, maskMove459), (EN.Certificate.SharedKeys.v43023,
       maskMove845)]⟩,
     ⟨(blockIndex 132), (blockIndex 336), mark132, mark336, template218, [
       (EN.Certificate.SharedKeys.v42899, maskMove459), (EN.Certificate.SharedKeys.v43039,
       maskMove845)]⟩,
     ⟨(blockIndex 132), (blockIndex 338), mark132, mark338, template218, [
       (EN.Certificate.SharedKeys.v42900, maskMove459), (EN.Certificate.SharedKeys.v43046,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 133), mark133, mark133, template210, [
       (EN.Certificate.SharedKeys.v23913, maskMove264), (EN.Certificate.SharedKeys.v40346,
       maskMove632)]⟩,
     ⟨(blockIndex 133), (blockIndex 134), mark133, mark134, template210, [
       (EN.Certificate.SharedKeys.v23916, maskMove264), (EN.Certificate.SharedKeys.v40347,
       maskMove632)]⟩,
     ⟨(blockIndex 133), (blockIndex 135), mark133, mark135, template210, [
       (EN.Certificate.SharedKeys.v23920, maskMove264), (EN.Certificate.SharedKeys.v40348,
       maskMove632)]⟩,
     ⟨(blockIndex 133), (blockIndex 136), mark133, mark136, template210, [
       (EN.Certificate.SharedKeys.v23914, maskMove264), (EN.Certificate.SharedKeys.v40349,
       maskMove632)]⟩,
     ⟨(blockIndex 133), (blockIndex 137), mark133, mark137, template210, [
       (EN.Certificate.SharedKeys.v23917, maskMove264), (EN.Certificate.SharedKeys.v40350,
       maskMove632)]⟩,
     ⟨(blockIndex 133), (blockIndex 138), mark133, mark138, template210, [
       (EN.Certificate.SharedKeys.v23921, maskMove264), (EN.Certificate.SharedKeys.v40351,
       maskMove632)]⟩,
     ⟨(blockIndex 133), (blockIndex 139), mark133, mark139, template210, [
       (EN.Certificate.SharedKeys.v23915, maskMove265), (EN.Certificate.SharedKeys.v40353,
       maskMove633)]⟩,
     ⟨(blockIndex 133), (blockIndex 140), mark133, mark140, template210, [
       (EN.Certificate.SharedKeys.v23918, maskMove265), (EN.Certificate.SharedKeys.v40354,
       maskMove633)]⟩,
     ⟨(blockIndex 133), (blockIndex 141), mark133, mark141, template211, [
       (EN.Certificate.SharedKeys.v33839, maskMove266), (EN.Certificate.SharedKeys.v40413,
       maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 142), mark133, mark142, template211, [
       (EN.Certificate.SharedKeys.v33831, maskMove266), (EN.Certificate.SharedKeys.v40428,
       maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 143), mark133, mark143, template211, [
       (EN.Certificate.SharedKeys.v33835, maskMove266), (EN.Certificate.SharedKeys.v40429,
       maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 144), mark133, mark144, template211, [
       (EN.Certificate.SharedKeys.v33840, maskMove266), (EN.Certificate.SharedKeys.v40430,
       maskMove634)]⟩] (by checked_rfl)

end Representatives4512

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4544


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 145), mark133, mark145, template211, [
      (EN.Certificate.SharedKeys.v33841, maskMove266), (EN.Certificate.SharedKeys.v40421,
      maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 146), mark133, mark146, template211, [
       (EN.Certificate.SharedKeys.v33832, maskMove266), (EN.Certificate.SharedKeys.v40431,
       maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 147), mark133, mark147, template211, [
       (EN.Certificate.SharedKeys.v33836, maskMove266), (EN.Certificate.SharedKeys.v40432,
       maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 148), mark133, mark148, template211, [
       (EN.Certificate.SharedKeys.v33842, maskMove266), (EN.Certificate.SharedKeys.v40433,
       maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 149), mark133, mark149, template211, [
       (EN.Certificate.SharedKeys.v33833, maskMove266), (EN.Certificate.SharedKeys.v40435,
       maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 150), mark133, mark150, template211, [
       (EN.Certificate.SharedKeys.v33837, maskMove266), (EN.Certificate.SharedKeys.v40436,
       maskMove634)]⟩,
     ⟨(blockIndex 133), (blockIndex 151), mark133, mark151, template219, [
       (EN.Certificate.SharedKeys.v33849, maskMove270), (EN.Certificate.SharedKeys.v40415,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 152), mark133, mark152, template219, [
       (EN.Certificate.SharedKeys.v33843, maskMove270), (EN.Certificate.SharedKeys.v40445,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 153), mark133, mark153, template219, [
       (EN.Certificate.SharedKeys.v33846, maskMove270), (EN.Certificate.SharedKeys.v40446,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 154), mark133, mark154, template219, [
       (EN.Certificate.SharedKeys.v33852, maskMove270), (EN.Certificate.SharedKeys.v40447,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 155), mark133, mark155, template219, [
       (EN.Certificate.SharedKeys.v33832, maskMove270), (EN.Certificate.SharedKeys.v40431,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 156), mark133, mark156, template219, [
       (EN.Certificate.SharedKeys.v33836, maskMove271), (EN.Certificate.SharedKeys.v40432,
       maskMove639)]⟩,
     ⟨(blockIndex 133), (blockIndex 157), mark133, mark157, template219, [
       (EN.Certificate.SharedKeys.v33850, maskMove270), (EN.Certificate.SharedKeys.v40440,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 158), mark133, mark158, template219, [
       (EN.Certificate.SharedKeys.v33851, maskMove270), (EN.Certificate.SharedKeys.v40423,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 159), mark133, mark159, template219, [
       (EN.Certificate.SharedKeys.v33844, maskMove270), (EN.Certificate.SharedKeys.v40449,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 160), mark133, mark160, template219, [
       (EN.Certificate.SharedKeys.v33847, maskMove270), (EN.Certificate.SharedKeys.v40450,
       maskMove638)]⟩,
     ⟨(blockIndex 133), (blockIndex 161), mark133, mark161, template212, [
       (EN.Certificate.SharedKeys.v37512, maskMove275), (EN.Certificate.SharedKeys.v40586,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 162), mark133, mark162, template212, [
       (EN.Certificate.SharedKeys.v37517, maskMove275), (EN.Certificate.SharedKeys.v40600,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 163), mark133, mark163, template212, [
       (EN.Certificate.SharedKeys.v37518, maskMove275), (EN.Certificate.SharedKeys.v40601,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 164), mark133, mark164, template212, [
       (EN.Certificate.SharedKeys.v37520, maskMove275), (EN.Certificate.SharedKeys.v40602,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 165), mark133, mark165, template212, [
       (EN.Certificate.SharedKeys.v37519, maskMove275), (EN.Certificate.SharedKeys.v40592,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 166), mark133, mark166, template212, [
       (EN.Certificate.SharedKeys.v37521, maskMove275), (EN.Certificate.SharedKeys.v40603,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 167), mark133, mark167, template212, [
       (EN.Certificate.SharedKeys.v37522, maskMove275), (EN.Certificate.SharedKeys.v40604,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 168), mark133, mark168, template212, [
       (EN.Certificate.SharedKeys.v37524, maskMove275), (EN.Certificate.SharedKeys.v40605,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 169), mark133, mark169, template212, [
       (EN.Certificate.SharedKeys.v37523, maskMove275), (EN.Certificate.SharedKeys.v40595,
       maskMove645)]⟩,
     ⟨(blockIndex 133), (blockIndex 170), mark133, mark170, template212, [
       (EN.Certificate.SharedKeys.v37525, maskMove275), (EN.Certificate.SharedKeys.v40607,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 171), mark133, mark171, template212, [
       (EN.Certificate.SharedKeys.v37527, maskMove275), (EN.Certificate.SharedKeys.v40608,
       maskMove643)]⟩,
     ⟨(blockIndex 133), (blockIndex 216), mark133, mark216, template213, [
       (EN.Certificate.SharedKeys.v31516, maskMove321), (EN.Certificate.SharedKeys.v42064,
       maskMove682)]⟩,
     ⟨(blockIndex 133), (blockIndex 217), mark133, mark217, template213, [
       (EN.Certificate.SharedKeys.v31519, maskMove321), (EN.Certificate.SharedKeys.v42065,
       maskMove681)]⟩,
     ⟨(blockIndex 133), (blockIndex 218), mark133, mark218, template213, [
       (EN.Certificate.SharedKeys.v31519, maskMove322), (EN.Certificate.SharedKeys.v42065,
       maskMove682)]⟩,
     ⟨(blockIndex 133), (blockIndex 219), mark133, mark219, template213, [
       (EN.Certificate.SharedKeys.v31517, maskMove321), (EN.Certificate.SharedKeys.v42066,
       maskMove682)]⟩,
     ⟨(blockIndex 133), (blockIndex 220), mark133, mark220, template213, [
       (EN.Certificate.SharedKeys.v31520, maskMove321), (EN.Certificate.SharedKeys.v42067,
       maskMove681)]⟩] (by checked_rfl)

end Representatives4544

namespace Representatives4576


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 221), mark133, mark221, template213, [
      (EN.Certificate.SharedKeys.v31520, maskMove322), (EN.Certificate.SharedKeys.v42067,
      maskMove682)]⟩,
     ⟨(blockIndex 133), (blockIndex 222), mark133, mark222, template213, [
       (EN.Certificate.SharedKeys.v31518, maskMove321), (EN.Certificate.SharedKeys.v42069,
       maskMove681)]⟩,
     ⟨(blockIndex 133), (blockIndex 223), mark133, mark223, template213, [
       (EN.Certificate.SharedKeys.v31521, maskMove322), (EN.Certificate.SharedKeys.v42070,
       maskMove681)]⟩,
     ⟨(blockIndex 133), (blockIndex 224), mark133, mark224, template214, [
       (EN.Certificate.SharedKeys.v39275, maskMove324), (EN.Certificate.SharedKeys.v42134,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 225), mark133, mark225, template214, [
       (EN.Certificate.SharedKeys.v39267, maskMove324), (EN.Certificate.SharedKeys.v42157,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 226), mark133, mark226, template214, [
       (EN.Certificate.SharedKeys.v39271, maskMove324), (EN.Certificate.SharedKeys.v42158,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 227), mark133, mark227, template214, [
       (EN.Certificate.SharedKeys.v39274, maskMove324), (EN.Certificate.SharedKeys.v42159,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 228), mark133, mark228, template214, [
       (EN.Certificate.SharedKeys.v39276, maskMove324), (EN.Certificate.SharedKeys.v42146,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 229), mark133, mark229, template214, [
       (EN.Certificate.SharedKeys.v39268, maskMove324), (EN.Certificate.SharedKeys.v42160,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 230), mark133, mark230, template214, [
       (EN.Certificate.SharedKeys.v39272, maskMove324), (EN.Certificate.SharedKeys.v42161,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 231), mark133, mark231, template214, [
       (EN.Certificate.SharedKeys.v39277, maskMove324), (EN.Certificate.SharedKeys.v42162,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 232), mark133, mark232, template214, [
       (EN.Certificate.SharedKeys.v39269, maskMove324), (EN.Certificate.SharedKeys.v42164,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 233), mark133, mark233, template214, [
       (EN.Certificate.SharedKeys.v39278, maskMove324), (EN.Certificate.SharedKeys.v42165,
       maskMove683)]⟩,
     ⟨(blockIndex 133), (blockIndex 234), mark133, mark234, template220, [
       (EN.Certificate.SharedKeys.v39286, maskMove329), (EN.Certificate.SharedKeys.v42137,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 235), mark133, mark235, template220, [
       (EN.Certificate.SharedKeys.v39279, maskMove329), (EN.Certificate.SharedKeys.v42187,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 236), mark133, mark236, template220, [
       (EN.Certificate.SharedKeys.v39283, maskMove329), (EN.Certificate.SharedKeys.v42188,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 237), mark133, mark237, template220, [
       (EN.Certificate.SharedKeys.v39288, maskMove329), (EN.Certificate.SharedKeys.v42189,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 238), mark133, mark238, template220, [
       (EN.Certificate.SharedKeys.v39268, maskMove329), (EN.Certificate.SharedKeys.v42160,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 239), mark133, mark239, template220, [
       (EN.Certificate.SharedKeys.v39282, maskMove329), (EN.Certificate.SharedKeys.v42170,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 240), mark133, mark240, template220, [
       (EN.Certificate.SharedKeys.v39285, maskMove329), (EN.Certificate.SharedKeys.v42179,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 241), mark133, mark241, template220, [
       (EN.Certificate.SharedKeys.v39287, maskMove329), (EN.Certificate.SharedKeys.v42149,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 242), mark133, mark242, template220, [
       (EN.Certificate.SharedKeys.v39280, maskMove329), (EN.Certificate.SharedKeys.v42191,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 243), mark133, mark243, template220, [
       (EN.Certificate.SharedKeys.v39289, maskMove329), (EN.Certificate.SharedKeys.v42192,
       maskMove686)]⟩,
     ⟨(blockIndex 133), (blockIndex 244), mark133, mark244, template215, [
       (EN.Certificate.SharedKeys.v41493, maskMove332), (EN.Certificate.SharedKeys.v42391,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 245), mark133, mark245, template215, [
       (EN.Certificate.SharedKeys.v41512, maskMove332), (EN.Certificate.SharedKeys.v42412,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 246), mark133, mark246, template215, [
       (EN.Certificate.SharedKeys.v41513, maskMove332), (EN.Certificate.SharedKeys.v42413,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 247), mark133, mark247, template215, [
       (EN.Certificate.SharedKeys.v41514, maskMove332), (EN.Certificate.SharedKeys.v42414,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 248), mark133, mark248, template215, [
       (EN.Certificate.SharedKeys.v41501, maskMove332), (EN.Certificate.SharedKeys.v42400,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 249), mark133, mark249, template215, [
       (EN.Certificate.SharedKeys.v41515, maskMove332), (EN.Certificate.SharedKeys.v42415,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 250), mark133, mark250, template215, [
       (EN.Certificate.SharedKeys.v41516, maskMove332), (EN.Certificate.SharedKeys.v42416,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 251), mark133, mark251, template215, [
       (EN.Certificate.SharedKeys.v41517, maskMove332), (EN.Certificate.SharedKeys.v42417,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 252), mark133, mark252, template215, [
       (EN.Certificate.SharedKeys.v41505, maskMove333), (EN.Certificate.SharedKeys.v42404,
       maskMove690)]⟩] (by checked_rfl)

end Representatives4576

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4608


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 253), mark133, mark253, template215, [
      (EN.Certificate.SharedKeys.v41518, maskMove332), (EN.Certificate.SharedKeys.v42419,
      maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 254), mark133, mark254, template215, [
       (EN.Certificate.SharedKeys.v41519, maskMove332), (EN.Certificate.SharedKeys.v42420,
       maskMove689)]⟩,
     ⟨(blockIndex 133), (blockIndex 256), mark133, mark256, template221, [
       (EN.Certificate.SharedKeys.v31530, maskMove421), (EN.Certificate.SharedKeys.v42071,
       maskMove809)]⟩,
     ⟨(blockIndex 133), (blockIndex 258), mark133, mark258, template221, [
       (EN.Certificate.SharedKeys.v31533, maskMove421), (EN.Certificate.SharedKeys.v42072,
       maskMove810)]⟩,
     ⟨(blockIndex 133), (blockIndex 259), mark133, mark259, template221, [
       (EN.Certificate.SharedKeys.v31531, maskMove421), (EN.Certificate.SharedKeys.v42073,
       maskMove809)]⟩,
     ⟨(blockIndex 133), (blockIndex 261), mark133, mark261, template221, [
       (EN.Certificate.SharedKeys.v31534, maskMove421), (EN.Certificate.SharedKeys.v42074,
       maskMove809)]⟩,
     ⟨(blockIndex 133), (blockIndex 262), mark133, mark262, template221, [
       (EN.Certificate.SharedKeys.v31525, maskMove421), (EN.Certificate.SharedKeys.v42076,
       maskMove809)]⟩,
     ⟨(blockIndex 133), (blockIndex 263), mark133, mark263, template221, [
       (EN.Certificate.SharedKeys.v31535, maskMove421), (EN.Certificate.SharedKeys.v42077,
       maskMove809)]⟩,
     ⟨(blockIndex 133), (blockIndex 264), mark133, mark264, template222, [
       (EN.Certificate.SharedKeys.v39313, maskMove422), (EN.Certificate.SharedKeys.v42135,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 265), mark133, mark265, template222, [
       (EN.Certificate.SharedKeys.v39309, maskMove422), (EN.Certificate.SharedKeys.v42168,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 266), mark133, mark266, template222, [
       (EN.Certificate.SharedKeys.v39271, maskMove422), (EN.Certificate.SharedKeys.v42158,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 267), mark133, mark267, template222, [
       (EN.Certificate.SharedKeys.v39312, maskMove422), (EN.Certificate.SharedKeys.v42169,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 268), mark133, mark268, template222, [
       (EN.Certificate.SharedKeys.v39314, maskMove422), (EN.Certificate.SharedKeys.v42147,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 269), mark133, mark269, template222, [
       (EN.Certificate.SharedKeys.v39310, maskMove422), (EN.Certificate.SharedKeys.v42171,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 270), mark133, mark270, template222, [
       (EN.Certificate.SharedKeys.v39282, maskMove422), (EN.Certificate.SharedKeys.v42170,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 271), mark133, mark271, template222, [
       (EN.Certificate.SharedKeys.v39315, maskMove422), (EN.Certificate.SharedKeys.v42172,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 272), mark133, mark272, template222, [
       (EN.Certificate.SharedKeys.v39292, maskMove422), (EN.Certificate.SharedKeys.v42174,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 273), mark133, mark273, template222, [
       (EN.Certificate.SharedKeys.v39316, maskMove422), (EN.Certificate.SharedKeys.v42175,
       maskMove811)]⟩,
     ⟨(blockIndex 133), (blockIndex 274), mark133, mark274, template223, [
       (EN.Certificate.SharedKeys.v39320, maskMove425), (EN.Certificate.SharedKeys.v42138,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 275), mark133, mark275, template223, [
       (EN.Certificate.SharedKeys.v39317, maskMove425), (EN.Certificate.SharedKeys.v42195,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 276), mark133, mark276, template223, [
       (EN.Certificate.SharedKeys.v39283, maskMove425), (EN.Certificate.SharedKeys.v42188,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 277), mark133, mark277, template223, [
       (EN.Certificate.SharedKeys.v39322, maskMove425), (EN.Certificate.SharedKeys.v42196,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 278), mark133, mark278, template223, [
       (EN.Certificate.SharedKeys.v39310, maskMove425), (EN.Certificate.SharedKeys.v42171,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 279), mark133, mark279, template223, [
       (EN.Certificate.SharedKeys.v39272, maskMove425), (EN.Certificate.SharedKeys.v42161,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 280), mark133, mark280, template223, [
       (EN.Certificate.SharedKeys.v39319, maskMove425), (EN.Certificate.SharedKeys.v42180,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 281), mark133, mark281, template223, [
       (EN.Certificate.SharedKeys.v39321, maskMove425), (EN.Certificate.SharedKeys.v42150,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 282), mark133, mark282, template223, [
       (EN.Certificate.SharedKeys.v39293, maskMove425), (EN.Certificate.SharedKeys.v42198,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 283), mark133, mark283, template223, [
       (EN.Certificate.SharedKeys.v39323, maskMove425), (EN.Certificate.SharedKeys.v42199,
       maskMove814)]⟩,
     ⟨(blockIndex 133), (blockIndex 284), mark133, mark284, template224, [
       (EN.Certificate.SharedKeys.v41494, maskMove428), (EN.Certificate.SharedKeys.v42392,
       maskMove817)]⟩,
     ⟨(blockIndex 133), (blockIndex 285), mark133, mark285, template224, [
       (EN.Certificate.SharedKeys.v41522, maskMove428), (EN.Certificate.SharedKeys.v42423,
       maskMove817)]⟩,
     ⟨(blockIndex 133), (blockIndex 286), mark133, mark286, template224, [
       (EN.Certificate.SharedKeys.v41513, maskMove428), (EN.Certificate.SharedKeys.v42413,
       maskMove817)]⟩,
     ⟨(blockIndex 133), (blockIndex 287), mark133, mark287, template224, [
       (EN.Certificate.SharedKeys.v41523, maskMove428), (EN.Certificate.SharedKeys.v42424,
       maskMove817)]⟩] (by checked_rfl)

end Representatives4608

namespace Representatives4640


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 288), mark133, mark288, template224, [
      (EN.Certificate.SharedKeys.v41502, maskMove428), (EN.Certificate.SharedKeys.v42401,
      maskMove817)]⟩,
     ⟨(blockIndex 133), (blockIndex 289), mark133, mark289, template224, [
       (EN.Certificate.SharedKeys.v41524, maskMove428), (EN.Certificate.SharedKeys.v42425,
       maskMove817)]⟩,
     ⟨(blockIndex 133), (blockIndex 290), mark133, mark290, template224, [
       (EN.Certificate.SharedKeys.v41516, maskMove429), (EN.Certificate.SharedKeys.v42416,
       maskMove818)]⟩,
     ⟨(blockIndex 133), (blockIndex 291), mark133, mark291, template224, [
       (EN.Certificate.SharedKeys.v41525, maskMove428), (EN.Certificate.SharedKeys.v42426,
       maskMove817)]⟩,
     ⟨(blockIndex 133), (blockIndex 292), mark133, mark292, template224, [
       (EN.Certificate.SharedKeys.v41506, maskMove429), (EN.Certificate.SharedKeys.v42405,
       maskMove818)]⟩,
     ⟨(blockIndex 133), (blockIndex 293), mark133, mark293, template224, [
       (EN.Certificate.SharedKeys.v41526, maskMove428), (EN.Certificate.SharedKeys.v42428,
       maskMove817)]⟩,
     ⟨(blockIndex 133), (blockIndex 294), mark133, mark294, template224, [
       (EN.Certificate.SharedKeys.v41527, maskMove428), (EN.Certificate.SharedKeys.v42429,
       maskMove817)]⟩,
     ⟨(blockIndex 133), (blockIndex 295), mark133, mark295, template216, [
       (EN.Certificate.SharedKeys.v34402, maskMove434), (EN.Certificate.SharedKeys.v42937,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 296), mark133, mark296, template216, [
       (EN.Certificate.SharedKeys.v34391, maskMove434), (EN.Certificate.SharedKeys.v42940,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 297), mark133, mark297, template216, [
       (EN.Certificate.SharedKeys.v34395, maskMove434), (EN.Certificate.SharedKeys.v42941,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 298), mark133, mark298, template216, [
       (EN.Certificate.SharedKeys.v34399, maskMove434), (EN.Certificate.SharedKeys.v42942,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 299), mark133, mark299, template216, [
       (EN.Certificate.SharedKeys.v34392, maskMove434), (EN.Certificate.SharedKeys.v42943,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 300), mark133, mark300, template216, [
       (EN.Certificate.SharedKeys.v34396, maskMove434), (EN.Certificate.SharedKeys.v42944,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 301), mark133, mark301, template216, [
       (EN.Certificate.SharedKeys.v34400, maskMove434), (EN.Certificate.SharedKeys.v42945,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 302), mark133, mark302, template216, [
       (EN.Certificate.SharedKeys.v34393, maskMove434), (EN.Certificate.SharedKeys.v42926,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 303), mark133, mark303, template216, [
       (EN.Certificate.SharedKeys.v34397, maskMove434), (EN.Certificate.SharedKeys.v42927,
       maskMove824)]⟩,
     ⟨(blockIndex 133), (blockIndex 304), mark133, mark304, template216, [
       (EN.Certificate.SharedKeys.v34401, maskMove434), (EN.Certificate.SharedKeys.v42933,
       maskMove823)]⟩,
     ⟨(blockIndex 133), (blockIndex 305), mark133, mark305, template217, [
       (EN.Certificate.SharedKeys.v40557, maskMove439), (EN.Certificate.SharedKeys.v42992,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 306), mark133, mark306, template217, [
       (EN.Certificate.SharedKeys.v40550, maskMove439), (EN.Certificate.SharedKeys.v42997,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 307), mark133, mark307, template217, [
       (EN.Certificate.SharedKeys.v40553, maskMove439), (EN.Certificate.SharedKeys.v42998,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 308), mark133, mark308, template217, [
       (EN.Certificate.SharedKeys.v40556, maskMove439), (EN.Certificate.SharedKeys.v42999,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 309), mark133, mark309, template217, [
       (EN.Certificate.SharedKeys.v40557, maskMove441), (EN.Certificate.SharedKeys.v42958,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 310), mark133, mark310, template217, [
       (EN.Certificate.SharedKeys.v40551, maskMove439), (EN.Certificate.SharedKeys.v43000,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 311), mark133, mark311, template217, [
       (EN.Certificate.SharedKeys.v40554, maskMove439), (EN.Certificate.SharedKeys.v43001,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 312), mark133, mark312, template217, [
       (EN.Certificate.SharedKeys.v40558, maskMove439), (EN.Certificate.SharedKeys.v43002,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 313), mark133, mark313, template217, [
       (EN.Certificate.SharedKeys.v40551, maskMove441), (EN.Certificate.SharedKeys.v42976,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 314), mark133, mark314, template217, [
       (EN.Certificate.SharedKeys.v40554, maskMove441), (EN.Certificate.SharedKeys.v42977,
       maskMove829)]⟩,
     ⟨(blockIndex 133), (blockIndex 315), mark133, mark315, template217, [
       (EN.Certificate.SharedKeys.v40558, maskMove441), (EN.Certificate.SharedKeys.v42986,
       maskMove828)]⟩,
     ⟨(blockIndex 133), (blockIndex 316), mark133, mark316, template225, [
       (EN.Certificate.SharedKeys.v40566, maskMove454), (EN.Certificate.SharedKeys.v42994,
       maskMove839)]⟩,
     ⟨(blockIndex 133), (blockIndex 317), mark133, mark317, template225, [
       (EN.Certificate.SharedKeys.v40559, maskMove454), (EN.Certificate.SharedKeys.v43009,
       maskMove839)]⟩,
     ⟨(blockIndex 133), (blockIndex 318), mark133, mark318, template225, [
       (EN.Certificate.SharedKeys.v40562, maskMove454), (EN.Certificate.SharedKeys.v43010,
       maskMove839)]⟩,
     ⟨(blockIndex 133), (blockIndex 319), mark133, mark319, template225, [
       (EN.Certificate.SharedKeys.v40568, maskMove454), (EN.Certificate.SharedKeys.v43011,
       maskMove839)]⟩] (by checked_rfl)

end Representatives4640

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4672


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 320), mark133, mark320, template225, [
      (EN.Certificate.SharedKeys.v40551, maskMove454), (EN.Certificate.SharedKeys.v43000,
      maskMove839)]⟩,
     ⟨(blockIndex 133), (blockIndex 321), mark133, mark321, template225, [
       (EN.Certificate.SharedKeys.v40554, maskMove455), (EN.Certificate.SharedKeys.v43001,
       maskMove840)]⟩,
     ⟨(blockIndex 133), (blockIndex 322), mark133, mark322, template225, [
       (EN.Certificate.SharedKeys.v40565, maskMove454), (EN.Certificate.SharedKeys.v43006,
       maskMove839)]⟩,
     ⟨(blockIndex 133), (blockIndex 323), mark133, mark323, template225, [
       (EN.Certificate.SharedKeys.v40567, maskMove454), (EN.Certificate.SharedKeys.v42960,
       maskMove839)]⟩,
     ⟨(blockIndex 133), (blockIndex 324), mark133, mark324, template225, [
       (EN.Certificate.SharedKeys.v40560, maskMove454), (EN.Certificate.SharedKeys.v42979,
       maskMove839)]⟩,
     ⟨(blockIndex 133), (blockIndex 325), mark133, mark325, template225, [
       (EN.Certificate.SharedKeys.v40563, maskMove454), (EN.Certificate.SharedKeys.v42980,
       maskMove840)]⟩,
     ⟨(blockIndex 133), (blockIndex 326), mark133, mark326, template225, [
       (EN.Certificate.SharedKeys.v40569, maskMove454), (EN.Certificate.SharedKeys.v42988,
       maskMove839)]⟩,
     ⟨(blockIndex 133), (blockIndex 327), mark133, mark327, template218, [
       (EN.Certificate.SharedKeys.v42897, maskMove459), (EN.Certificate.SharedKeys.v43051,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 328), mark133, mark328, template218, [
       (EN.Certificate.SharedKeys.v42902, maskMove459), (EN.Certificate.SharedKeys.v43054,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 329), mark133, mark329, template218, [
       (EN.Certificate.SharedKeys.v42903, maskMove459), (EN.Certificate.SharedKeys.v43055,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 330), mark133, mark330, template218, [
       (EN.Certificate.SharedKeys.v42904, maskMove459), (EN.Certificate.SharedKeys.v43056,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 331), mark133, mark331, template218, [
       (EN.Certificate.SharedKeys.v42897, maskMove461), (EN.Certificate.SharedKeys.v43024,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 332), mark133, mark332, template218, [
       (EN.Certificate.SharedKeys.v42905, maskMove459), (EN.Certificate.SharedKeys.v43057,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 333), mark133, mark333, template218, [
       (EN.Certificate.SharedKeys.v42906, maskMove459), (EN.Certificate.SharedKeys.v43058,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 334), mark133, mark334, template218, [
       (EN.Certificate.SharedKeys.v42907, maskMove459), (EN.Certificate.SharedKeys.v43059,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 335), mark133, mark335, template218, [
       (EN.Certificate.SharedKeys.v42899, maskMove465), (EN.Certificate.SharedKeys.v43026,
       maskMove847)]⟩,
     ⟨(blockIndex 133), (blockIndex 336), mark133, mark336, template218, [
       (EN.Certificate.SharedKeys.v42905, maskMove461), (EN.Certificate.SharedKeys.v43040,
       maskMove845)]⟩,
     ⟨(blockIndex 133), (blockIndex 337), mark133, mark337, template218, [
       (EN.Certificate.SharedKeys.v42906, maskMove461), (EN.Certificate.SharedKeys.v43041,
       maskMove846)]⟩,
     ⟨(blockIndex 133), (blockIndex 338), mark133, mark338, template218, [
       (EN.Certificate.SharedKeys.v42907, maskMove461), (EN.Certificate.SharedKeys.v43047,
       maskMove845)]⟩,
     ⟨(blockIndex 135), (blockIndex 135), mark135, mark135, template210, [
       (EN.Certificate.SharedKeys.v23930, maskMove264), (EN.Certificate.SharedKeys.v40355,
       maskMove632)]⟩,
     ⟨(blockIndex 135), (blockIndex 138), mark135, mark138, template210, [
       (EN.Certificate.SharedKeys.v23931, maskMove264), (EN.Certificate.SharedKeys.v40356,
       maskMove632)]⟩,
     ⟨(blockIndex 135), (blockIndex 139), mark135, mark139, template210, [
       (EN.Certificate.SharedKeys.v23927, maskMove265), (EN.Certificate.SharedKeys.v40358,
       maskMove633)]⟩,
     ⟨(blockIndex 135), (blockIndex 141), mark135, mark141, template211, [
       (EN.Certificate.SharedKeys.v33868, maskMove266), (EN.Certificate.SharedKeys.v40414,
       maskMove634)]⟩,
     ⟨(blockIndex 135), (blockIndex 142), mark135, mark142, template211, [
       (EN.Certificate.SharedKeys.v33840, maskMove266), (EN.Certificate.SharedKeys.v40430,
       maskMove634)]⟩,
     ⟨(blockIndex 135), (blockIndex 144), mark135, mark144, template211, [
       (EN.Certificate.SharedKeys.v33871, maskMove266), (EN.Certificate.SharedKeys.v40439,
       maskMove634)]⟩,
     ⟨(blockIndex 135), (blockIndex 145), mark135, mark145, template211, [
       (EN.Certificate.SharedKeys.v33872, maskMove266), (EN.Certificate.SharedKeys.v40422,
       maskMove634)]⟩,
     ⟨(blockIndex 135), (blockIndex 146), mark135, mark146, template211, [
       (EN.Certificate.SharedKeys.v33850, maskMove266), (EN.Certificate.SharedKeys.v40440,
       maskMove634)]⟩,
     ⟨(blockIndex 135), (blockIndex 148), mark135, mark148, template211, [
       (EN.Certificate.SharedKeys.v33873, maskMove266), (EN.Certificate.SharedKeys.v40441,
       maskMove634)]⟩,
     ⟨(blockIndex 135), (blockIndex 149), mark135, mark149, template211, [
       (EN.Certificate.SharedKeys.v33858, maskMove266), (EN.Certificate.SharedKeys.v40443,
       maskMove634)]⟩,
     ⟨(blockIndex 135), (blockIndex 151), mark135, mark151, template219, [
       (EN.Certificate.SharedKeys.v33870, maskMove270), (EN.Certificate.SharedKeys.v40416,
       maskMove638)]⟩,
     ⟨(blockIndex 135), (blockIndex 152), mark135, mark152, template219, [
       (EN.Certificate.SharedKeys.v33852, maskMove270), (EN.Certificate.SharedKeys.v40447,
       maskMove638)]⟩,
     ⟨(blockIndex 135), (blockIndex 154), mark135, mark154, template219, [
       (EN.Certificate.SharedKeys.v33876, maskMove270), (EN.Certificate.SharedKeys.v40453,
       maskMove638)]⟩] (by checked_rfl)

end Representatives4672

namespace Representatives4704


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 135), (blockIndex 155), mark135, mark155, template219, [
      (EN.Certificate.SharedKeys.v33842, maskMove270), (EN.Certificate.SharedKeys.v40433,
      maskMove638)]⟩,
     ⟨(blockIndex 135), (blockIndex 157), mark135, mark157, template219, [
       (EN.Certificate.SharedKeys.v33873, maskMove270), (EN.Certificate.SharedKeys.v40441,
       maskMove638)]⟩,
     ⟨(blockIndex 135), (blockIndex 158), mark135, mark158, template219, [
       (EN.Certificate.SharedKeys.v33875, maskMove270), (EN.Certificate.SharedKeys.v40424,
       maskMove638)]⟩,
     ⟨(blockIndex 135), (blockIndex 159), mark135, mark159, template219, [
       (EN.Certificate.SharedKeys.v33860, maskMove270), (EN.Certificate.SharedKeys.v40455,
       maskMove638)]⟩,
     ⟨(blockIndex 135), (blockIndex 161), mark135, mark161, template212, [
       (EN.Certificate.SharedKeys.v37514, maskMove275), (EN.Certificate.SharedKeys.v40587,
       maskMove643)]⟩,
     ⟨(blockIndex 135), (blockIndex 162), mark135, mark162, template212, [
       (EN.Certificate.SharedKeys.v37520, maskMove275), (EN.Certificate.SharedKeys.v40602,
       maskMove643)]⟩,
     ⟨(blockIndex 135), (blockIndex 164), mark135, mark164, template212, [
       (EN.Certificate.SharedKeys.v37535, maskMove275), (EN.Certificate.SharedKeys.v40611,
       maskMove643)]⟩,
     ⟨(blockIndex 135), (blockIndex 165), mark135, mark165, template212, [
       (EN.Certificate.SharedKeys.v37530, maskMove275), (EN.Certificate.SharedKeys.v40593,
       maskMove643)]⟩,
     ⟨(blockIndex 135), (blockIndex 166), mark135, mark166, template212, [
       (EN.Certificate.SharedKeys.v37524, maskMove277), (EN.Certificate.SharedKeys.v40605,
       maskMove645)]⟩,
     ⟨(blockIndex 135), (blockIndex 168), mark135, mark168, template212, [
       (EN.Certificate.SharedKeys.v37536, maskMove275), (EN.Certificate.SharedKeys.v40612,
       maskMove643)]⟩,
     ⟨(blockIndex 135), (blockIndex 169), mark135, mark169, template212, [
       (EN.Certificate.SharedKeys.v37532, maskMove277), (EN.Certificate.SharedKeys.v40596,
       maskMove645)]⟩,
     ⟨(blockIndex 135), (blockIndex 170), mark135, mark170, template212, [
       (EN.Certificate.SharedKeys.v37537, maskMove275), (EN.Certificate.SharedKeys.v40614,
       maskMove643)]⟩,
     ⟨(blockIndex 135), (blockIndex 217), mark135, mark217, template213, [
       (EN.Certificate.SharedKeys.v31533, maskMove321), (EN.Certificate.SharedKeys.v42072,
       maskMove682)]⟩,
     ⟨(blockIndex 135), (blockIndex 220), mark135, mark220, template213, [
       (EN.Certificate.SharedKeys.v31534, maskMove323), (EN.Certificate.SharedKeys.v42074,
       maskMove682)]⟩,
     ⟨(blockIndex 135), (blockIndex 222), mark135, mark222, template213, [
       (EN.Certificate.SharedKeys.v31527, maskMove321), (EN.Certificate.SharedKeys.v42078,
       maskMove682)]⟩,
     ⟨(blockIndex 135), (blockIndex 223), mark135, mark223, template213, [
       (EN.Certificate.SharedKeys.v31532, maskMove322), (EN.Certificate.SharedKeys.v42079,
       maskMove682)]⟩,
     ⟨(blockIndex 135), (blockIndex 224), mark135, mark224, template214, [
       (EN.Certificate.SharedKeys.v39331, maskMove324), (EN.Certificate.SharedKeys.v42136,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 225), mark135, mark225, template214, [
       (EN.Certificate.SharedKeys.v39274, maskMove324), (EN.Certificate.SharedKeys.v42159,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 226), mark135, mark226, template214, [
       (EN.Certificate.SharedKeys.v39312, maskMove324), (EN.Certificate.SharedKeys.v42169,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 227), mark135, mark227, template214, [
       (EN.Certificate.SharedKeys.v39330, maskMove324), (EN.Certificate.SharedKeys.v42178,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 228), mark135, mark228, template214, [
       (EN.Certificate.SharedKeys.v39332, maskMove324), (EN.Certificate.SharedKeys.v42148,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 229), mark135, mark229, template214, [
       (EN.Certificate.SharedKeys.v39285, maskMove324), (EN.Certificate.SharedKeys.v42179,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 230), mark135, mark230, template214, [
       (EN.Certificate.SharedKeys.v39319, maskMove324), (EN.Certificate.SharedKeys.v42180,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 231), mark135, mark231, template214, [
       (EN.Certificate.SharedKeys.v39333, maskMove324), (EN.Certificate.SharedKeys.v42181,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 232), mark135, mark232, template214, [
       (EN.Certificate.SharedKeys.v39295, maskMove324), (EN.Certificate.SharedKeys.v42183,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 233), mark135, mark233, template214, [
       (EN.Certificate.SharedKeys.v39334, maskMove324), (EN.Certificate.SharedKeys.v42184,
       maskMove683)]⟩,
     ⟨(blockIndex 135), (blockIndex 234), mark135, mark234, template220, [
       (EN.Certificate.SharedKeys.v39337, maskMove329), (EN.Certificate.SharedKeys.v42139,
       maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 235), mark135, mark235, template220, [
       (EN.Certificate.SharedKeys.v39288, maskMove329), (EN.Certificate.SharedKeys.v42189,
       maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 236), mark135, mark236, template220, [
       (EN.Certificate.SharedKeys.v39322, maskMove329), (EN.Certificate.SharedKeys.v42196,
       maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 237), mark135, mark237, template220, [
       (EN.Certificate.SharedKeys.v39342, maskMove329), (EN.Certificate.SharedKeys.v42202,
       maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 238), mark135, mark238, template220, [
       (EN.Certificate.SharedKeys.v39277, maskMove329), (EN.Certificate.SharedKeys.v42162,
       maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 239), mark135, mark239, template220, [
       (EN.Certificate.SharedKeys.v39315, maskMove329), (EN.Certificate.SharedKeys.v42172,
       maskMove686)]⟩] (by checked_rfl)

end Representatives4704

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4736


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 135), (blockIndex 240), mark135, mark240, template220, [
      (EN.Certificate.SharedKeys.v39333, maskMove329), (EN.Certificate.SharedKeys.v42181,
      maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 241), mark135, mark241, template220, [
       (EN.Certificate.SharedKeys.v39340, maskMove329), (EN.Certificate.SharedKeys.v42151,
       maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 242), mark135, mark242, template220, [
       (EN.Certificate.SharedKeys.v39298, maskMove329), (EN.Certificate.SharedKeys.v42204,
       maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 243), mark135, mark243, template220, [
       (EN.Certificate.SharedKeys.v39343, maskMove329), (EN.Certificate.SharedKeys.v42205,
       maskMove686)]⟩,
     ⟨(blockIndex 135), (blockIndex 244), mark135, mark244, template215, [
       (EN.Certificate.SharedKeys.v41495, maskMove332), (EN.Certificate.SharedKeys.v42393,
       maskMove689)]⟩,
     ⟨(blockIndex 135), (blockIndex 245), mark135, mark245, template215, [
       (EN.Certificate.SharedKeys.v41514, maskMove332), (EN.Certificate.SharedKeys.v42414,
       maskMove689)]⟩,
     ⟨(blockIndex 135), (blockIndex 246), mark135, mark246, template215, [
       (EN.Certificate.SharedKeys.v41523, maskMove332), (EN.Certificate.SharedKeys.v42424,
       maskMove689)]⟩,
     ⟨(blockIndex 135), (blockIndex 247), mark135, mark247, template215, [
       (EN.Certificate.SharedKeys.v41530, maskMove332), (EN.Certificate.SharedKeys.v42432,
       maskMove689)]⟩,
     ⟨(blockIndex 135), (blockIndex 248), mark135, mark248, template215, [
       (EN.Certificate.SharedKeys.v41503, maskMove332), (EN.Certificate.SharedKeys.v42402,
       maskMove689)]⟩,
     ⟨(blockIndex 135), (blockIndex 249), mark135, mark249, template215, [
       (EN.Certificate.SharedKeys.v41517, maskMove333), (EN.Certificate.SharedKeys.v42417,
       maskMove690)]⟩,
     ⟨(blockIndex 135), (blockIndex 250), mark135, mark250, template215, [
       (EN.Certificate.SharedKeys.v41525, maskMove333), (EN.Certificate.SharedKeys.v42426,
       maskMove690)]⟩,
     ⟨(blockIndex 135), (blockIndex 251), mark135, mark251, template215, [
       (EN.Certificate.SharedKeys.v41531, maskMove332), (EN.Certificate.SharedKeys.v42433,
       maskMove689)]⟩,
     ⟨(blockIndex 135), (blockIndex 252), mark135, mark252, template215, [
       (EN.Certificate.SharedKeys.v41507, maskMove333), (EN.Certificate.SharedKeys.v42406,
       maskMove690)]⟩,
     ⟨(blockIndex 135), (blockIndex 253), mark135, mark253, template215, [
       (EN.Certificate.SharedKeys.v41532, maskMove332), (EN.Certificate.SharedKeys.v42435,
       maskMove689)]⟩,
     ⟨(blockIndex 135), (blockIndex 254), mark135, mark254, template215, [
       (EN.Certificate.SharedKeys.v41533, maskMove332), (EN.Certificate.SharedKeys.v42436,
       maskMove689)]⟩,
     ⟨(blockIndex 135), (blockIndex 295), mark135, mark295, template216, [
       (EN.Certificate.SharedKeys.v34418, maskMove434), (EN.Certificate.SharedKeys.v42938,
       maskMove823)]⟩,
     ⟨(blockIndex 135), (blockIndex 296), mark135, mark296, template216, [
       (EN.Certificate.SharedKeys.v34399, maskMove434), (EN.Certificate.SharedKeys.v42942,
       maskMove823)]⟩,
     ⟨(blockIndex 135), (blockIndex 298), mark135, mark298, template216, [
       (EN.Certificate.SharedKeys.v34415, maskMove434), (EN.Certificate.SharedKeys.v42948,
       maskMove823)]⟩,
     ⟨(blockIndex 135), (blockIndex 299), mark135, mark299, template216, [
       (EN.Certificate.SharedKeys.v34400, maskMove436), (EN.Certificate.SharedKeys.v42945,
       maskMove825)]⟩,
     ⟨(blockIndex 135), (blockIndex 301), mark135, mark301, template216, [
       (EN.Certificate.SharedKeys.v34416, maskMove434), (EN.Certificate.SharedKeys.v42949,
       maskMove823)]⟩,
     ⟨(blockIndex 135), (blockIndex 302), mark135, mark302, template216, [
       (EN.Certificate.SharedKeys.v34407, maskMove434), (EN.Certificate.SharedKeys.v42928,
       maskMove823)]⟩,
     ⟨(blockIndex 135), (blockIndex 304), mark135, mark304, template216, [
       (EN.Certificate.SharedKeys.v34417, maskMove434), (EN.Certificate.SharedKeys.v42934,
       maskMove823)]⟩,
     ⟨(blockIndex 135), (blockIndex 305), mark135, mark305, template217, [
       (EN.Certificate.SharedKeys.v40576, maskMove439), (EN.Certificate.SharedKeys.v42993,
       maskMove828)]⟩,
     ⟨(blockIndex 135), (blockIndex 306), mark135, mark306, template217, [
       (EN.Certificate.SharedKeys.v40556, maskMove439), (EN.Certificate.SharedKeys.v42999,
       maskMove828)]⟩,
     ⟨(blockIndex 135), (blockIndex 308), mark135, mark308, template217, [
       (EN.Certificate.SharedKeys.v40575, maskMove439), (EN.Certificate.SharedKeys.v43005,
       maskMove828)]⟩,
     ⟨(blockIndex 135), (blockIndex 309), mark135, mark309, template217, [
       (EN.Certificate.SharedKeys.v40576, maskMove441), (EN.Certificate.SharedKeys.v42959,
       maskMove828)]⟩,
     ⟨(blockIndex 135), (blockIndex 310), mark135, mark310, template217, [
       (EN.Certificate.SharedKeys.v40565, maskMove439), (EN.Certificate.SharedKeys.v43006,
       maskMove828)]⟩,
     ⟨(blockIndex 135), (blockIndex 312), mark135, mark312, template217, [
       (EN.Certificate.SharedKeys.v40577, maskMove439), (EN.Certificate.SharedKeys.v43007,
       maskMove828)]⟩,
     ⟨(blockIndex 135), (blockIndex 313), mark135, mark313, template217, [
       (EN.Certificate.SharedKeys.v40565, maskMove441), (EN.Certificate.SharedKeys.v42978,
       maskMove828)]⟩,
     ⟨(blockIndex 135), (blockIndex 315), mark135, mark315, template217, [
       (EN.Certificate.SharedKeys.v40577, maskMove441), (EN.Certificate.SharedKeys.v42987,
       maskMove828)]⟩,
     ⟨(blockIndex 135), (blockIndex 316), mark135, mark316, template225, [
       (EN.Certificate.SharedKeys.v40580, maskMove454), (EN.Certificate.SharedKeys.v42995,
       maskMove839)]⟩,
     ⟨(blockIndex 135), (blockIndex 317), mark135, mark317, template225, [
       (EN.Certificate.SharedKeys.v40568, maskMove454), (EN.Certificate.SharedKeys.v43011,
       maskMove839)]⟩] (by checked_rfl)

end Representatives4736

namespace Representatives4768


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 135), (blockIndex 319), mark135, mark319, template225, [
      (EN.Certificate.SharedKeys.v40582, maskMove454), (EN.Certificate.SharedKeys.v43014,
      maskMove839)]⟩,
     ⟨(blockIndex 135), (blockIndex 320), mark135, mark320, template225, [
       (EN.Certificate.SharedKeys.v40558, maskMove454), (EN.Certificate.SharedKeys.v43002,
       maskMove839)]⟩,
     ⟨(blockIndex 135), (blockIndex 322), mark135, mark322, template225, [
       (EN.Certificate.SharedKeys.v40577, maskMove454), (EN.Certificate.SharedKeys.v43007,
       maskMove839)]⟩,
     ⟨(blockIndex 135), (blockIndex 323), mark135, mark323, template225, [
       (EN.Certificate.SharedKeys.v40581, maskMove456), (EN.Certificate.SharedKeys.v42961,
       maskMove839)]⟩,
     ⟨(blockIndex 135), (blockIndex 324), mark135, mark324, template225, [
       (EN.Certificate.SharedKeys.v40569, maskMove456), (EN.Certificate.SharedKeys.v42981,
       maskMove839)]⟩,
     ⟨(blockIndex 135), (blockIndex 326), mark135, mark326, template225, [
       (EN.Certificate.SharedKeys.v40583, maskMove454), (EN.Certificate.SharedKeys.v42989,
       maskMove839)]⟩,
     ⟨(blockIndex 135), (blockIndex 327), mark135, mark327, template218, [
       (EN.Certificate.SharedKeys.v42898, maskMove459), (EN.Certificate.SharedKeys.v43052,
       maskMove845)]⟩,
     ⟨(blockIndex 135), (blockIndex 328), mark135, mark328, template218, [
       (EN.Certificate.SharedKeys.v42904, maskMove459), (EN.Certificate.SharedKeys.v43056,
       maskMove845)]⟩,
     ⟨(blockIndex 135), (blockIndex 330), mark135, mark330, template218, [
       (EN.Certificate.SharedKeys.v42910, maskMove459), (EN.Certificate.SharedKeys.v43062,
       maskMove845)]⟩,
     ⟨(blockIndex 135), (blockIndex 331), mark135, mark331, template218, [
       (EN.Certificate.SharedKeys.v42898, maskMove461), (EN.Certificate.SharedKeys.v43025,
       maskMove845)]⟩,
     ⟨(blockIndex 135), (blockIndex 332), mark135, mark332, template218, [
       (EN.Certificate.SharedKeys.v42907, maskMove462), (EN.Certificate.SharedKeys.v43059,
       maskMove847)]⟩,
     ⟨(blockIndex 135), (blockIndex 334), mark135, mark334, template218, [
       (EN.Certificate.SharedKeys.v42911, maskMove459), (EN.Certificate.SharedKeys.v43063,
       maskMove845)]⟩,
     ⟨(blockIndex 135), (blockIndex 335), mark135, mark335, template218, [
       (EN.Certificate.SharedKeys.v42900, maskMove465), (EN.Certificate.SharedKeys.v43027,
       maskMove847)]⟩,
     ⟨(blockIndex 135), (blockIndex 336), mark135, mark336, template218, [
       (EN.Certificate.SharedKeys.v42907, maskMove463), (EN.Certificate.SharedKeys.v43042,
       maskMove845)]⟩,
     ⟨(blockIndex 135), (blockIndex 338), mark135, mark338, template218, [
       (EN.Certificate.SharedKeys.v42911, maskMove461), (EN.Certificate.SharedKeys.v43048,
       maskMove845)]⟩,
     ⟨(blockIndex 139), (blockIndex 139), mark139, mark139, template210, [
       (EN.Certificate.SharedKeys.v23923, maskMove264), (EN.Certificate.SharedKeys.v40363,
       maskMove632)]⟩,
     ⟨(blockIndex 139), (blockIndex 140), mark139, mark140, template210, [
       (EN.Certificate.SharedKeys.v23925, maskMove264), (EN.Certificate.SharedKeys.v40364,
       maskMove632)]⟩,
     ⟨(blockIndex 139), (blockIndex 141), mark139, mark141, template211, [
       (EN.Certificate.SharedKeys.v33863, maskMove266), (EN.Certificate.SharedKeys.v40419,
       maskMove634)]⟩,
     ⟨(blockIndex 139), (blockIndex 142), mark139, mark142, template211, [
       (EN.Certificate.SharedKeys.v33834, maskMove266), (EN.Certificate.SharedKeys.v40437,
       maskMove634)]⟩,
     ⟨(blockIndex 139), (blockIndex 143), mark139, mark143, template211, [
       (EN.Certificate.SharedKeys.v33838, maskMove267), (EN.Certificate.SharedKeys.v40438,
       maskMove635)]⟩,
     ⟨(blockIndex 139), (blockIndex 144), mark139, mark144, template211, [
       (EN.Certificate.SharedKeys.v33864, maskMove266), (EN.Certificate.SharedKeys.v40444,
       maskMove634)]⟩,
     ⟨(blockIndex 139), (blockIndex 145), mark139, mark145, template211, [
       (EN.Certificate.SharedKeys.v33865, maskMove266), (EN.Certificate.SharedKeys.v40427,
       maskMove634)]⟩,
     ⟨(blockIndex 139), (blockIndex 146), mark139, mark146, template211, [
       (EN.Certificate.SharedKeys.v33845, maskMove266), (EN.Certificate.SharedKeys.v40451,
       maskMove634)]⟩,
     ⟨(blockIndex 139), (blockIndex 147), mark139, mark147, template211, [
       (EN.Certificate.SharedKeys.v33848, maskMove267), (EN.Certificate.SharedKeys.v40452,
       maskMove635)]⟩,
     ⟨(blockIndex 139), (blockIndex 148), mark139, mark148, template211, [
       (EN.Certificate.SharedKeys.v33866, maskMove266), (EN.Certificate.SharedKeys.v40456,
       maskMove634)]⟩,
     ⟨(blockIndex 139), (blockIndex 149), mark139, mark149, template211, [
       (EN.Certificate.SharedKeys.v33854, maskMove266), (EN.Certificate.SharedKeys.v40462,
       maskMove634)]⟩,
     ⟨(blockIndex 139), (blockIndex 150), mark139, mark150, template211, [
       (EN.Certificate.SharedKeys.v33856, maskMove267), (EN.Certificate.SharedKeys.v40463,
       maskMove635)]⟩,
     ⟨(blockIndex 139), (blockIndex 161), mark139, mark161, template212, [
       (EN.Certificate.SharedKeys.v37516, maskMove275), (EN.Certificate.SharedKeys.v40590,
       maskMove643)]⟩,
     ⟨(blockIndex 139), (blockIndex 162), mark139, mark162, template212, [
       (EN.Certificate.SharedKeys.v37526, maskMove275), (EN.Certificate.SharedKeys.v40609,
       maskMove643)]⟩,
     ⟨(blockIndex 139), (blockIndex 163), mark139, mark163, template212, [
       (EN.Certificate.SharedKeys.v37528, maskMove276), (EN.Certificate.SharedKeys.v40610,
       maskMove644)]⟩,
     ⟨(blockIndex 139), (blockIndex 164), mark139, mark164, template212, [
       (EN.Certificate.SharedKeys.v37538, maskMove275), (EN.Certificate.SharedKeys.v40615,
       maskMove643)]⟩,
     ⟨(blockIndex 139), (blockIndex 165), mark139, mark165, template212, [
       (EN.Certificate.SharedKeys.v37534, maskMove275), (EN.Certificate.SharedKeys.v40599,
       maskMove643)]⟩] (by checked_rfl)

end Representatives4768

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4800


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 139), (blockIndex 170), mark139, mark170, template212, [
      (EN.Certificate.SharedKeys.v37540, maskMove275), (EN.Certificate.SharedKeys.v40621,
      maskMove643)]⟩,
     ⟨(blockIndex 139), (blockIndex 171), mark139, mark171, template212, [
       (EN.Certificate.SharedKeys.v37542, maskMove276), (EN.Certificate.SharedKeys.v40622,
       maskMove644)]⟩,
     ⟨(blockIndex 139), (blockIndex 222), mark139, mark222, template213, [
       (EN.Certificate.SharedKeys.v31524, maskMove321), (EN.Certificate.SharedKeys.v42085,
       maskMove682)]⟩,
     ⟨(blockIndex 139), (blockIndex 223), mark139, mark223, template213, [
       (EN.Certificate.SharedKeys.v31526, maskMove322), (EN.Certificate.SharedKeys.v42086,
       maskMove682)]⟩,
     ⟨(blockIndex 139), (blockIndex 224), mark139, mark224, template214, [
       (EN.Certificate.SharedKeys.v39305, maskMove324), (EN.Certificate.SharedKeys.v42143,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 225), mark139, mark225, template214, [
       (EN.Certificate.SharedKeys.v39270, maskMove324), (EN.Certificate.SharedKeys.v42166,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 226), mark139, mark226, template214, [
       (EN.Certificate.SharedKeys.v39301, maskMove324), (EN.Certificate.SharedKeys.v42176,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 227), mark139, mark227, template214, [
       (EN.Certificate.SharedKeys.v39304, maskMove324), (EN.Certificate.SharedKeys.v42185,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 228), mark139, mark228, template214, [
       (EN.Certificate.SharedKeys.v39306, maskMove324), (EN.Certificate.SharedKeys.v42155,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 229), mark139, mark229, template214, [
       (EN.Certificate.SharedKeys.v39281, maskMove324), (EN.Certificate.SharedKeys.v42193,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 230), mark139, mark230, template214, [
       (EN.Certificate.SharedKeys.v39302, maskMove324), (EN.Certificate.SharedKeys.v42200,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 231), mark139, mark231, template214, [
       (EN.Certificate.SharedKeys.v39307, maskMove324), (EN.Certificate.SharedKeys.v42206,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 232), mark139, mark232, template214, [
       (EN.Certificate.SharedKeys.v39291, maskMove324), (EN.Certificate.SharedKeys.v42215,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 233), mark139, mark233, template214, [
       (EN.Certificate.SharedKeys.v39308, maskMove324), (EN.Certificate.SharedKeys.v42218,
       maskMove683)]⟩,
     ⟨(blockIndex 139), (blockIndex 244), mark139, mark244, template215, [
       (EN.Certificate.SharedKeys.v41498, maskMove332), (EN.Certificate.SharedKeys.v42397,
       maskMove689)]⟩,
     ⟨(blockIndex 139), (blockIndex 245), mark139, mark245, template215, [
       (EN.Certificate.SharedKeys.v41520, maskMove332), (EN.Certificate.SharedKeys.v42421,
       maskMove689)]⟩,
     ⟨(blockIndex 139), (blockIndex 246), mark139, mark246, template215, [
       (EN.Certificate.SharedKeys.v41528, maskMove332), (EN.Certificate.SharedKeys.v42430,
       maskMove689)]⟩,
     ⟨(blockIndex 139), (blockIndex 247), mark139, mark247, template215, [
       (EN.Certificate.SharedKeys.v41534, maskMove332), (EN.Certificate.SharedKeys.v42437,
       maskMove689)]⟩,
     ⟨(blockIndex 139), (blockIndex 248), mark139, mark248, template215, [
       (EN.Certificate.SharedKeys.v41510, maskMove332), (EN.Certificate.SharedKeys.v42410,
       maskMove689)]⟩,
     ⟨(blockIndex 139), (blockIndex 253), mark139, mark253, template215, [
       (EN.Certificate.SharedKeys.v41538, maskMove332), (EN.Certificate.SharedKeys.v42446,
       maskMove689)]⟩,
     ⟨(blockIndex 139), (blockIndex 254), mark139, mark254, template215, [
       (EN.Certificate.SharedKeys.v41541, maskMove332), (EN.Certificate.SharedKeys.v42449,
       maskMove689)]⟩,
     ⟨(blockIndex 139), (blockIndex 263), mark139, mark263, template221, [
       (EN.Certificate.SharedKeys.v31538, maskMove421), (EN.Certificate.SharedKeys.v42088,
       maskMove810)]⟩,
     ⟨(blockIndex 139), (blockIndex 264), mark139, mark264, template222, [
       (EN.Certificate.SharedKeys.v39326, maskMove422), (EN.Certificate.SharedKeys.v42144,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 265), mark139, mark265, template222, [
       (EN.Certificate.SharedKeys.v39311, maskMove422), (EN.Certificate.SharedKeys.v42177,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 266), mark139, mark266, template222, [
       (EN.Certificate.SharedKeys.v39273, maskMove422), (EN.Certificate.SharedKeys.v42167,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 267), mark139, mark267, template222, [
       (EN.Certificate.SharedKeys.v39325, maskMove422), (EN.Certificate.SharedKeys.v42186,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 268), mark139, mark268, template222, [
       (EN.Certificate.SharedKeys.v39327, maskMove422), (EN.Certificate.SharedKeys.v42156,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 269), mark139, mark269, template222, [
       (EN.Certificate.SharedKeys.v39318, maskMove422), (EN.Certificate.SharedKeys.v42201,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 270), mark139, mark270, template222, [
       (EN.Certificate.SharedKeys.v39284, maskMove422), (EN.Certificate.SharedKeys.v42194,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 271), mark139, mark271, template222, [
       (EN.Certificate.SharedKeys.v39328, maskMove422), (EN.Certificate.SharedKeys.v42207,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 272), mark139, mark272, template222, [
       (EN.Certificate.SharedKeys.v39294, maskMove422), (EN.Certificate.SharedKeys.v42216,
       maskMove811)]⟩,
     ⟨(blockIndex 139), (blockIndex 273), mark139, mark273, template222, [
       (EN.Certificate.SharedKeys.v39329, maskMove422), (EN.Certificate.SharedKeys.v42219,
       maskMove811)]⟩] (by checked_rfl)

end Representatives4800

namespace Representatives4832


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 139), (blockIndex 284), mark139, mark284, template224, [
      (EN.Certificate.SharedKeys.v41499, maskMove428), (EN.Certificate.SharedKeys.v42398,
      maskMove817)]⟩,
     ⟨(blockIndex 139), (blockIndex 285), mark139, mark285, template224, [
       (EN.Certificate.SharedKeys.v41529, maskMove428), (EN.Certificate.SharedKeys.v42431,
       maskMove817)]⟩,
     ⟨(blockIndex 139), (blockIndex 286), mark139, mark286, template224, [
       (EN.Certificate.SharedKeys.v41521, maskMove428), (EN.Certificate.SharedKeys.v42422,
       maskMove817)]⟩,
     ⟨(blockIndex 139), (blockIndex 287), mark139, mark287, template224, [
       (EN.Certificate.SharedKeys.v41535, maskMove428), (EN.Certificate.SharedKeys.v42438,
       maskMove817)]⟩,
     ⟨(blockIndex 139), (blockIndex 288), mark139, mark288, template224, [
       (EN.Certificate.SharedKeys.v41511, maskMove428), (EN.Certificate.SharedKeys.v42411,
       maskMove817)]⟩,
     ⟨(blockIndex 139), (blockIndex 293), mark139, mark293, template224, [
       (EN.Certificate.SharedKeys.v41539, maskMove428), (EN.Certificate.SharedKeys.v42447,
       maskMove817)]⟩,
     ⟨(blockIndex 139), (blockIndex 294), mark139, mark294, template224, [
       (EN.Certificate.SharedKeys.v41542, maskMove428), (EN.Certificate.SharedKeys.v42450,
       maskMove817)]⟩,
     ⟨(blockIndex 139), (blockIndex 295), mark139, mark295, template216, [
       (EN.Certificate.SharedKeys.v34414, maskMove434), (EN.Certificate.SharedKeys.v42939,
       maskMove823)]⟩,
     ⟨(blockIndex 139), (blockIndex 296), mark139, mark296, template216, [
       (EN.Certificate.SharedKeys.v34394, maskMove434), (EN.Certificate.SharedKeys.v42946,
       maskMove823)]⟩,
     ⟨(blockIndex 139), (blockIndex 297), mark139, mark297, template216, [
       (EN.Certificate.SharedKeys.v34398, maskMove435), (EN.Certificate.SharedKeys.v42947,
       maskMove824)]⟩,
     ⟨(blockIndex 139), (blockIndex 298), mark139, mark298, template216, [
       (EN.Certificate.SharedKeys.v34412, maskMove434), (EN.Certificate.SharedKeys.v42950,
       maskMove823)]⟩,
     ⟨(blockIndex 139), (blockIndex 302), mark139, mark302, template216, [
       (EN.Certificate.SharedKeys.v34404, maskMove434), (EN.Certificate.SharedKeys.v42929,
       maskMove823)]⟩,
     ⟨(blockIndex 139), (blockIndex 303), mark139, mark303, template216, [
       (EN.Certificate.SharedKeys.v34406, maskMove435), (EN.Certificate.SharedKeys.v42930,
       maskMove824)]⟩,
     ⟨(blockIndex 139), (blockIndex 304), mark139, mark304, template216, [
       (EN.Certificate.SharedKeys.v34413, maskMove434), (EN.Certificate.SharedKeys.v42935,
       maskMove823)]⟩,
     ⟨(blockIndex 139), (blockIndex 305), mark139, mark305, template217, [
       (EN.Certificate.SharedKeys.v40573, maskMove439), (EN.Certificate.SharedKeys.v42996,
       maskMove828)]⟩,
     ⟨(blockIndex 139), (blockIndex 306), mark139, mark306, template217, [
       (EN.Certificate.SharedKeys.v40552, maskMove439), (EN.Certificate.SharedKeys.v43003,
       maskMove828)]⟩,
     ⟨(blockIndex 139), (blockIndex 307), mark139, mark307, template217, [
       (EN.Certificate.SharedKeys.v40555, maskMove440), (EN.Certificate.SharedKeys.v43004,
       maskMove829)]⟩,
     ⟨(blockIndex 139), (blockIndex 308), mark139, mark308, template217, [
       (EN.Certificate.SharedKeys.v40572, maskMove439), (EN.Certificate.SharedKeys.v43008,
       maskMove828)]⟩,
     ⟨(blockIndex 139), (blockIndex 309), mark139, mark309, template217, [
       (EN.Certificate.SharedKeys.v40573, maskMove441), (EN.Certificate.SharedKeys.v42962,
       maskMove828)]⟩,
     ⟨(blockIndex 139), (blockIndex 310), mark139, mark310, template217, [
       (EN.Certificate.SharedKeys.v40561, maskMove439), (EN.Certificate.SharedKeys.v43012,
       maskMove828)]⟩,
     ⟨(blockIndex 139), (blockIndex 311), mark139, mark311, template217, [
       (EN.Certificate.SharedKeys.v40564, maskMove440), (EN.Certificate.SharedKeys.v43013,
       maskMove829)]⟩,
     ⟨(blockIndex 139), (blockIndex 312), mark139, mark312, template217, [
       (EN.Certificate.SharedKeys.v40574, maskMove439), (EN.Certificate.SharedKeys.v43015,
       maskMove828)]⟩,
     ⟨(blockIndex 139), (blockIndex 313), mark139, mark313, template217, [
       (EN.Certificate.SharedKeys.v40561, maskMove441), (EN.Certificate.SharedKeys.v42982,
       maskMove828)]⟩,
     ⟨(blockIndex 139), (blockIndex 314), mark139, mark314, template217, [
       (EN.Certificate.SharedKeys.v40564, maskMove442), (EN.Certificate.SharedKeys.v42983,
       maskMove829)]⟩,
     ⟨(blockIndex 139), (blockIndex 315), mark139, mark315, template217, [
       (EN.Certificate.SharedKeys.v40574, maskMove441), (EN.Certificate.SharedKeys.v42990,
       maskMove828)]⟩,
     ⟨(blockIndex 139), (blockIndex 327), mark139, mark327, template218, [
       (EN.Certificate.SharedKeys.v42901, maskMove459), (EN.Certificate.SharedKeys.v43053,
       maskMove845)]⟩,
     ⟨(blockIndex 139), (blockIndex 328), mark139, mark328, template218, [
       (EN.Certificate.SharedKeys.v42908, maskMove459), (EN.Certificate.SharedKeys.v43060,
       maskMove845)]⟩,
     ⟨(blockIndex 139), (blockIndex 329), mark139, mark329, template218, [
       (EN.Certificate.SharedKeys.v42909, maskMove460), (EN.Certificate.SharedKeys.v43061,
       maskMove846)]⟩,
     ⟨(blockIndex 139), (blockIndex 330), mark139, mark330, template218, [
       (EN.Certificate.SharedKeys.v42912, maskMove459), (EN.Certificate.SharedKeys.v43064,
       maskMove845)]⟩,
     ⟨(blockIndex 139), (blockIndex 331), mark139, mark331, template218, [
       (EN.Certificate.SharedKeys.v42901, maskMove461), (EN.Certificate.SharedKeys.v43028,
       maskMove845)]⟩,
     ⟨(blockIndex 139), (blockIndex 336), mark139, mark336, template218, [
       (EN.Certificate.SharedKeys.v42908, maskMove463), (EN.Certificate.SharedKeys.v43043,
       maskMove845)]⟩,
     ⟨(blockIndex 139), (blockIndex 337), mark139, mark337, template218, [
       (EN.Certificate.SharedKeys.v42909, maskMove464), (EN.Certificate.SharedKeys.v43044,
       maskMove846)]⟩] (by checked_rfl)

end Representatives4832

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4864


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 139), (blockIndex 338), mark139, mark338, template218, [
      (EN.Certificate.SharedKeys.v42912, maskMove463), (EN.Certificate.SharedKeys.v43049,
      maskMove845)]⟩,
     ⟨(blockIndex 141), (blockIndex 141), mark141, mark141, template226, [
       (EN.Certificate.SharedKeys.v35835, maskMove268), (EN.Certificate.SharedKeys.v40504,
       maskMove636)]⟩,
     ⟨(blockIndex 141), (blockIndex 142), mark141, mark142, template226, [
       (EN.Certificate.SharedKeys.v35827, maskMove268), (EN.Certificate.SharedKeys.v40506,
       maskMove636)]⟩,
     ⟨(blockIndex 141), (blockIndex 144), mark141, mark144, template226, [
       (EN.Certificate.SharedKeys.v35836, maskMove268), (EN.Certificate.SharedKeys.v40507,
       maskMove636)]⟩,
     ⟨(blockIndex 141), (blockIndex 145), mark141, mark145, template226, [
       (EN.Certificate.SharedKeys.v35837, maskMove269), (EN.Certificate.SharedKeys.v40505,
       maskMove637)]⟩,
     ⟨(blockIndex 141), (blockIndex 146), mark141, mark146, template226, [
       (EN.Certificate.SharedKeys.v35838, maskMove268), (EN.Certificate.SharedKeys.v40508,
       maskMove636)]⟩,
     ⟨(blockIndex 141), (blockIndex 148), mark141, mark148, template226, [
       (EN.Certificate.SharedKeys.v35840, maskMove268), (EN.Certificate.SharedKeys.v40509,
       maskMove636)]⟩,
     ⟨(blockIndex 141), (blockIndex 149), mark141, mark149, template226, [
       (EN.Certificate.SharedKeys.v35839, maskMove269), (EN.Certificate.SharedKeys.v40511,
       maskMove637)]⟩,
     ⟨(blockIndex 141), (blockIndex 151), mark141, mark151, template227, [
       (EN.Certificate.SharedKeys.v37571, maskMove272), (EN.Certificate.SharedKeys.v40656,
       maskMove640)]⟩,
     ⟨(blockIndex 141), (blockIndex 152), mark141, mark152, template227, [
       (EN.Certificate.SharedKeys.v37572, maskMove272), (EN.Certificate.SharedKeys.v40658,
       maskMove640)]⟩,
     ⟨(blockIndex 141), (blockIndex 154), mark141, mark154, template227, [
       (EN.Certificate.SharedKeys.v37574, maskMove272), (EN.Certificate.SharedKeys.v40659,
       maskMove640)]⟩,
     ⟨(blockIndex 141), (blockIndex 155), mark141, mark155, template227, [
       (EN.Certificate.SharedKeys.v37572, maskMove274), (EN.Certificate.SharedKeys.v40658,
       maskMove642)]⟩,
     ⟨(blockIndex 141), (blockIndex 157), mark141, mark157, template227, [
       (EN.Certificate.SharedKeys.v37574, maskMove274), (EN.Certificate.SharedKeys.v40659,
       maskMove642)]⟩,
     ⟨(blockIndex 141), (blockIndex 158), mark141, mark158, template227, [
       (EN.Certificate.SharedKeys.v37573, maskMove274), (EN.Certificate.SharedKeys.v40657,
       maskMove642)]⟩,
     ⟨(blockIndex 141), (blockIndex 159), mark141, mark159, template227, [
       (EN.Certificate.SharedKeys.v37575, maskMove272), (EN.Certificate.SharedKeys.v40661,
       maskMove640)]⟩,
     ⟨(blockIndex 141), (blockIndex 161), mark141, mark161, template228, [
       (EN.Certificate.SharedKeys.v37751, maskMove278), (EN.Certificate.SharedKeys.v40758,
       maskMove646)]⟩,
     ⟨(blockIndex 141), (blockIndex 162), mark141, mark162, template228, [
       (EN.Certificate.SharedKeys.v37752, maskMove278), (EN.Certificate.SharedKeys.v40761,
       maskMove646)]⟩,
     ⟨(blockIndex 141), (blockIndex 164), mark141, mark164, template228, [
       (EN.Certificate.SharedKeys.v37755, maskMove278), (EN.Certificate.SharedKeys.v40762,
       maskMove646)]⟩,
     ⟨(blockIndex 141), (blockIndex 165), mark141, mark165, template228, [
       (EN.Certificate.SharedKeys.v37753, maskMove278), (EN.Certificate.SharedKeys.v40759,
       maskMove646)]⟩,
     ⟨(blockIndex 141), (blockIndex 166), mark141, mark166, template228, [
       (EN.Certificate.SharedKeys.v37756, maskMove278), (EN.Certificate.SharedKeys.v40764,
       maskMove646)]⟩,
     ⟨(blockIndex 141), (blockIndex 168), mark141, mark168, template228, [
       (EN.Certificate.SharedKeys.v37758, maskMove278), (EN.Certificate.SharedKeys.v40765,
       maskMove646)]⟩,
     ⟨(blockIndex 141), (blockIndex 169), mark141, mark169, template228, [
       (EN.Certificate.SharedKeys.v37757, maskMove278), (EN.Certificate.SharedKeys.v40763,
       maskMove646)]⟩,
     ⟨(blockIndex 141), (blockIndex 170), mark141, mark170, template228, [
       (EN.Certificate.SharedKeys.v37759, maskMove278), (EN.Certificate.SharedKeys.v40767,
       maskMove646)]⟩,
     ⟨(blockIndex 141), (blockIndex 224), mark141, mark224, template229, [
       (EN.Certificate.SharedKeys.v41461, maskMove325), (EN.Certificate.SharedKeys.v42274,
       maskMove685)]⟩,
     ⟨(blockIndex 141), (blockIndex 225), mark141, mark225, template229, [
       (EN.Certificate.SharedKeys.v41463, maskMove325), (EN.Certificate.SharedKeys.v42276,
       maskMove685)]⟩,
     ⟨(blockIndex 141), (blockIndex 226), mark141, mark226, template229, [
       (EN.Certificate.SharedKeys.v41464, maskMove325), (EN.Certificate.SharedKeys.v42277,
       maskMove684)]⟩,
     ⟨(blockIndex 141), (blockIndex 227), mark141, mark227, template229, [
       (EN.Certificate.SharedKeys.v41464, maskMove326), (EN.Certificate.SharedKeys.v42277,
       maskMove685)]⟩,
     ⟨(blockIndex 141), (blockIndex 228), mark141, mark228, template229, [
       (EN.Certificate.SharedKeys.v41462, maskMove325), (EN.Certificate.SharedKeys.v42275,
       maskMove684)]⟩,
     ⟨(blockIndex 141), (blockIndex 229), mark141, mark229, template229, [
       (EN.Certificate.SharedKeys.v41465, maskMove325), (EN.Certificate.SharedKeys.v42278,
       maskMove685)]⟩,
     ⟨(blockIndex 141), (blockIndex 230), mark141, mark230, template229, [
       (EN.Certificate.SharedKeys.v41466, maskMove325), (EN.Certificate.SharedKeys.v42279,
       maskMove684)]⟩,
     ⟨(blockIndex 141), (blockIndex 231), mark141, mark231, template229, [
       (EN.Certificate.SharedKeys.v41466, maskMove326), (EN.Certificate.SharedKeys.v42279,
       maskMove685)]⟩,
     ⟨(blockIndex 141), (blockIndex 232), mark141, mark232, template229, [
       (EN.Certificate.SharedKeys.v41467, maskMove325), (EN.Certificate.SharedKeys.v42281,
       maskMove684)]⟩] (by checked_rfl)

end Representatives4864

namespace Representatives4896


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 141), (blockIndex 233), mark141, mark233, template229, [
      (EN.Certificate.SharedKeys.v41468, maskMove325), (EN.Certificate.SharedKeys.v42282,
      maskMove684)]⟩,
     ⟨(blockIndex 141), (blockIndex 234), mark141, mark234, template230, [
       (EN.Certificate.SharedKeys.v41588, maskMove330), (EN.Certificate.SharedKeys.v42503,
       maskMove687)]⟩,
     ⟨(blockIndex 141), (blockIndex 235), mark141, mark235, template230, [
       (EN.Certificate.SharedKeys.v41590, maskMove330), (EN.Certificate.SharedKeys.v42505,
       maskMove687)]⟩,
     ⟨(blockIndex 141), (blockIndex 236), mark141, mark236, template230, [
       (EN.Certificate.SharedKeys.v41591, maskMove330), (EN.Certificate.SharedKeys.v42506,
       maskMove687)]⟩,
     ⟨(blockIndex 141), (blockIndex 237), mark141, mark237, template230, [
       (EN.Certificate.SharedKeys.v41592, maskMove330), (EN.Certificate.SharedKeys.v42507,
       maskMove687)]⟩,
     ⟨(blockIndex 141), (blockIndex 238), mark141, mark238, template230, [
       (EN.Certificate.SharedKeys.v41590, maskMove331), (EN.Certificate.SharedKeys.v42505,
       maskMove688)]⟩,
     ⟨(blockIndex 141), (blockIndex 239), mark141, mark239, template230, [
       (EN.Certificate.SharedKeys.v41592, maskMove331), (EN.Certificate.SharedKeys.v42507,
       maskMove688)]⟩,
     ⟨(blockIndex 141), (blockIndex 240), mark141, mark240, template230, [
       (EN.Certificate.SharedKeys.v41591, maskMove331), (EN.Certificate.SharedKeys.v42506,
       maskMove688)]⟩,
     ⟨(blockIndex 141), (blockIndex 241), mark141, mark241, template230, [
       (EN.Certificate.SharedKeys.v41589, maskMove331), (EN.Certificate.SharedKeys.v42504,
       maskMove688)]⟩,
     ⟨(blockIndex 141), (blockIndex 242), mark141, mark242, template230, [
       (EN.Certificate.SharedKeys.v41593, maskMove330), (EN.Certificate.SharedKeys.v42509,
       maskMove687)]⟩,
     ⟨(blockIndex 141), (blockIndex 243), mark141, mark243, template230, [
       (EN.Certificate.SharedKeys.v41594, maskMove330), (EN.Certificate.SharedKeys.v42510,
       maskMove687)]⟩,
     ⟨(blockIndex 141), (blockIndex 244), mark141, mark244, template231, [
       (EN.Certificate.SharedKeys.v41728, maskMove334), (EN.Certificate.SharedKeys.v42665,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 245), mark141, mark245, template231, [
       (EN.Certificate.SharedKeys.v41731, maskMove334), (EN.Certificate.SharedKeys.v42668,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 246), mark141, mark246, template231, [
       (EN.Certificate.SharedKeys.v41732, maskMove334), (EN.Certificate.SharedKeys.v42669,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 247), mark141, mark247, template231, [
       (EN.Certificate.SharedKeys.v41733, maskMove334), (EN.Certificate.SharedKeys.v42670,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 248), mark141, mark248, template231, [
       (EN.Certificate.SharedKeys.v41729, maskMove334), (EN.Certificate.SharedKeys.v42666,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 249), mark141, mark249, template231, [
       (EN.Certificate.SharedKeys.v41735, maskMove334), (EN.Certificate.SharedKeys.v42672,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 250), mark141, mark250, template231, [
       (EN.Certificate.SharedKeys.v41736, maskMove334), (EN.Certificate.SharedKeys.v42673,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 251), mark141, mark251, template231, [
       (EN.Certificate.SharedKeys.v41737, maskMove334), (EN.Certificate.SharedKeys.v42674,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 252), mark141, mark252, template231, [
       (EN.Certificate.SharedKeys.v41734, maskMove334), (EN.Certificate.SharedKeys.v42671,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 253), mark141, mark253, template231, [
       (EN.Certificate.SharedKeys.v41738, maskMove334), (EN.Certificate.SharedKeys.v42676,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 254), mark141, mark254, template231, [
       (EN.Certificate.SharedKeys.v41739, maskMove334), (EN.Certificate.SharedKeys.v42677,
       maskMove691)]⟩,
     ⟨(blockIndex 141), (blockIndex 295), mark141, mark295, template232, [
       (EN.Certificate.SharedKeys.v42379, maskMove437), (EN.Certificate.SharedKeys.v43128,
       maskMove826)]⟩,
     ⟨(blockIndex 141), (blockIndex 296), mark141, mark296, template232, [
       (EN.Certificate.SharedKeys.v42343, maskMove437), (EN.Certificate.SharedKeys.v43130,
       maskMove826)]⟩,
     ⟨(blockIndex 141), (blockIndex 298), mark141, mark298, template232, [
       (EN.Certificate.SharedKeys.v42375, maskMove437), (EN.Certificate.SharedKeys.v43131,
       maskMove826)]⟩,
     ⟨(blockIndex 141), (blockIndex 299), mark141, mark299, template232, [
       (EN.Certificate.SharedKeys.v42354, maskMove437), (EN.Certificate.SharedKeys.v43135,
       maskMove826)]⟩,
     ⟨(blockIndex 141), (blockIndex 301), mark141, mark301, template232, [
       (EN.Certificate.SharedKeys.v42381, maskMove437), (EN.Certificate.SharedKeys.v43136,
       maskMove826)]⟩,
     ⟨(blockIndex 141), (blockIndex 302), mark141, mark302, template232, [
       (EN.Certificate.SharedKeys.v42363, maskMove437), (EN.Certificate.SharedKeys.v43133,
       maskMove826)]⟩,
     ⟨(blockIndex 141), (blockIndex 304), mark141, mark304, template232, [
       (EN.Certificate.SharedKeys.v42382, maskMove437), (EN.Certificate.SharedKeys.v43134,
       maskMove826)]⟩,
     ⟨(blockIndex 141), (blockIndex 305), mark141, mark305, template233, [
       (EN.Certificate.SharedKeys.v42872, maskMove443), (EN.Certificate.SharedKeys.v43204,
       maskMove830)]⟩,
     ⟨(blockIndex 141), (blockIndex 306), mark141, mark306, template233, [
       (EN.Certificate.SharedKeys.v42875, maskMove445), (EN.Certificate.SharedKeys.v43206,
       maskMove830)]⟩,
     ⟨(blockIndex 141), (blockIndex 308), mark141, mark308, template233, [
       (EN.Certificate.SharedKeys.v42876, maskMove443), (EN.Certificate.SharedKeys.v43207,
       maskMove830)]⟩] (by checked_rfl)

end Representatives4896

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4928


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 141), (blockIndex 309), mark141, mark309, template233, [
      (EN.Certificate.SharedKeys.v42873, maskMove443), (EN.Certificate.SharedKeys.v43194,
      maskMove830)]⟩,
     ⟨(blockIndex 141), (blockIndex 310), mark141, mark310, template233, [
       (EN.Certificate.SharedKeys.v42877, maskMove443), (EN.Certificate.SharedKeys.v43211,
       maskMove830)]⟩,
     ⟨(blockIndex 141), (blockIndex 312), mark141, mark312, template233, [
       (EN.Certificate.SharedKeys.v42878, maskMove443), (EN.Certificate.SharedKeys.v43212,
       maskMove830)]⟩,
     ⟨(blockIndex 141), (blockIndex 313), mark141, mark313, template233, [
       (EN.Certificate.SharedKeys.v42879, maskMove443), (EN.Certificate.SharedKeys.v43209,
       maskMove830)]⟩,
     ⟨(blockIndex 141), (blockIndex 315), mark141, mark315, template233, [
       (EN.Certificate.SharedKeys.v42880, maskMove443), (EN.Certificate.SharedKeys.v43210,
       maskMove830)]⟩,
     ⟨(blockIndex 141), (blockIndex 316), mark141, mark316, template234, [
       (EN.Certificate.SharedKeys.v42953, maskMove457), (EN.Certificate.SharedKeys.v43269,
       maskMove841)]⟩,
     ⟨(blockIndex 141), (blockIndex 317), mark141, mark317, template234, [
       (EN.Certificate.SharedKeys.v42955, maskMove457), (EN.Certificate.SharedKeys.v43271,
       maskMove841)]⟩,
     ⟨(blockIndex 141), (blockIndex 319), mark141, mark319, template234, [
       (EN.Certificate.SharedKeys.v42956, maskMove457), (EN.Certificate.SharedKeys.v43272,
       maskMove841)]⟩,
     ⟨(blockIndex 141), (blockIndex 320), mark141, mark320, template234, [
       (EN.Certificate.SharedKeys.v42958, maskMove457), (EN.Certificate.SharedKeys.v43277,
       maskMove841)]⟩,
     ⟨(blockIndex 141), (blockIndex 322), mark141, mark322, template234, [
       (EN.Certificate.SharedKeys.v42959, maskMove457), (EN.Certificate.SharedKeys.v43278,
       maskMove841)]⟩,
     ⟨(blockIndex 141), (blockIndex 323), mark141, mark323, template234, [
       (EN.Certificate.SharedKeys.v42957, maskMove457), (EN.Certificate.SharedKeys.v43273,
       maskMove841)]⟩,
     ⟨(blockIndex 141), (blockIndex 324), mark141, mark324, template234, [
       (EN.Certificate.SharedKeys.v42960, maskMove457), (EN.Certificate.SharedKeys.v43275,
       maskMove841)]⟩,
     ⟨(blockIndex 141), (blockIndex 326), mark141, mark326, template234, [
       (EN.Certificate.SharedKeys.v42961, maskMove457), (EN.Certificate.SharedKeys.v43276,
       maskMove841)]⟩,
     ⟨(blockIndex 141), (blockIndex 327), mark141, mark327, template235, [
       (EN.Certificate.SharedKeys.v43018, maskMove466), (EN.Certificate.SharedKeys.v43322,
       maskMove848)]⟩,
     ⟨(blockIndex 141), (blockIndex 328), mark141, mark328, template235, [
       (EN.Certificate.SharedKeys.v43021, maskMove466), (EN.Certificate.SharedKeys.v43324,
       maskMove848)]⟩,
     ⟨(blockIndex 141), (blockIndex 330), mark141, mark330, template235, [
       (EN.Certificate.SharedKeys.v43022, maskMove466), (EN.Certificate.SharedKeys.v43325,
       maskMove848)]⟩,
     ⟨(blockIndex 141), (blockIndex 331), mark141, mark331, template235, [
       (EN.Certificate.SharedKeys.v43019, maskMove466), (EN.Certificate.SharedKeys.v43315,
       maskMove848)]⟩,
     ⟨(blockIndex 141), (blockIndex 332), mark141, mark332, template235, [
       (EN.Certificate.SharedKeys.v43024, maskMove466), (EN.Certificate.SharedKeys.v43330,
       maskMove848)]⟩,
     ⟨(blockIndex 141), (blockIndex 334), mark141, mark334, template235, [
       (EN.Certificate.SharedKeys.v43025, maskMove466), (EN.Certificate.SharedKeys.v43331,
       maskMove848)]⟩,
     ⟨(blockIndex 141), (blockIndex 335), mark141, mark335, template235, [
       (EN.Certificate.SharedKeys.v43023, maskMove466), (EN.Certificate.SharedKeys.v43326,
       maskMove848)]⟩,
     ⟨(blockIndex 141), (blockIndex 336), mark141, mark336, template235, [
       (EN.Certificate.SharedKeys.v43026, maskMove466), (EN.Certificate.SharedKeys.v43328,
       maskMove848)]⟩,
     ⟨(blockIndex 141), (blockIndex 338), mark141, mark338, template235, [
       (EN.Certificate.SharedKeys.v43027, maskMove466), (EN.Certificate.SharedKeys.v43329,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 142), mark142, mark142, template226, [
       (EN.Certificate.SharedKeys.v35825, maskMove268), (EN.Certificate.SharedKeys.v40521,
       maskMove636)]⟩,
     ⟨(blockIndex 142), (blockIndex 143), mark142, mark143, template226, [
       (EN.Certificate.SharedKeys.v35826, maskMove268), (EN.Certificate.SharedKeys.v40522,
       maskMove636)]⟩,
     ⟨(blockIndex 142), (blockIndex 144), mark142, mark144, template226, [
       (EN.Certificate.SharedKeys.v35828, maskMove268), (EN.Certificate.SharedKeys.v40523,
       maskMove636)]⟩,
     ⟨(blockIndex 142), (blockIndex 145), mark142, mark145, template226, [
       (EN.Certificate.SharedKeys.v35829, maskMove269), (EN.Certificate.SharedKeys.v40514,
       maskMove637)]⟩,
     ⟨(blockIndex 142), (blockIndex 146), mark142, mark146, template226, [
       (EN.Certificate.SharedKeys.v35830, maskMove268), (EN.Certificate.SharedKeys.v40524,
       maskMove636)]⟩,
     ⟨(blockIndex 142), (blockIndex 147), mark142, mark147, template226, [
       (EN.Certificate.SharedKeys.v35832, maskMove268), (EN.Certificate.SharedKeys.v40525,
       maskMove636)]⟩,
     ⟨(blockIndex 142), (blockIndex 148), mark142, mark148, template226, [
       (EN.Certificate.SharedKeys.v35834, maskMove268), (EN.Certificate.SharedKeys.v40526,
       maskMove636)]⟩,
     ⟨(blockIndex 142), (blockIndex 149), mark142, mark149, template226, [
       (EN.Certificate.SharedKeys.v35831, maskMove269), (EN.Certificate.SharedKeys.v40528,
       maskMove637)]⟩,
     ⟨(blockIndex 142), (blockIndex 150), mark142, mark150, template226, [
       (EN.Certificate.SharedKeys.v35833, maskMove269), (EN.Certificate.SharedKeys.v40529,
       maskMove637)]⟩,
     ⟨(blockIndex 142), (blockIndex 152), mark142, mark152, template227, [
       (EN.Certificate.SharedKeys.v37576, maskMove272), (EN.Certificate.SharedKeys.v40671,
       maskMove640)]⟩] (by checked_rfl)

end Representatives4928

namespace Representatives4960


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 153), mark142, mark153, template227, [
      (EN.Certificate.SharedKeys.v37577, maskMove272), (EN.Certificate.SharedKeys.v40672,
      maskMove640)]⟩,
     ⟨(blockIndex 142), (blockIndex 154), mark142, mark154, template227, [
       (EN.Certificate.SharedKeys.v37579, maskMove272), (EN.Certificate.SharedKeys.v40673,
       maskMove640)]⟩,
     ⟨(blockIndex 142), (blockIndex 155), mark142, mark155, template227, [
       (EN.Certificate.SharedKeys.v37580, maskMove272), (EN.Certificate.SharedKeys.v40674,
       maskMove640)]⟩,
     ⟨(blockIndex 142), (blockIndex 156), mark142, mark156, template227, [
       (EN.Certificate.SharedKeys.v37581, maskMove272), (EN.Certificate.SharedKeys.v40675,
       maskMove640)]⟩,
     ⟨(blockIndex 142), (blockIndex 157), mark142, mark157, template227, [
       (EN.Certificate.SharedKeys.v37583, maskMove272), (EN.Certificate.SharedKeys.v40676,
       maskMove640)]⟩,
     ⟨(blockIndex 142), (blockIndex 158), mark142, mark158, template227, [
       (EN.Certificate.SharedKeys.v37582, maskMove272), (EN.Certificate.SharedKeys.v40666,
       maskMove642)]⟩,
     ⟨(blockIndex 142), (blockIndex 159), mark142, mark159, template227, [
       (EN.Certificate.SharedKeys.v37584, maskMove272), (EN.Certificate.SharedKeys.v40678,
       maskMove640)]⟩,
     ⟨(blockIndex 142), (blockIndex 160), mark142, mark160, template227, [
       (EN.Certificate.SharedKeys.v37586, maskMove272), (EN.Certificate.SharedKeys.v40679,
       maskMove640)]⟩,
     ⟨(blockIndex 142), (blockIndex 161), mark142, mark161, template228, [
       (EN.Certificate.SharedKeys.v37752, maskMove278), (EN.Certificate.SharedKeys.v40761,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 162), mark142, mark162, template228, [
       (EN.Certificate.SharedKeys.v37761, maskMove278), (EN.Certificate.SharedKeys.v40788,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 163), mark142, mark163, template228, [
       (EN.Certificate.SharedKeys.v37762, maskMove278), (EN.Certificate.SharedKeys.v40789,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 164), mark142, mark164, template228, [
       (EN.Certificate.SharedKeys.v37765, maskMove278), (EN.Certificate.SharedKeys.v40790,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 165), mark142, mark165, template228, [
       (EN.Certificate.SharedKeys.v37763, maskMove278), (EN.Certificate.SharedKeys.v40771,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 166), mark142, mark166, template228, [
       (EN.Certificate.SharedKeys.v37766, maskMove278), (EN.Certificate.SharedKeys.v40792,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 167), mark142, mark167, template228, [
       (EN.Certificate.SharedKeys.v37767, maskMove278), (EN.Certificate.SharedKeys.v40793,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 168), mark142, mark168, template228, [
       (EN.Certificate.SharedKeys.v37769, maskMove278), (EN.Certificate.SharedKeys.v40794,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 169), mark142, mark169, template228, [
       (EN.Certificate.SharedKeys.v37768, maskMove278), (EN.Certificate.SharedKeys.v40791,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 170), mark142, mark170, template228, [
       (EN.Certificate.SharedKeys.v37770, maskMove278), (EN.Certificate.SharedKeys.v40796,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 171), mark142, mark171, template228, [
       (EN.Certificate.SharedKeys.v37772, maskMove278), (EN.Certificate.SharedKeys.v40797,
       maskMove646)]⟩,
     ⟨(blockIndex 142), (blockIndex 225), mark142, mark225, template229, [
       (EN.Certificate.SharedKeys.v41461, maskMove327), (EN.Certificate.SharedKeys.v42296,
       maskMove685)]⟩,
     ⟨(blockIndex 142), (blockIndex 226), mark142, mark226, template229, [
       (EN.Certificate.SharedKeys.v41462, maskMove327), (EN.Certificate.SharedKeys.v42297,
       maskMove684)]⟩,
     ⟨(blockIndex 142), (blockIndex 227), mark142, mark227, template229, [
       (EN.Certificate.SharedKeys.v41462, maskMove328), (EN.Certificate.SharedKeys.v42297,
       maskMove685)]⟩,
     ⟨(blockIndex 142), (blockIndex 228), mark142, mark228, template229, [
       (EN.Certificate.SharedKeys.v41464, maskMove327), (EN.Certificate.SharedKeys.v42285,
       maskMove684)]⟩,
     ⟨(blockIndex 142), (blockIndex 229), mark142, mark229, template229, [
       (EN.Certificate.SharedKeys.v41465, maskMove327), (EN.Certificate.SharedKeys.v42298,
       maskMove685)]⟩,
     ⟨(blockIndex 142), (blockIndex 230), mark142, mark230, template229, [
       (EN.Certificate.SharedKeys.v41467, maskMove327), (EN.Certificate.SharedKeys.v42299,
       maskMove684)]⟩,
     ⟨(blockIndex 142), (blockIndex 231), mark142, mark231, template229, [
       (EN.Certificate.SharedKeys.v41467, maskMove328), (EN.Certificate.SharedKeys.v42299,
       maskMove685)]⟩,
     ⟨(blockIndex 142), (blockIndex 232), mark142, mark232, template229, [
       (EN.Certificate.SharedKeys.v41466, maskMove327), (EN.Certificate.SharedKeys.v42301,
       maskMove684)]⟩,
     ⟨(blockIndex 142), (blockIndex 233), mark142, mark233, template229, [
       (EN.Certificate.SharedKeys.v41468, maskMove328), (EN.Certificate.SharedKeys.v42302,
       maskMove684)]⟩,
     ⟨(blockIndex 142), (blockIndex 235), mark142, mark235, template230, [
       (EN.Certificate.SharedKeys.v41607, maskMove330), (EN.Certificate.SharedKeys.v42524,
       maskMove687)]⟩,
     ⟨(blockIndex 142), (blockIndex 236), mark142, mark236, template230, [
       (EN.Certificate.SharedKeys.v41608, maskMove330), (EN.Certificate.SharedKeys.v42525,
       maskMove687)]⟩,
     ⟨(blockIndex 142), (blockIndex 237), mark142, mark237, template230, [
       (EN.Certificate.SharedKeys.v41609, maskMove330), (EN.Certificate.SharedKeys.v42526,
       maskMove687)]⟩,
     ⟨(blockIndex 142), (blockIndex 238), mark142, mark238, template230, [
       (EN.Certificate.SharedKeys.v41610, maskMove330), (EN.Certificate.SharedKeys.v42527,
       maskMove687)]⟩] (by checked_rfl)

end Representatives4960

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives4992


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 239), mark142, mark239, template230, [
      (EN.Certificate.SharedKeys.v41611, maskMove330), (EN.Certificate.SharedKeys.v42528,
      maskMove687)]⟩,
     ⟨(blockIndex 142), (blockIndex 240), mark142, mark240, template230, [
       (EN.Certificate.SharedKeys.v41612, maskMove330), (EN.Certificate.SharedKeys.v42529,
       maskMove687)]⟩,
     ⟨(blockIndex 142), (blockIndex 241), mark142, mark241, template230, [
       (EN.Certificate.SharedKeys.v41600, maskMove331), (EN.Certificate.SharedKeys.v42516,
       maskMove688)]⟩,
     ⟨(blockIndex 142), (blockIndex 242), mark142, mark242, template230, [
       (EN.Certificate.SharedKeys.v41613, maskMove330), (EN.Certificate.SharedKeys.v42531,
       maskMove687)]⟩,
     ⟨(blockIndex 142), (blockIndex 243), mark142, mark243, template230, [
       (EN.Certificate.SharedKeys.v41614, maskMove330), (EN.Certificate.SharedKeys.v42532,
       maskMove687)]⟩,
     ⟨(blockIndex 142), (blockIndex 244), mark142, mark244, template231, [
       (EN.Certificate.SharedKeys.v41731, maskMove334), (EN.Certificate.SharedKeys.v42668,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 245), mark142, mark245, template231, [
       (EN.Certificate.SharedKeys.v41767, maskMove334), (EN.Certificate.SharedKeys.v42707,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 246), mark142, mark246, template231, [
       (EN.Certificate.SharedKeys.v41768, maskMove334), (EN.Certificate.SharedKeys.v42708,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 247), mark142, mark247, template231, [
       (EN.Certificate.SharedKeys.v41769, maskMove334), (EN.Certificate.SharedKeys.v42709,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 248), mark142, mark248, template231, [
       (EN.Certificate.SharedKeys.v41744, maskMove334), (EN.Certificate.SharedKeys.v42682,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 249), mark142, mark249, template231, [
       (EN.Certificate.SharedKeys.v41771, maskMove334), (EN.Certificate.SharedKeys.v42711,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 250), mark142, mark250, template231, [
       (EN.Certificate.SharedKeys.v41772, maskMove334), (EN.Certificate.SharedKeys.v42712,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 251), mark142, mark251, template231, [
       (EN.Certificate.SharedKeys.v41773, maskMove334), (EN.Certificate.SharedKeys.v42713,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 252), mark142, mark252, template231, [
       (EN.Certificate.SharedKeys.v41770, maskMove334), (EN.Certificate.SharedKeys.v42710,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 253), mark142, mark253, template231, [
       (EN.Certificate.SharedKeys.v41774, maskMove334), (EN.Certificate.SharedKeys.v42715,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 254), mark142, mark254, template231, [
       (EN.Certificate.SharedKeys.v41775, maskMove334), (EN.Certificate.SharedKeys.v42716,
       maskMove691)]⟩,
     ⟨(blockIndex 142), (blockIndex 265), mark142, mark265, template236, [
       (EN.Certificate.SharedKeys.v41469, maskMove424), (EN.Certificate.SharedKeys.v42303,
       maskMove812)]⟩,
     ⟨(blockIndex 142), (blockIndex 267), mark142, mark267, template236, [
       (EN.Certificate.SharedKeys.v41470, maskMove424), (EN.Certificate.SharedKeys.v42304,
       maskMove813)]⟩,
     ⟨(blockIndex 142), (blockIndex 268), mark142, mark268, template236, [
       (EN.Certificate.SharedKeys.v41471, maskMove423), (EN.Certificate.SharedKeys.v42286,
       maskMove812)]⟩,
     ⟨(blockIndex 142), (blockIndex 269), mark142, mark269, template236, [
       (EN.Certificate.SharedKeys.v41476, maskMove424), (EN.Certificate.SharedKeys.v42306,
       maskMove812)]⟩,
     ⟨(blockIndex 142), (blockIndex 270), mark142, mark270, template236, [
       (EN.Certificate.SharedKeys.v41473, maskMove424), (EN.Certificate.SharedKeys.v42305,
       maskMove812)]⟩,
     ⟨(blockIndex 142), (blockIndex 271), mark142, mark271, template236, [
       (EN.Certificate.SharedKeys.v41478, maskMove424), (EN.Certificate.SharedKeys.v42307,
       maskMove812)]⟩,
     ⟨(blockIndex 142), (blockIndex 272), mark142, mark272, template236, [
       (EN.Certificate.SharedKeys.v41474, maskMove424), (EN.Certificate.SharedKeys.v42309,
       maskMove812)]⟩,
     ⟨(blockIndex 142), (blockIndex 273), mark142, mark273, template236, [
       (EN.Certificate.SharedKeys.v41479, maskMove424), (EN.Certificate.SharedKeys.v42310,
       maskMove812)]⟩,
     ⟨(blockIndex 142), (blockIndex 275), mark142, mark275, template237, [
       (EN.Certificate.SharedKeys.v41617, maskMove426), (EN.Certificate.SharedKeys.v42535,
       maskMove815)]⟩,
     ⟨(blockIndex 142), (blockIndex 276), mark142, mark276, template237, [
       (EN.Certificate.SharedKeys.v41608, maskMove426), (EN.Certificate.SharedKeys.v42525,
       maskMove815)]⟩,
     ⟨(blockIndex 142), (blockIndex 277), mark142, mark277, template237, [
       (EN.Certificate.SharedKeys.v41618, maskMove426), (EN.Certificate.SharedKeys.v42536,
       maskMove815)]⟩,
     ⟨(blockIndex 142), (blockIndex 278), mark142, mark278, template237, [
       (EN.Certificate.SharedKeys.v41619, maskMove426), (EN.Certificate.SharedKeys.v42537,
       maskMove815)]⟩,
     ⟨(blockIndex 142), (blockIndex 280), mark142, mark280, template237, [
       (EN.Certificate.SharedKeys.v41620, maskMove426), (EN.Certificate.SharedKeys.v42538,
       maskMove815)]⟩,
     ⟨(blockIndex 142), (blockIndex 281), mark142, mark281, template237, [
       (EN.Certificate.SharedKeys.v41602, maskMove427), (EN.Certificate.SharedKeys.v42518,
       maskMove816)]⟩,
     ⟨(blockIndex 142), (blockIndex 282), mark142, mark282, template237, [
       (EN.Certificate.SharedKeys.v41621, maskMove426), (EN.Certificate.SharedKeys.v42540,
       maskMove815)]⟩,
     ⟨(blockIndex 142), (blockIndex 283), mark142, mark283, template237, [
       (EN.Certificate.SharedKeys.v41622, maskMove426), (EN.Certificate.SharedKeys.v42541,
       maskMove815)]⟩] (by checked_rfl)

end Representatives4992

namespace Representatives5024


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 284), mark142, mark284, template238, [
      (EN.Certificate.SharedKeys.v41732, maskMove430), (EN.Certificate.SharedKeys.v42669,
      maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 285), mark142, mark285, template238, [
       (EN.Certificate.SharedKeys.v41778, maskMove430), (EN.Certificate.SharedKeys.v42719,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 286), mark142, mark286, template238, [
       (EN.Certificate.SharedKeys.v41768, maskMove430), (EN.Certificate.SharedKeys.v42708,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 287), mark142, mark287, template238, [
       (EN.Certificate.SharedKeys.v41779, maskMove430), (EN.Certificate.SharedKeys.v42720,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 288), mark142, mark288, template238, [
       (EN.Certificate.SharedKeys.v41745, maskMove430), (EN.Certificate.SharedKeys.v42683,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 289), mark142, mark289, template238, [
       (EN.Certificate.SharedKeys.v41782, maskMove430), (EN.Certificate.SharedKeys.v42723,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 290), mark142, mark290, template238, [
       (EN.Certificate.SharedKeys.v41781, maskMove430), (EN.Certificate.SharedKeys.v42722,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 291), mark142, mark291, template238, [
       (EN.Certificate.SharedKeys.v41783, maskMove430), (EN.Certificate.SharedKeys.v42724,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 292), mark142, mark292, template238, [
       (EN.Certificate.SharedKeys.v41780, maskMove430), (EN.Certificate.SharedKeys.v42721,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 293), mark142, mark293, template238, [
       (EN.Certificate.SharedKeys.v41784, maskMove430), (EN.Certificate.SharedKeys.v42726,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 294), mark142, mark294, template238, [
       (EN.Certificate.SharedKeys.v41785, maskMove430), (EN.Certificate.SharedKeys.v42727,
       maskMove819)]⟩,
     ⟨(blockIndex 142), (blockIndex 295), mark142, mark295, template232, [
       (EN.Certificate.SharedKeys.v42343, maskMove437), (EN.Certificate.SharedKeys.v43130,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 296), mark142, mark296, template232, [
       (EN.Certificate.SharedKeys.v42334, maskMove437), (EN.Certificate.SharedKeys.v43147,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 297), mark142, mark297, template232, [
       (EN.Certificate.SharedKeys.v42338, maskMove437), (EN.Certificate.SharedKeys.v43148,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 298), mark142, mark298, template232, [
       (EN.Certificate.SharedKeys.v42342, maskMove437), (EN.Certificate.SharedKeys.v43149,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 299), mark142, mark299, template232, [
       (EN.Certificate.SharedKeys.v42335, maskMove437), (EN.Certificate.SharedKeys.v43154,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 300), mark142, mark300, template232, [
       (EN.Certificate.SharedKeys.v42339, maskMove437), (EN.Certificate.SharedKeys.v43155,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 301), mark142, mark301, template232, [
       (EN.Certificate.SharedKeys.v42345, maskMove437), (EN.Certificate.SharedKeys.v43156,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 302), mark142, mark302, template232, [
       (EN.Certificate.SharedKeys.v42336, maskMove437), (EN.Certificate.SharedKeys.v43151,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 303), mark142, mark303, template232, [
       (EN.Certificate.SharedKeys.v42340, maskMove437), (EN.Certificate.SharedKeys.v43152,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 304), mark142, mark304, template232, [
       (EN.Certificate.SharedKeys.v42346, maskMove437), (EN.Certificate.SharedKeys.v43153,
       maskMove826)]⟩,
     ⟨(blockIndex 142), (blockIndex 305), mark142, mark305, template233, [
       (EN.Certificate.SharedKeys.v42875, maskMove445), (EN.Certificate.SharedKeys.v43206,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 306), mark142, mark306, template233, [
       (EN.Certificate.SharedKeys.v42872, maskMove445), (EN.Certificate.SharedKeys.v43223,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 307), mark142, mark307, template233, [
       (EN.Certificate.SharedKeys.v42873, maskMove445), (EN.Certificate.SharedKeys.v43224,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 308), mark142, mark308, template233, [
       (EN.Certificate.SharedKeys.v42874, maskMove445), (EN.Certificate.SharedKeys.v43225,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 309), mark142, mark309, template233, [
       (EN.Certificate.SharedKeys.v42875, maskMove447), (EN.Certificate.SharedKeys.v43196,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 310), mark142, mark310, template233, [
       (EN.Certificate.SharedKeys.v42877, maskMove445), (EN.Certificate.SharedKeys.v43230,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 311), mark142, mark311, template233, [
       (EN.Certificate.SharedKeys.v42879, maskMove445), (EN.Certificate.SharedKeys.v43231,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 312), mark142, mark312, template233, [
       (EN.Certificate.SharedKeys.v42881, maskMove445), (EN.Certificate.SharedKeys.v43232,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 313), mark142, mark313, template233, [
       (EN.Certificate.SharedKeys.v42877, maskMove447), (EN.Certificate.SharedKeys.v43227,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 314), mark142, mark314, template233, [
       (EN.Certificate.SharedKeys.v42879, maskMove447), (EN.Certificate.SharedKeys.v43228,
       maskMove830)]⟩,
     ⟨(blockIndex 142), (blockIndex 315), mark142, mark315, template233, [
       (EN.Certificate.SharedKeys.v42881, maskMove447), (EN.Certificate.SharedKeys.v43229,
       maskMove830)]⟩] (by checked_rfl)

end Representatives5024

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5056


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 316), mark142, mark316, template234, [
      (EN.Certificate.SharedKeys.v42955, maskMove457), (EN.Certificate.SharedKeys.v43271,
      maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 317), mark142, mark317, template234, [
       (EN.Certificate.SharedKeys.v42972, maskMove457), (EN.Certificate.SharedKeys.v43289,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 318), mark142, mark318, template234, [
       (EN.Certificate.SharedKeys.v42973, maskMove457), (EN.Certificate.SharedKeys.v43290,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 319), mark142, mark319, template234, [
       (EN.Certificate.SharedKeys.v42974, maskMove457), (EN.Certificate.SharedKeys.v43291,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 320), mark142, mark320, template234, [
       (EN.Certificate.SharedKeys.v42976, maskMove457), (EN.Certificate.SharedKeys.v43295,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 321), mark142, mark321, template234, [
       (EN.Certificate.SharedKeys.v42977, maskMove457), (EN.Certificate.SharedKeys.v43296,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 322), mark142, mark322, template234, [
       (EN.Certificate.SharedKeys.v42978, maskMove457), (EN.Certificate.SharedKeys.v43297,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 323), mark142, mark323, template234, [
       (EN.Certificate.SharedKeys.v42975, maskMove457), (EN.Certificate.SharedKeys.v43275,
       maskMove843)]⟩,
     ⟨(blockIndex 142), (blockIndex 324), mark142, mark324, template234, [
       (EN.Certificate.SharedKeys.v42979, maskMove457), (EN.Certificate.SharedKeys.v43292,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 325), mark142, mark325, template234, [
       (EN.Certificate.SharedKeys.v42980, maskMove457), (EN.Certificate.SharedKeys.v43293,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 326), mark142, mark326, template234, [
       (EN.Certificate.SharedKeys.v42981, maskMove457), (EN.Certificate.SharedKeys.v43294,
       maskMove841)]⟩,
     ⟨(blockIndex 142), (blockIndex 327), mark142, mark327, template235, [
       (EN.Certificate.SharedKeys.v43021, maskMove466), (EN.Certificate.SharedKeys.v43324,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 328), mark142, mark328, template235, [
       (EN.Certificate.SharedKeys.v43036, maskMove466), (EN.Certificate.SharedKeys.v43342,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 329), mark142, mark329, template235, [
       (EN.Certificate.SharedKeys.v43037, maskMove466), (EN.Certificate.SharedKeys.v43343,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 330), mark142, mark330, template235, [
       (EN.Certificate.SharedKeys.v43038, maskMove466), (EN.Certificate.SharedKeys.v43344,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 331), mark142, mark331, template235, [
       (EN.Certificate.SharedKeys.v43021, maskMove468), (EN.Certificate.SharedKeys.v43317,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 332), mark142, mark332, template235, [
       (EN.Certificate.SharedKeys.v43040, maskMove466), (EN.Certificate.SharedKeys.v43348,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 333), mark142, mark333, template235, [
       (EN.Certificate.SharedKeys.v43041, maskMove466), (EN.Certificate.SharedKeys.v43349,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 334), mark142, mark334, template235, [
       (EN.Certificate.SharedKeys.v43042, maskMove466), (EN.Certificate.SharedKeys.v43350,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 335), mark142, mark335, template235, [
       (EN.Certificate.SharedKeys.v43039, maskMove466), (EN.Certificate.SharedKeys.v43328,
       maskMove850)]⟩,
     ⟨(blockIndex 142), (blockIndex 336), mark142, mark336, template235, [
       (EN.Certificate.SharedKeys.v43040, maskMove468), (EN.Certificate.SharedKeys.v43345,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 337), mark142, mark337, template235, [
       (EN.Certificate.SharedKeys.v43041, maskMove468), (EN.Certificate.SharedKeys.v43346,
       maskMove848)]⟩,
     ⟨(blockIndex 142), (blockIndex 338), mark142, mark338, template235, [
       (EN.Certificate.SharedKeys.v43042, maskMove468), (EN.Certificate.SharedKeys.v43347,
       maskMove848)]⟩,
     ⟨(blockIndex 144), (blockIndex 144), mark144, mark144, template226, [
       (EN.Certificate.SharedKeys.v35841, maskMove268), (EN.Certificate.SharedKeys.v40530,
       maskMove636)]⟩,
     ⟨(blockIndex 144), (blockIndex 145), mark144, mark145, template226, [
       (EN.Certificate.SharedKeys.v35842, maskMove269), (EN.Certificate.SharedKeys.v40515,
       maskMove637)]⟩,
     ⟨(blockIndex 144), (blockIndex 146), mark144, mark146, template226, [
       (EN.Certificate.SharedKeys.v35843, maskMove268), (EN.Certificate.SharedKeys.v40531,
       maskMove636)]⟩,
     ⟨(blockIndex 144), (blockIndex 148), mark144, mark148, template226, [
       (EN.Certificate.SharedKeys.v35845, maskMove268), (EN.Certificate.SharedKeys.v40532,
       maskMove636)]⟩,
     ⟨(blockIndex 144), (blockIndex 149), mark144, mark149, template226, [
       (EN.Certificate.SharedKeys.v35844, maskMove269), (EN.Certificate.SharedKeys.v40534,
       maskMove637)]⟩,
     ⟨(blockIndex 144), (blockIndex 152), mark144, mark152, template227, [
       (EN.Certificate.SharedKeys.v37579, maskMove272), (EN.Certificate.SharedKeys.v40673,
       maskMove640)]⟩,
     ⟨(blockIndex 144), (blockIndex 154), mark144, mark154, template227, [
       (EN.Certificate.SharedKeys.v37594, maskMove272), (EN.Certificate.SharedKeys.v40682,
       maskMove640)]⟩,
     ⟨(blockIndex 144), (blockIndex 157), mark144, mark157, template227, [
       (EN.Certificate.SharedKeys.v37595, maskMove272), (EN.Certificate.SharedKeys.v40683,
       maskMove640)]⟩,
     ⟨(blockIndex 144), (blockIndex 158), mark144, mark158, template227, [
       (EN.Certificate.SharedKeys.v37591, maskMove274), (EN.Certificate.SharedKeys.v40667,
       maskMove642)]⟩] (by checked_rfl)

end Representatives5056

namespace Representatives5088


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 144), (blockIndex 159), mark144, mark159, template227, [
      (EN.Certificate.SharedKeys.v37596, maskMove272), (EN.Certificate.SharedKeys.v40685,
      maskMove640)]⟩,
     ⟨(blockIndex 144), (blockIndex 161), mark144, mark161, template228, [
       (EN.Certificate.SharedKeys.v37755, maskMove278), (EN.Certificate.SharedKeys.v40762,
       maskMove646)]⟩,
     ⟨(blockIndex 144), (blockIndex 162), mark144, mark162, template228, [
       (EN.Certificate.SharedKeys.v37765, maskMove278), (EN.Certificate.SharedKeys.v40790,
       maskMove646)]⟩,
     ⟨(blockIndex 144), (blockIndex 164), mark144, mark164, template228, [
       (EN.Certificate.SharedKeys.v37789, maskMove278), (EN.Certificate.SharedKeys.v40800,
       maskMove646)]⟩,
     ⟨(blockIndex 144), (blockIndex 165), mark144, mark165, template228, [
       (EN.Certificate.SharedKeys.v37776, maskMove278), (EN.Certificate.SharedKeys.v40772,
       maskMove646)]⟩,
     ⟨(blockIndex 144), (blockIndex 166), mark144, mark166, template228, [
       (EN.Certificate.SharedKeys.v37790, maskMove278), (EN.Certificate.SharedKeys.v40802,
       maskMove646)]⟩,
     ⟨(blockIndex 144), (blockIndex 168), mark144, mark168, template228, [
       (EN.Certificate.SharedKeys.v37792, maskMove278), (EN.Certificate.SharedKeys.v40803,
       maskMove646)]⟩,
     ⟨(blockIndex 144), (blockIndex 169), mark144, mark169, template228, [
       (EN.Certificate.SharedKeys.v37791, maskMove278), (EN.Certificate.SharedKeys.v40801,
       maskMove646)]⟩,
     ⟨(blockIndex 144), (blockIndex 170), mark144, mark170, template228, [
       (EN.Certificate.SharedKeys.v37793, maskMove278), (EN.Certificate.SharedKeys.v40805,
       maskMove646)]⟩,
     ⟨(blockIndex 144), (blockIndex 226), mark144, mark226, template229, [
       (EN.Certificate.SharedKeys.v41470, maskMove327), (EN.Certificate.SharedKeys.v42304,
       maskMove685)]⟩,
     ⟨(blockIndex 144), (blockIndex 228), mark144, mark228, template229, [
       (EN.Certificate.SharedKeys.v41472, maskMove325), (EN.Certificate.SharedKeys.v42287,
       maskMove684)]⟩,
     ⟨(blockIndex 144), (blockIndex 229), mark144, mark229, template229, [
       (EN.Certificate.SharedKeys.v41473, maskMove328), (EN.Certificate.SharedKeys.v42305,
       maskMove685)]⟩,
     ⟨(blockIndex 144), (blockIndex 230), mark144, mark230, template229, [
       (EN.Certificate.SharedKeys.v41478, maskMove328), (EN.Certificate.SharedKeys.v42307,
       maskMove685)]⟩,
     ⟨(blockIndex 144), (blockIndex 231), mark144, mark231, template229, [
       (EN.Certificate.SharedKeys.v41476, maskMove328), (EN.Certificate.SharedKeys.v42306,
       maskMove685)]⟩,
     ⟨(blockIndex 144), (blockIndex 232), mark144, mark232, template229, [
       (EN.Certificate.SharedKeys.v41475, maskMove328), (EN.Certificate.SharedKeys.v42311,
       maskMove685)]⟩,
     ⟨(blockIndex 144), (blockIndex 233), mark144, mark233, template229, [
       (EN.Certificate.SharedKeys.v41477, maskMove328), (EN.Certificate.SharedKeys.v42312,
       maskMove685)]⟩,
     ⟨(blockIndex 144), (blockIndex 235), mark144, mark235, template230, [
       (EN.Certificate.SharedKeys.v41609, maskMove330), (EN.Certificate.SharedKeys.v42526,
       maskMove687)]⟩,
     ⟨(blockIndex 144), (blockIndex 236), mark144, mark236, template230, [
       (EN.Certificate.SharedKeys.v41618, maskMove330), (EN.Certificate.SharedKeys.v42536,
       maskMove687)]⟩,
     ⟨(blockIndex 144), (blockIndex 237), mark144, mark237, template230, [
       (EN.Certificate.SharedKeys.v41625, maskMove330), (EN.Certificate.SharedKeys.v42544,
       maskMove687)]⟩,
     ⟨(blockIndex 144), (blockIndex 239), mark144, mark239, template230, [
       (EN.Certificate.SharedKeys.v41626, maskMove330), (EN.Certificate.SharedKeys.v42545,
       maskMove687)]⟩,
     ⟨(blockIndex 144), (blockIndex 241), mark144, mark241, template230, [
       (EN.Certificate.SharedKeys.v41601, maskMove331), (EN.Certificate.SharedKeys.v42517,
       maskMove688)]⟩,
     ⟨(blockIndex 144), (blockIndex 242), mark144, mark242, template230, [
       (EN.Certificate.SharedKeys.v41627, maskMove330), (EN.Certificate.SharedKeys.v42547,
       maskMove687)]⟩,
     ⟨(blockIndex 144), (blockIndex 243), mark144, mark243, template230, [
       (EN.Certificate.SharedKeys.v41628, maskMove330), (EN.Certificate.SharedKeys.v42548,
       maskMove687)]⟩,
     ⟨(blockIndex 144), (blockIndex 244), mark144, mark244, template231, [
       (EN.Certificate.SharedKeys.v41733, maskMove334), (EN.Certificate.SharedKeys.v42670,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 245), mark144, mark245, template231, [
       (EN.Certificate.SharedKeys.v41769, maskMove334), (EN.Certificate.SharedKeys.v42709,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 246), mark144, mark246, template231, [
       (EN.Certificate.SharedKeys.v41779, maskMove334), (EN.Certificate.SharedKeys.v42720,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 247), mark144, mark247, template231, [
       (EN.Certificate.SharedKeys.v41788, maskMove334), (EN.Certificate.SharedKeys.v42730,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 248), mark144, mark248, template231, [
       (EN.Certificate.SharedKeys.v41746, maskMove334), (EN.Certificate.SharedKeys.v42684,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 249), mark144, mark249, template231, [
       (EN.Certificate.SharedKeys.v41790, maskMove334), (EN.Certificate.SharedKeys.v42732,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 250), mark144, mark250, template231, [
       (EN.Certificate.SharedKeys.v41791, maskMove334), (EN.Certificate.SharedKeys.v42733,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 251), mark144, mark251, template231, [
       (EN.Certificate.SharedKeys.v41792, maskMove334), (EN.Certificate.SharedKeys.v42734,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 252), mark144, mark252, template231, [
       (EN.Certificate.SharedKeys.v41789, maskMove334), (EN.Certificate.SharedKeys.v42731,
       maskMove691)]⟩] (by checked_rfl)

end Representatives5088

end EN.Certificate.ReplayFlagActions.Block334
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock334.B0010 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5120


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 144), (blockIndex 253), mark144, mark253, template231, [
      (EN.Certificate.SharedKeys.v41793, maskMove334), (EN.Certificate.SharedKeys.v42736,
      maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 254), mark144, mark254, template231, [
       (EN.Certificate.SharedKeys.v41794, maskMove334), (EN.Certificate.SharedKeys.v42737,
       maskMove691)]⟩,
     ⟨(blockIndex 144), (blockIndex 295), mark144, mark295, template232, [
       (EN.Certificate.SharedKeys.v42375, maskMove437), (EN.Certificate.SharedKeys.v43131,
       maskMove826)]⟩,
     ⟨(blockIndex 144), (blockIndex 296), mark144, mark296, template232, [
       (EN.Certificate.SharedKeys.v42342, maskMove437), (EN.Certificate.SharedKeys.v43149,
       maskMove826)]⟩,
     ⟨(blockIndex 144), (blockIndex 298), mark144, mark298, template232, [
       (EN.Certificate.SharedKeys.v42374, maskMove437), (EN.Certificate.SharedKeys.v43159,
       maskMove826)]⟩,
     ⟨(blockIndex 144), (blockIndex 299), mark144, mark299, template232, [
       (EN.Certificate.SharedKeys.v42353, maskMove437), (EN.Certificate.SharedKeys.v43163,
       maskMove826)]⟩,
     ⟨(blockIndex 144), (blockIndex 301), mark144, mark301, template232, [
       (EN.Certificate.SharedKeys.v42377, maskMove437), (EN.Certificate.SharedKeys.v43164,
       maskMove826)]⟩,
     ⟨(blockIndex 144), (blockIndex 302), mark144, mark302, template232, [
       (EN.Certificate.SharedKeys.v42362, maskMove437), (EN.Certificate.SharedKeys.v43161,
       maskMove826)]⟩,
     ⟨(blockIndex 144), (blockIndex 304), mark144, mark304, template232, [
       (EN.Certificate.SharedKeys.v42378, maskMove437), (EN.Certificate.SharedKeys.v43162,
       maskMove826)]⟩,
     ⟨(blockIndex 144), (blockIndex 305), mark144, mark305, template233, [
       (EN.Certificate.SharedKeys.v42876, maskMove443), (EN.Certificate.SharedKeys.v43207,
       maskMove830)]⟩,
     ⟨(blockIndex 144), (blockIndex 306), mark144, mark306, template233, [
       (EN.Certificate.SharedKeys.v42874, maskMove445), (EN.Certificate.SharedKeys.v43225,
       maskMove830)]⟩,
     ⟨(blockIndex 144), (blockIndex 308), mark144, mark308, template233, [
       (EN.Certificate.SharedKeys.v42882, maskMove445), (EN.Certificate.SharedKeys.v43235,
       maskMove830)]⟩,
     ⟨(blockIndex 144), (blockIndex 309), mark144, mark309, template233, [
       (EN.Certificate.SharedKeys.v42876, maskMove444), (EN.Certificate.SharedKeys.v43197,
       maskMove830)]⟩,
     ⟨(blockIndex 144), (blockIndex 310), mark144, mark310, template233, [
       (EN.Certificate.SharedKeys.v42884, maskMove445), (EN.Certificate.SharedKeys.v43239,
       maskMove830)]⟩,
     ⟨(blockIndex 144), (blockIndex 312), mark144, mark312, template233, [
       (EN.Certificate.SharedKeys.v42886, maskMove445), (EN.Certificate.SharedKeys.v43240,
       maskMove830)]⟩,
     ⟨(blockIndex 144), (blockIndex 313), mark144, mark313, template233, [
       (EN.Certificate.SharedKeys.v42884, maskMove447), (EN.Certificate.SharedKeys.v43237,
       maskMove830)]⟩,
     ⟨(blockIndex 144), (blockIndex 315), mark144, mark315, template233, [
       (EN.Certificate.SharedKeys.v42886, maskMove447), (EN.Certificate.SharedKeys.v43238,
       maskMove830)]⟩,
     ⟨(blockIndex 144), (blockIndex 316), mark144, mark316, template234, [
       (EN.Certificate.SharedKeys.v42956, maskMove457), (EN.Certificate.SharedKeys.v43272,
       maskMove841)]⟩,
     ⟨(blockIndex 144), (blockIndex 317), mark144, mark317, template234, [
       (EN.Certificate.SharedKeys.v42974, maskMove457), (EN.Certificate.SharedKeys.v43291,
       maskMove841)]⟩,
     ⟨(blockIndex 144), (blockIndex 319), mark144, mark319, template234, [
       (EN.Certificate.SharedKeys.v42984, maskMove457), (EN.Certificate.SharedKeys.v43300,
       maskMove841)]⟩,
     ⟨(blockIndex 144), (blockIndex 320), mark144, mark320, template234, [
       (EN.Certificate.SharedKeys.v42986, maskMove457), (EN.Certificate.SharedKeys.v43302,
       maskMove841)]⟩,
     ⟨(blockIndex 144), (blockIndex 322), mark144, mark322, template234, [
       (EN.Certificate.SharedKeys.v42987, maskMove457), (EN.Certificate.SharedKeys.v43303,
       maskMove841)]⟩,
     ⟨(blockIndex 144), (blockIndex 323), mark144, mark323, template234, [
       (EN.Certificate.SharedKeys.v42985, maskMove457), (EN.Certificate.SharedKeys.v43276,
       maskMove843)]⟩,
     ⟨(blockIndex 144), (blockIndex 324), mark144, mark324, template234, [
       (EN.Certificate.SharedKeys.v42988, maskMove457), (EN.Certificate.SharedKeys.v43294,
       maskMove843)]⟩,
     ⟨(blockIndex 144), (blockIndex 326), mark144, mark326, template234, [
       (EN.Certificate.SharedKeys.v42989, maskMove457), (EN.Certificate.SharedKeys.v43301,
       maskMove841)]⟩,
     ⟨(blockIndex 144), (blockIndex 327), mark144, mark327, template235, [
       (EN.Certificate.SharedKeys.v43022, maskMove466), (EN.Certificate.SharedKeys.v43325,
       maskMove848)]⟩,
     ⟨(blockIndex 144), (blockIndex 328), mark144, mark328, template235, [
       (EN.Certificate.SharedKeys.v43038, maskMove466), (EN.Certificate.SharedKeys.v43344,
       maskMove848)]⟩,
     ⟨(blockIndex 144), (blockIndex 330), mark144, mark330, template235, [
       (EN.Certificate.SharedKeys.v43045, maskMove466), (EN.Certificate.SharedKeys.v43353,
       maskMove848)]⟩,
     ⟨(blockIndex 144), (blockIndex 331), mark144, mark331, template235, [
       (EN.Certificate.SharedKeys.v43022, maskMove468), (EN.Certificate.SharedKeys.v43318,
       maskMove848)]⟩,
     ⟨(blockIndex 144), (blockIndex 332), mark144, mark332, template235, [
       (EN.Certificate.SharedKeys.v43047, maskMove466), (EN.Certificate.SharedKeys.v43355,
       maskMove848)]⟩,
     ⟨(blockIndex 144), (blockIndex 334), mark144, mark334, template235, [
       (EN.Certificate.SharedKeys.v43048, maskMove466), (EN.Certificate.SharedKeys.v43356,
       maskMove848)]⟩,
     ⟨(blockIndex 144), (blockIndex 335), mark144, mark335, template235, [
       (EN.Certificate.SharedKeys.v43046, maskMove466), (EN.Certificate.SharedKeys.v43329,
       maskMove850)]⟩] (by checked_rfl)

end Representatives5120

namespace Representatives5152


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 144), (blockIndex 336), mark144, mark336, template235, [
      (EN.Certificate.SharedKeys.v43047, maskMove468), (EN.Certificate.SharedKeys.v43347,
      maskMove850)]⟩,
     ⟨(blockIndex 144), (blockIndex 338), mark144, mark338, template235, [
       (EN.Certificate.SharedKeys.v43048, maskMove468), (EN.Certificate.SharedKeys.v43354,
       maskMove848)]⟩,
     ⟨(blockIndex 145), (blockIndex 145), mark145, mark145, template226, [
       (EN.Certificate.SharedKeys.v35847, maskMove268), (EN.Certificate.SharedKeys.v40513,
       maskMove636)]⟩,
     ⟨(blockIndex 145), (blockIndex 146), mark145, mark146, template226, [
       (EN.Certificate.SharedKeys.v35848, maskMove268), (EN.Certificate.SharedKeys.v40516,
       maskMove636)]⟩,
     ⟨(blockIndex 145), (blockIndex 148), mark145, mark148, template226, [
       (EN.Certificate.SharedKeys.v35851, maskMove268), (EN.Certificate.SharedKeys.v40517,
       maskMove636)]⟩,
     ⟨(blockIndex 145), (blockIndex 149), mark145, mark149, template226, [
       (EN.Certificate.SharedKeys.v35850, maskMove268), (EN.Certificate.SharedKeys.v40520,
       maskMove636)]⟩,
     ⟨(blockIndex 145), (blockIndex 152), mark145, mark152, template227, [
       (EN.Certificate.SharedKeys.v37578, maskMove272), (EN.Certificate.SharedKeys.v40663,
       maskMove640)]⟩,
     ⟨(blockIndex 145), (blockIndex 154), mark145, mark154, template227, [
       (EN.Certificate.SharedKeys.v37589, maskMove272), (EN.Certificate.SharedKeys.v40664,
       maskMove640)]⟩,
     ⟨(blockIndex 145), (blockIndex 158), mark145, mark158, template227, [
       (EN.Certificate.SharedKeys.v37590, maskMove272), (EN.Certificate.SharedKeys.v40665,
       maskMove640)]⟩,
     ⟨(blockIndex 145), (blockIndex 159), mark145, mark159, template227, [
       (EN.Certificate.SharedKeys.v37592, maskMove272), (EN.Certificate.SharedKeys.v40669,
       maskMove640)]⟩,
     ⟨(blockIndex 145), (blockIndex 161), mark145, mark161, template228, [
       (EN.Certificate.SharedKeys.v37754, maskMove278), (EN.Certificate.SharedKeys.v40760,
       maskMove646)]⟩,
     ⟨(blockIndex 145), (blockIndex 162), mark145, mark162, template228, [
       (EN.Certificate.SharedKeys.v37764, maskMove278), (EN.Certificate.SharedKeys.v40780,
       maskMove646)]⟩,
     ⟨(blockIndex 145), (blockIndex 164), mark145, mark164, template228, [
       (EN.Certificate.SharedKeys.v37783, maskMove278), (EN.Certificate.SharedKeys.v40781,
       maskMove646)]⟩,
     ⟨(blockIndex 145), (blockIndex 165), mark145, mark165, template228, [
       (EN.Certificate.SharedKeys.v37775, maskMove278), (EN.Certificate.SharedKeys.v40770,
       maskMove646)]⟩,
     ⟨(blockIndex 145), (blockIndex 166), mark145, mark166, template228, [
       (EN.Certificate.SharedKeys.v37784, maskMove278), (EN.Certificate.SharedKeys.v40783,
       maskMove646)]⟩,
     ⟨(blockIndex 145), (blockIndex 168), mark145, mark168, template228, [
       (EN.Certificate.SharedKeys.v37786, maskMove278), (EN.Certificate.SharedKeys.v40784,
       maskMove646)]⟩,
     ⟨(blockIndex 145), (blockIndex 169), mark145, mark169, template228, [
       (EN.Certificate.SharedKeys.v37785, maskMove278), (EN.Certificate.SharedKeys.v40782,
       maskMove646)]⟩,
     ⟨(blockIndex 145), (blockIndex 170), mark145, mark170, template228, [
       (EN.Certificate.SharedKeys.v37787, maskMove278), (EN.Certificate.SharedKeys.v40786,
       maskMove646)]⟩,
     ⟨(blockIndex 145), (blockIndex 228), mark145, mark228, template229, [
       (EN.Certificate.SharedKeys.v41470, maskMove325), (EN.Certificate.SharedKeys.v42284,
       maskMove685)]⟩,
     ⟨(blockIndex 145), (blockIndex 229), mark145, mark229, template229, [
       (EN.Certificate.SharedKeys.v41473, maskMove326), (EN.Certificate.SharedKeys.v42288,
       maskMove685)]⟩,
     ⟨(blockIndex 145), (blockIndex 230), mark145, mark230, template229, [
       (EN.Certificate.SharedKeys.v41475, maskMove326), (EN.Certificate.SharedKeys.v42290,
       maskMove685)]⟩,
     ⟨(blockIndex 145), (blockIndex 231), mark145, mark231, template229, [
       (EN.Certificate.SharedKeys.v41474, maskMove326), (EN.Certificate.SharedKeys.v42289,
       maskMove685)]⟩,
     ⟨(blockIndex 145), (blockIndex 232), mark145, mark232, template229, [
       (EN.Certificate.SharedKeys.v41478, maskMove326), (EN.Certificate.SharedKeys.v42294,
       maskMove685)]⟩,
     ⟨(blockIndex 145), (blockIndex 233), mark145, mark233, template229, [
       (EN.Certificate.SharedKeys.v41479, maskMove326), (EN.Certificate.SharedKeys.v42295,
       maskMove685)]⟩,
     ⟨(blockIndex 145), (blockIndex 235), mark145, mark235, template230, [
       (EN.Certificate.SharedKeys.v41596, maskMove330), (EN.Certificate.SharedKeys.v42512,
       maskMove687)]⟩,
     ⟨(blockIndex 145), (blockIndex 236), mark145, mark236, template230, [
       (EN.Certificate.SharedKeys.v41597, maskMove330), (EN.Certificate.SharedKeys.v42513,
       maskMove687)]⟩,
     ⟨(blockIndex 145), (blockIndex 237), mark145, mark237, template230, [
       (EN.Certificate.SharedKeys.v41598, maskMove330), (EN.Certificate.SharedKeys.v42514,
       maskMove687)]⟩,
     ⟨(blockIndex 145), (blockIndex 241), mark145, mark241, template230, [
       (EN.Certificate.SharedKeys.v41599, maskMove330), (EN.Certificate.SharedKeys.v42515,
       maskMove687)]⟩,
     ⟨(blockIndex 145), (blockIndex 242), mark145, mark242, template230, [
       (EN.Certificate.SharedKeys.v41603, maskMove330), (EN.Certificate.SharedKeys.v42520,
       maskMove687)]⟩,
     ⟨(blockIndex 145), (blockIndex 243), mark145, mark243, template230, [
       (EN.Certificate.SharedKeys.v41604, maskMove330), (EN.Certificate.SharedKeys.v42521,
       maskMove687)]⟩,
     ⟨(blockIndex 145), (blockIndex 244), mark145, mark244, template231, [
       (EN.Certificate.SharedKeys.v41730, maskMove334), (EN.Certificate.SharedKeys.v42667,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 245), mark145, mark245, template231, [
       (EN.Certificate.SharedKeys.v41756, maskMove334), (EN.Certificate.SharedKeys.v42695,
       maskMove691)]⟩] (by checked_rfl)

end Representatives5152

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5184


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 145), (blockIndex 246), mark145, mark246, template231, [
      (EN.Certificate.SharedKeys.v41757, maskMove334), (EN.Certificate.SharedKeys.v42696,
      maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 247), mark145, mark247, template231, [
       (EN.Certificate.SharedKeys.v41758, maskMove334), (EN.Certificate.SharedKeys.v42697,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 248), mark145, mark248, template231, [
       (EN.Certificate.SharedKeys.v41743, maskMove334), (EN.Certificate.SharedKeys.v42681,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 249), mark145, mark249, template231, [
       (EN.Certificate.SharedKeys.v41760, maskMove334), (EN.Certificate.SharedKeys.v42699,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 250), mark145, mark250, template231, [
       (EN.Certificate.SharedKeys.v41761, maskMove334), (EN.Certificate.SharedKeys.v42700,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 251), mark145, mark251, template231, [
       (EN.Certificate.SharedKeys.v41762, maskMove334), (EN.Certificate.SharedKeys.v42701,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 252), mark145, mark252, template231, [
       (EN.Certificate.SharedKeys.v41759, maskMove334), (EN.Certificate.SharedKeys.v42698,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 253), mark145, mark253, template231, [
       (EN.Certificate.SharedKeys.v41763, maskMove334), (EN.Certificate.SharedKeys.v42703,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 254), mark145, mark254, template231, [
       (EN.Certificate.SharedKeys.v41764, maskMove334), (EN.Certificate.SharedKeys.v42704,
       maskMove691)]⟩,
     ⟨(blockIndex 145), (blockIndex 295), mark145, mark295, template232, [
       (EN.Certificate.SharedKeys.v42380, maskMove437), (EN.Certificate.SharedKeys.v43129,
       maskMove826)]⟩,
     ⟨(blockIndex 145), (blockIndex 296), mark145, mark296, template232, [
       (EN.Certificate.SharedKeys.v42344, maskMove437), (EN.Certificate.SharedKeys.v43139,
       maskMove826)]⟩,
     ⟨(blockIndex 145), (blockIndex 298), mark145, mark298, template232, [
       (EN.Certificate.SharedKeys.v42376, maskMove437), (EN.Certificate.SharedKeys.v43140,
       maskMove826)]⟩,
     ⟨(blockIndex 145), (blockIndex 299), mark145, mark299, template232, [
       (EN.Certificate.SharedKeys.v42355, maskMove437), (EN.Certificate.SharedKeys.v43144,
       maskMove826)]⟩,
     ⟨(blockIndex 145), (blockIndex 301), mark145, mark301, template232, [
       (EN.Certificate.SharedKeys.v42384, maskMove437), (EN.Certificate.SharedKeys.v43145,
       maskMove826)]⟩,
     ⟨(blockIndex 145), (blockIndex 302), mark145, mark302, template232, [
       (EN.Certificate.SharedKeys.v42364, maskMove437), (EN.Certificate.SharedKeys.v43142,
       maskMove826)]⟩,
     ⟨(blockIndex 145), (blockIndex 304), mark145, mark304, template232, [
       (EN.Certificate.SharedKeys.v42385, maskMove437), (EN.Certificate.SharedKeys.v43143,
       maskMove826)]⟩,
     ⟨(blockIndex 145), (blockIndex 305), mark145, mark305, template233, [
       (EN.Certificate.SharedKeys.v42874, maskMove443), (EN.Certificate.SharedKeys.v43205,
       maskMove830)]⟩,
     ⟨(blockIndex 145), (blockIndex 306), mark145, mark306, template233, [
       (EN.Certificate.SharedKeys.v42876, maskMove445), (EN.Certificate.SharedKeys.v43215,
       maskMove830)]⟩,
     ⟨(blockIndex 145), (blockIndex 308), mark145, mark308, template233, [
       (EN.Certificate.SharedKeys.v42883, maskMove445), (EN.Certificate.SharedKeys.v43216,
       maskMove830)]⟩,
     ⟨(blockIndex 145), (blockIndex 309), mark145, mark309, template233, [
       (EN.Certificate.SharedKeys.v42874, maskMove444), (EN.Certificate.SharedKeys.v43195,
       maskMove830)]⟩,
     ⟨(blockIndex 145), (blockIndex 310), mark145, mark310, template233, [
       (EN.Certificate.SharedKeys.v42884, maskMove443), (EN.Certificate.SharedKeys.v43220,
       maskMove830)]⟩,
     ⟨(blockIndex 145), (blockIndex 312), mark145, mark312, template233, [
       (EN.Certificate.SharedKeys.v42885, maskMove443), (EN.Certificate.SharedKeys.v43221,
       maskMove830)]⟩,
     ⟨(blockIndex 145), (blockIndex 313), mark145, mark313, template233, [
       (EN.Certificate.SharedKeys.v42884, maskMove444), (EN.Certificate.SharedKeys.v43218,
       maskMove830)]⟩,
     ⟨(blockIndex 145), (blockIndex 315), mark145, mark315, template233, [
       (EN.Certificate.SharedKeys.v42885, maskMove444), (EN.Certificate.SharedKeys.v43219,
       maskMove830)]⟩,
     ⟨(blockIndex 145), (blockIndex 316), mark145, mark316, template234, [
       (EN.Certificate.SharedKeys.v42954, maskMove457), (EN.Certificate.SharedKeys.v43270,
       maskMove841)]⟩,
     ⟨(blockIndex 145), (blockIndex 317), mark145, mark317, template234, [
       (EN.Certificate.SharedKeys.v42964, maskMove457), (EN.Certificate.SharedKeys.v43281,
       maskMove841)]⟩,
     ⟨(blockIndex 145), (blockIndex 319), mark145, mark319, template234, [
       (EN.Certificate.SharedKeys.v42965, maskMove457), (EN.Certificate.SharedKeys.v43282,
       maskMove841)]⟩,
     ⟨(blockIndex 145), (blockIndex 320), mark145, mark320, template234, [
       (EN.Certificate.SharedKeys.v42967, maskMove457), (EN.Certificate.SharedKeys.v43286,
       maskMove841)]⟩,
     ⟨(blockIndex 145), (blockIndex 322), mark145, mark322, template234, [
       (EN.Certificate.SharedKeys.v42968, maskMove457), (EN.Certificate.SharedKeys.v43287,
       maskMove841)]⟩,
     ⟨(blockIndex 145), (blockIndex 323), mark145, mark323, template234, [
       (EN.Certificate.SharedKeys.v42966, maskMove457), (EN.Certificate.SharedKeys.v43274,
       maskMove843)]⟩,
     ⟨(blockIndex 145), (blockIndex 324), mark145, mark324, template234, [
       (EN.Certificate.SharedKeys.v42969, maskMove457), (EN.Certificate.SharedKeys.v43284,
       maskMove841)]⟩,
     ⟨(blockIndex 145), (blockIndex 326), mark145, mark326, template234, [
       (EN.Certificate.SharedKeys.v42970, maskMove457), (EN.Certificate.SharedKeys.v43285,
       maskMove841)]⟩] (by checked_rfl)

end Representatives5184

namespace Representatives5216


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 145), (blockIndex 327), mark145, mark327, template235, [
      (EN.Certificate.SharedKeys.v43020, maskMove466), (EN.Certificate.SharedKeys.v43323,
      maskMove848)]⟩,
     ⟨(blockIndex 145), (blockIndex 328), mark145, mark328, template235, [
       (EN.Certificate.SharedKeys.v43030, maskMove466), (EN.Certificate.SharedKeys.v43334,
       maskMove848)]⟩,
     ⟨(blockIndex 145), (blockIndex 330), mark145, mark330, template235, [
       (EN.Certificate.SharedKeys.v43031, maskMove466), (EN.Certificate.SharedKeys.v43335,
       maskMove848)]⟩,
     ⟨(blockIndex 145), (blockIndex 331), mark145, mark331, template235, [
       (EN.Certificate.SharedKeys.v43020, maskMove468), (EN.Certificate.SharedKeys.v43316,
       maskMove848)]⟩,
     ⟨(blockIndex 145), (blockIndex 332), mark145, mark332, template235, [
       (EN.Certificate.SharedKeys.v43033, maskMove466), (EN.Certificate.SharedKeys.v43339,
       maskMove848)]⟩,
     ⟨(blockIndex 145), (blockIndex 334), mark145, mark334, template235, [
       (EN.Certificate.SharedKeys.v43034, maskMove466), (EN.Certificate.SharedKeys.v43340,
       maskMove848)]⟩,
     ⟨(blockIndex 145), (blockIndex 335), mark145, mark335, template235, [
       (EN.Certificate.SharedKeys.v43032, maskMove466), (EN.Certificate.SharedKeys.v43327,
       maskMove850)]⟩,
     ⟨(blockIndex 145), (blockIndex 336), mark145, mark336, template235, [
       (EN.Certificate.SharedKeys.v43033, maskMove468), (EN.Certificate.SharedKeys.v43337,
       maskMove848)]⟩,
     ⟨(blockIndex 145), (blockIndex 338), mark145, mark338, template235, [
       (EN.Certificate.SharedKeys.v43034, maskMove468), (EN.Certificate.SharedKeys.v43338,
       maskMove848)]⟩,
     ⟨(blockIndex 146), (blockIndex 146), mark146, mark146, template226, [
       (EN.Certificate.SharedKeys.v35852, maskMove268), (EN.Certificate.SharedKeys.v40535,
       maskMove636)]⟩,
     ⟨(blockIndex 146), (blockIndex 147), mark146, mark147, template226, [
       (EN.Certificate.SharedKeys.v35854, maskMove268), (EN.Certificate.SharedKeys.v40536,
       maskMove636)]⟩,
     ⟨(blockIndex 146), (blockIndex 148), mark146, mark148, template226, [
       (EN.Certificate.SharedKeys.v35856, maskMove268), (EN.Certificate.SharedKeys.v40537,
       maskMove636)]⟩,
     ⟨(blockIndex 146), (blockIndex 149), mark146, mark149, template226, [
       (EN.Certificate.SharedKeys.v35853, maskMove269), (EN.Certificate.SharedKeys.v40539,
       maskMove637)]⟩,
     ⟨(blockIndex 146), (blockIndex 150), mark146, mark150, template226, [
       (EN.Certificate.SharedKeys.v35855, maskMove269), (EN.Certificate.SharedKeys.v40540,
       maskMove637)]⟩,
     ⟨(blockIndex 146), (blockIndex 152), mark146, mark152, template227, [
       (EN.Certificate.SharedKeys.v37580, maskMove272), (EN.Certificate.SharedKeys.v40674,
       maskMove640)]⟩,
     ⟨(blockIndex 146), (blockIndex 153), mark146, mark153, template227, [
       (EN.Certificate.SharedKeys.v37581, maskMove273), (EN.Certificate.SharedKeys.v40675,
       maskMove641)]⟩,
     ⟨(blockIndex 146), (blockIndex 154), mark146, mark154, template227, [
       (EN.Certificate.SharedKeys.v37583, maskMove274), (EN.Certificate.SharedKeys.v40676,
       maskMove642)]⟩,
     ⟨(blockIndex 146), (blockIndex 159), mark146, mark159, template227, [
       (EN.Certificate.SharedKeys.v37585, maskMove274), (EN.Certificate.SharedKeys.v40680,
       maskMove642)]⟩,
     ⟨(blockIndex 146), (blockIndex 160), mark146, mark160, template227, [
       (EN.Certificate.SharedKeys.v37587, maskMove274), (EN.Certificate.SharedKeys.v40681,
       maskMove642)]⟩,
     ⟨(blockIndex 146), (blockIndex 161), mark146, mark161, template228, [
       (EN.Certificate.SharedKeys.v37756, maskMove278), (EN.Certificate.SharedKeys.v40764,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 162), mark146, mark162, template228, [
       (EN.Certificate.SharedKeys.v37766, maskMove278), (EN.Certificate.SharedKeys.v40792,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 163), mark146, mark163, template228, [
       (EN.Certificate.SharedKeys.v37767, maskMove279), (EN.Certificate.SharedKeys.v40793,
       maskMove647)]⟩,
     ⟨(blockIndex 146), (blockIndex 164), mark146, mark164, template228, [
       (EN.Certificate.SharedKeys.v37790, maskMove278), (EN.Certificate.SharedKeys.v40802,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 165), mark146, mark165, template228, [
       (EN.Certificate.SharedKeys.v37777, maskMove278), (EN.Certificate.SharedKeys.v40774,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 166), mark146, mark166, template228, [
       (EN.Certificate.SharedKeys.v37795, maskMove278), (EN.Certificate.SharedKeys.v40813,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 167), mark146, mark167, template228, [
       (EN.Certificate.SharedKeys.v37796, maskMove278), (EN.Certificate.SharedKeys.v40814,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 168), mark146, mark168, template228, [
       (EN.Certificate.SharedKeys.v37798, maskMove278), (EN.Certificate.SharedKeys.v40815,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 169), mark146, mark169, template228, [
       (EN.Certificate.SharedKeys.v37797, maskMove278), (EN.Certificate.SharedKeys.v40808,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 170), mark146, mark170, template228, [
       (EN.Certificate.SharedKeys.v37799, maskMove278), (EN.Certificate.SharedKeys.v40817,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 171), mark146, mark171, template228, [
       (EN.Certificate.SharedKeys.v37801, maskMove278), (EN.Certificate.SharedKeys.v40818,
       maskMove646)]⟩,
     ⟨(blockIndex 146), (blockIndex 229), mark146, mark229, template229, [
       (EN.Certificate.SharedKeys.v41480, maskMove325), (EN.Certificate.SharedKeys.v42313,
       maskMove685)]⟩,
     ⟨(blockIndex 146), (blockIndex 230), mark146, mark230, template229, [
       (EN.Certificate.SharedKeys.v41481, maskMove325), (EN.Certificate.SharedKeys.v42314,
       maskMove684)]⟩] (by checked_rfl)

end Representatives5216

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5248


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 146), (blockIndex 231), mark146, mark231, template229, [
      (EN.Certificate.SharedKeys.v41481, maskMove326), (EN.Certificate.SharedKeys.v42314,
      maskMove685)]⟩,
     ⟨(blockIndex 146), (blockIndex 232), mark146, mark232, template229, [
       (EN.Certificate.SharedKeys.v41481, maskMove327), (EN.Certificate.SharedKeys.v42316,
       maskMove684)]⟩,
     ⟨(blockIndex 146), (blockIndex 233), mark146, mark233, template229, [
       (EN.Certificate.SharedKeys.v41482, maskMove325), (EN.Certificate.SharedKeys.v42317,
       maskMove684)]⟩,
     ⟨(blockIndex 146), (blockIndex 235), mark146, mark235, template230, [
       (EN.Certificate.SharedKeys.v41610, maskMove330), (EN.Certificate.SharedKeys.v42527,
       maskMove687)]⟩,
     ⟨(blockIndex 146), (blockIndex 236), mark146, mark236, template230, [
       (EN.Certificate.SharedKeys.v41612, maskMove331), (EN.Certificate.SharedKeys.v42529,
       maskMove688)]⟩,
     ⟨(blockIndex 146), (blockIndex 237), mark146, mark237, template230, [
       (EN.Certificate.SharedKeys.v41611, maskMove331), (EN.Certificate.SharedKeys.v42528,
       maskMove688)]⟩,
     ⟨(blockIndex 146), (blockIndex 242), mark146, mark242, template230, [
       (EN.Certificate.SharedKeys.v41615, maskMove331), (EN.Certificate.SharedKeys.v42533,
       maskMove688)]⟩,
     ⟨(blockIndex 146), (blockIndex 243), mark146, mark243, template230, [
       (EN.Certificate.SharedKeys.v41616, maskMove331), (EN.Certificate.SharedKeys.v42534,
       maskMove688)]⟩,
     ⟨(blockIndex 146), (blockIndex 244), mark146, mark244, template231, [
       (EN.Certificate.SharedKeys.v41735, maskMove334), (EN.Certificate.SharedKeys.v42672,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 245), mark146, mark245, template231, [
       (EN.Certificate.SharedKeys.v41771, maskMove334), (EN.Certificate.SharedKeys.v42711,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 246), mark146, mark246, template231, [
       (EN.Certificate.SharedKeys.v41781, maskMove334), (EN.Certificate.SharedKeys.v42722,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 247), mark146, mark247, template231, [
       (EN.Certificate.SharedKeys.v41790, maskMove334), (EN.Certificate.SharedKeys.v42732,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 248), mark146, mark248, template231, [
       (EN.Certificate.SharedKeys.v41748, maskMove334), (EN.Certificate.SharedKeys.v42686,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 249), mark146, mark249, template231, [
       (EN.Certificate.SharedKeys.v41805, maskMove334), (EN.Certificate.SharedKeys.v42749,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 250), mark146, mark250, template231, [
       (EN.Certificate.SharedKeys.v41806, maskMove334), (EN.Certificate.SharedKeys.v42750,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 251), mark146, mark251, template231, [
       (EN.Certificate.SharedKeys.v41807, maskMove334), (EN.Certificate.SharedKeys.v42751,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 252), mark146, mark252, template231, [
       (EN.Certificate.SharedKeys.v41798, maskMove334), (EN.Certificate.SharedKeys.v42741,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 253), mark146, mark253, template231, [
       (EN.Certificate.SharedKeys.v41808, maskMove334), (EN.Certificate.SharedKeys.v42753,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 254), mark146, mark254, template231, [
       (EN.Certificate.SharedKeys.v41809, maskMove334), (EN.Certificate.SharedKeys.v42754,
       maskMove691)]⟩,
     ⟨(blockIndex 146), (blockIndex 269), mark146, mark269, template236, [
       (EN.Certificate.SharedKeys.v41483, maskMove423), (EN.Certificate.SharedKeys.v42318,
       maskMove812)]⟩,
     ⟨(blockIndex 146), (blockIndex 271), mark146, mark271, template236, [
       (EN.Certificate.SharedKeys.v41484, maskMove423), (EN.Certificate.SharedKeys.v42319,
       maskMove813)]⟩,
     ⟨(blockIndex 146), (blockIndex 272), mark146, mark272, template236, [
       (EN.Certificate.SharedKeys.v41485, maskMove423), (EN.Certificate.SharedKeys.v42321,
       maskMove812)]⟩,
     ⟨(blockIndex 146), (blockIndex 273), mark146, mark273, template236, [
       (EN.Certificate.SharedKeys.v41486, maskMove423), (EN.Certificate.SharedKeys.v42322,
       maskMove812)]⟩,
     ⟨(blockIndex 146), (blockIndex 275), mark146, mark275, template237, [
       (EN.Certificate.SharedKeys.v41619, maskMove426), (EN.Certificate.SharedKeys.v42537,
       maskMove815)]⟩,
     ⟨(blockIndex 146), (blockIndex 277), mark146, mark277, template237, [
       (EN.Certificate.SharedKeys.v41626, maskMove426), (EN.Certificate.SharedKeys.v42545,
       maskMove815)]⟩,
     ⟨(blockIndex 146), (blockIndex 282), mark146, mark282, template237, [
       (EN.Certificate.SharedKeys.v41629, maskMove427), (EN.Certificate.SharedKeys.v42549,
       maskMove816)]⟩,
     ⟨(blockIndex 146), (blockIndex 283), mark146, mark283, template237, [
       (EN.Certificate.SharedKeys.v41630, maskMove427), (EN.Certificate.SharedKeys.v42550,
       maskMove816)]⟩,
     ⟨(blockIndex 146), (blockIndex 284), mark146, mark284, template238, [
       (EN.Certificate.SharedKeys.v41736, maskMove430), (EN.Certificate.SharedKeys.v42673,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 285), mark146, mark285, template238, [
       (EN.Certificate.SharedKeys.v41782, maskMove430), (EN.Certificate.SharedKeys.v42723,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 286), mark146, mark286, template238, [
       (EN.Certificate.SharedKeys.v41772, maskMove430), (EN.Certificate.SharedKeys.v42712,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 287), mark146, mark287, template238, [
       (EN.Certificate.SharedKeys.v41791, maskMove430), (EN.Certificate.SharedKeys.v42733,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 288), mark146, mark288, template238, [
       (EN.Certificate.SharedKeys.v41749, maskMove430), (EN.Certificate.SharedKeys.v42687,
       maskMove819)]⟩] (by checked_rfl)

end Representatives5248

namespace Representatives5280


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 146), (blockIndex 289), mark146, mark289, template238, [
      (EN.Certificate.SharedKeys.v41812, maskMove430), (EN.Certificate.SharedKeys.v42757,
      maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 290), mark146, mark290, template238, [
       (EN.Certificate.SharedKeys.v41806, maskMove430), (EN.Certificate.SharedKeys.v42750,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 291), mark146, mark291, template238, [
       (EN.Certificate.SharedKeys.v41813, maskMove430), (EN.Certificate.SharedKeys.v42758,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 292), mark146, mark292, template238, [
       (EN.Certificate.SharedKeys.v41799, maskMove430), (EN.Certificate.SharedKeys.v42742,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 293), mark146, mark293, template238, [
       (EN.Certificate.SharedKeys.v41814, maskMove430), (EN.Certificate.SharedKeys.v42760,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 294), mark146, mark294, template238, [
       (EN.Certificate.SharedKeys.v41815, maskMove430), (EN.Certificate.SharedKeys.v42761,
       maskMove819)]⟩,
     ⟨(blockIndex 146), (blockIndex 295), mark146, mark295, template232, [
       (EN.Certificate.SharedKeys.v42354, maskMove437), (EN.Certificate.SharedKeys.v43135,
       maskMove826)]⟩,
     ⟨(blockIndex 146), (blockIndex 296), mark146, mark296, template232, [
       (EN.Certificate.SharedKeys.v42335, maskMove437), (EN.Certificate.SharedKeys.v43154,
       maskMove826)]⟩,
     ⟨(blockIndex 146), (blockIndex 297), mark146, mark297, template232, [
       (EN.Certificate.SharedKeys.v42339, maskMove438), (EN.Certificate.SharedKeys.v43155,
       maskMove827)]⟩,
     ⟨(blockIndex 146), (blockIndex 298), mark146, mark298, template232, [
       (EN.Certificate.SharedKeys.v42353, maskMove437), (EN.Certificate.SharedKeys.v43163,
       maskMove826)]⟩,
     ⟨(blockIndex 146), (blockIndex 299), mark146, mark299, template232, [
       (EN.Certificate.SharedKeys.v42347, maskMove437), (EN.Certificate.SharedKeys.v43184,
       maskMove826)]⟩,
     ⟨(blockIndex 146), (blockIndex 300), mark146, mark300, template232, [
       (EN.Certificate.SharedKeys.v42350, maskMove437), (EN.Certificate.SharedKeys.v43185,
       maskMove826)]⟩,
     ⟨(blockIndex 146), (blockIndex 301), mark146, mark301, template232, [
       (EN.Certificate.SharedKeys.v42356, maskMove437), (EN.Certificate.SharedKeys.v43186,
       maskMove826)]⟩,
     ⟨(blockIndex 146), (blockIndex 302), mark146, mark302, template232, [
       (EN.Certificate.SharedKeys.v42348, maskMove437), (EN.Certificate.SharedKeys.v43175,
       maskMove826)]⟩,
     ⟨(blockIndex 146), (blockIndex 303), mark146, mark303, template232, [
       (EN.Certificate.SharedKeys.v42351, maskMove437), (EN.Certificate.SharedKeys.v43176,
       maskMove827)]⟩,
     ⟨(blockIndex 146), (blockIndex 304), mark146, mark304, template232, [
       (EN.Certificate.SharedKeys.v42357, maskMove437), (EN.Certificate.SharedKeys.v43181,
       maskMove826)]⟩,
     ⟨(blockIndex 146), (blockIndex 305), mark146, mark305, template233, [
       (EN.Certificate.SharedKeys.v42877, maskMove443), (EN.Certificate.SharedKeys.v43211,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 306), mark146, mark306, template233, [
       (EN.Certificate.SharedKeys.v42877, maskMove445), (EN.Certificate.SharedKeys.v43230,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 307), mark146, mark307, template233, [
       (EN.Certificate.SharedKeys.v42879, maskMove446), (EN.Certificate.SharedKeys.v43231,
       maskMove831)]⟩,
     ⟨(blockIndex 146), (blockIndex 308), mark146, mark308, template233, [
       (EN.Certificate.SharedKeys.v42884, maskMove445), (EN.Certificate.SharedKeys.v43239,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 309), mark146, mark309, template233, [
       (EN.Certificate.SharedKeys.v42879, maskMove444), (EN.Certificate.SharedKeys.v43201,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 310), mark146, mark310, template233, [
       (EN.Certificate.SharedKeys.v42887, maskMove445), (EN.Certificate.SharedKeys.v43260,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 311), mark146, mark311, template233, [
       (EN.Certificate.SharedKeys.v42888, maskMove443), (EN.Certificate.SharedKeys.v43261,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 312), mark146, mark312, template233, [
       (EN.Certificate.SharedKeys.v42889, maskMove443), (EN.Certificate.SharedKeys.v43262,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 313), mark146, mark313, template233, [
       (EN.Certificate.SharedKeys.v42888, maskMove445), (EN.Certificate.SharedKeys.v43251,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 314), mark146, mark314, template233, [
       (EN.Certificate.SharedKeys.v42890, maskMove445), (EN.Certificate.SharedKeys.v43252,
       maskMove831)]⟩,
     ⟨(blockIndex 146), (blockIndex 315), mark146, mark315, template233, [
       (EN.Certificate.SharedKeys.v42891, maskMove443), (EN.Certificate.SharedKeys.v43257,
       maskMove830)]⟩,
     ⟨(blockIndex 146), (blockIndex 316), mark146, mark316, template234, [
       (EN.Certificate.SharedKeys.v42958, maskMove457), (EN.Certificate.SharedKeys.v43277,
       maskMove841)]⟩,
     ⟨(blockIndex 146), (blockIndex 317), mark146, mark317, template234, [
       (EN.Certificate.SharedKeys.v42976, maskMove457), (EN.Certificate.SharedKeys.v43295,
       maskMove841)]⟩,
     ⟨(blockIndex 146), (blockIndex 318), mark146, mark318, template234, [
       (EN.Certificate.SharedKeys.v42977, maskMove458), (EN.Certificate.SharedKeys.v43296,
       maskMove842)]⟩,
     ⟨(blockIndex 146), (blockIndex 319), mark146, mark319, template234, [
       (EN.Certificate.SharedKeys.v42986, maskMove457), (EN.Certificate.SharedKeys.v43302,
       maskMove841)]⟩,
     ⟨(blockIndex 146), (blockIndex 320), mark146, mark320, template234, [
       (EN.Certificate.SharedKeys.v42997, maskMove457), (EN.Certificate.SharedKeys.v43305,
       maskMove841)]⟩] (by checked_rfl)

end Representatives5280

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5312


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 146), (blockIndex 321), mark146, mark321, template234, [
      (EN.Certificate.SharedKeys.v42998, maskMove457), (EN.Certificate.SharedKeys.v43306,
      maskMove841)]⟩,
     ⟨(blockIndex 146), (blockIndex 322), mark146, mark322, template234, [
       (EN.Certificate.SharedKeys.v42999, maskMove457), (EN.Certificate.SharedKeys.v43307,
       maskMove841)]⟩,
     ⟨(blockIndex 146), (blockIndex 323), mark146, mark323, template234, [
       (EN.Certificate.SharedKeys.v42992, maskMove457), (EN.Certificate.SharedKeys.v43277,
       maskMove843)]⟩,
     ⟨(blockIndex 146), (blockIndex 324), mark146, mark324, template234, [
       (EN.Certificate.SharedKeys.v43000, maskMove457), (EN.Certificate.SharedKeys.v43295,
       maskMove843)]⟩,
     ⟨(blockIndex 146), (blockIndex 325), mark146, mark325, template234, [
       (EN.Certificate.SharedKeys.v43001, maskMove457), (EN.Certificate.SharedKeys.v43296,
       maskMove844)]⟩,
     ⟨(blockIndex 146), (blockIndex 326), mark146, mark326, template234, [
       (EN.Certificate.SharedKeys.v43002, maskMove457), (EN.Certificate.SharedKeys.v43302,
       maskMove843)]⟩,
     ⟨(blockIndex 146), (blockIndex 327), mark146, mark327, template235, [
       (EN.Certificate.SharedKeys.v43024, maskMove466), (EN.Certificate.SharedKeys.v43330,
       maskMove848)]⟩,
     ⟨(blockIndex 146), (blockIndex 328), mark146, mark328, template235, [
       (EN.Certificate.SharedKeys.v43040, maskMove466), (EN.Certificate.SharedKeys.v43348,
       maskMove848)]⟩,
     ⟨(blockIndex 146), (blockIndex 329), mark146, mark329, template235, [
       (EN.Certificate.SharedKeys.v43041, maskMove467), (EN.Certificate.SharedKeys.v43349,
       maskMove849)]⟩,
     ⟨(blockIndex 146), (blockIndex 330), mark146, mark330, template235, [
       (EN.Certificate.SharedKeys.v43047, maskMove466), (EN.Certificate.SharedKeys.v43355,
       maskMove848)]⟩,
     ⟨(blockIndex 146), (blockIndex 331), mark146, mark331, template235, [
       (EN.Certificate.SharedKeys.v43026, maskMove468), (EN.Certificate.SharedKeys.v43319,
       maskMove848)]⟩,
     ⟨(blockIndex 146), (blockIndex 332), mark146, mark332, template235, [
       (EN.Certificate.SharedKeys.v43054, maskMove466), (EN.Certificate.SharedKeys.v43358,
       maskMove848)]⟩,
     ⟨(blockIndex 146), (blockIndex 333), mark146, mark333, template235, [
       (EN.Certificate.SharedKeys.v43055, maskMove466), (EN.Certificate.SharedKeys.v43359,
       maskMove848)]⟩,
     ⟨(blockIndex 146), (blockIndex 334), mark146, mark334, template235, [
       (EN.Certificate.SharedKeys.v43056, maskMove466), (EN.Certificate.SharedKeys.v43360,
       maskMove848)]⟩,
     ⟨(blockIndex 146), (blockIndex 335), mark146, mark335, template235, [
       (EN.Certificate.SharedKeys.v43051, maskMove466), (EN.Certificate.SharedKeys.v43330,
       maskMove850)]⟩,
     ⟨(blockIndex 146), (blockIndex 336), mark146, mark336, template235, [
       (EN.Certificate.SharedKeys.v43057, maskMove466), (EN.Certificate.SharedKeys.v43348,
       maskMove850)]⟩,
     ⟨(blockIndex 146), (blockIndex 337), mark146, mark337, template235, [
       (EN.Certificate.SharedKeys.v43058, maskMove466), (EN.Certificate.SharedKeys.v43349,
       maskMove851)]⟩,
     ⟨(blockIndex 146), (blockIndex 338), mark146, mark338, template235, [
       (EN.Certificate.SharedKeys.v43059, maskMove466), (EN.Certificate.SharedKeys.v43355,
       maskMove850)]⟩,
     ⟨(blockIndex 148), (blockIndex 148), mark148, mark148, template226, [
       (EN.Certificate.SharedKeys.v35862, maskMove268), (EN.Certificate.SharedKeys.v40541,
       maskMove636)]⟩,
     ⟨(blockIndex 148), (blockIndex 149), mark148, mark149, template226, [
       (EN.Certificate.SharedKeys.v35861, maskMove269), (EN.Certificate.SharedKeys.v40543,
       maskMove637)]⟩,
     ⟨(blockIndex 148), (blockIndex 154), mark148, mark154, template227, [
       (EN.Certificate.SharedKeys.v37595, maskMove272), (EN.Certificate.SharedKeys.v40683,
       maskMove640)]⟩,
     ⟨(blockIndex 148), (blockIndex 159), mark148, mark159, template227, [
       (EN.Certificate.SharedKeys.v37597, maskMove274), (EN.Certificate.SharedKeys.v40686,
       maskMove642)]⟩,
     ⟨(blockIndex 148), (blockIndex 161), mark148, mark161, template228, [
       (EN.Certificate.SharedKeys.v37758, maskMove278), (EN.Certificate.SharedKeys.v40765,
       maskMove646)]⟩,
     ⟨(blockIndex 148), (blockIndex 162), mark148, mark162, template228, [
       (EN.Certificate.SharedKeys.v37769, maskMove278), (EN.Certificate.SharedKeys.v40794,
       maskMove646)]⟩,
     ⟨(blockIndex 148), (blockIndex 164), mark148, mark164, template228, [
       (EN.Certificate.SharedKeys.v37792, maskMove278), (EN.Certificate.SharedKeys.v40803,
       maskMove646)]⟩,
     ⟨(blockIndex 148), (blockIndex 165), mark148, mark165, template228, [
       (EN.Certificate.SharedKeys.v37779, maskMove278), (EN.Certificate.SharedKeys.v40775,
       maskMove646)]⟩,
     ⟨(blockIndex 148), (blockIndex 166), mark148, mark166, template228, [
       (EN.Certificate.SharedKeys.v37798, maskMove278), (EN.Certificate.SharedKeys.v40815,
       maskMove646)]⟩,
     ⟨(blockIndex 148), (blockIndex 168), mark148, mark168, template228, [
       (EN.Certificate.SharedKeys.v37807, maskMove278), (EN.Certificate.SharedKeys.v40821,
       maskMove646)]⟩,
     ⟨(blockIndex 148), (blockIndex 169), mark148, mark169, template228, [
       (EN.Certificate.SharedKeys.v37804, maskMove278), (EN.Certificate.SharedKeys.v40809,
       maskMove646)]⟩,
     ⟨(blockIndex 148), (blockIndex 170), mark148, mark170, template228, [
       (EN.Certificate.SharedKeys.v37808, maskMove278), (EN.Certificate.SharedKeys.v40823,
       maskMove646)]⟩,
     ⟨(blockIndex 148), (blockIndex 230), mark148, mark230, template229, [
       (EN.Certificate.SharedKeys.v41484, maskMove325), (EN.Certificate.SharedKeys.v42319,
       maskMove685)]⟩,
     ⟨(blockIndex 148), (blockIndex 232), mark148, mark232, template229, [
       (EN.Certificate.SharedKeys.v41487, maskMove326), (EN.Certificate.SharedKeys.v42323,
       maskMove685)]⟩] (by checked_rfl)

end Representatives5312

namespace Representatives5344


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 148), (blockIndex 233), mark148, mark233, template229, [
      (EN.Certificate.SharedKeys.v41488, maskMove326), (EN.Certificate.SharedKeys.v42324,
      maskMove685)]⟩,
     ⟨(blockIndex 148), (blockIndex 236), mark148, mark236, template230, [
       (EN.Certificate.SharedKeys.v41620, maskMove330), (EN.Certificate.SharedKeys.v42538,
       maskMove687)]⟩,
     ⟨(blockIndex 148), (blockIndex 242), mark148, mark242, template230, [
       (EN.Certificate.SharedKeys.v41623, maskMove331), (EN.Certificate.SharedKeys.v42542,
       maskMove688)]⟩,
     ⟨(blockIndex 148), (blockIndex 243), mark148, mark243, template230, [
       (EN.Certificate.SharedKeys.v41624, maskMove331), (EN.Certificate.SharedKeys.v42543,
       maskMove688)]⟩,
     ⟨(blockIndex 148), (blockIndex 244), mark148, mark244, template231, [
       (EN.Certificate.SharedKeys.v41737, maskMove334), (EN.Certificate.SharedKeys.v42674,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 245), mark148, mark245, template231, [
       (EN.Certificate.SharedKeys.v41773, maskMove334), (EN.Certificate.SharedKeys.v42713,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 246), mark148, mark246, template231, [
       (EN.Certificate.SharedKeys.v41783, maskMove334), (EN.Certificate.SharedKeys.v42724,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 247), mark148, mark247, template231, [
       (EN.Certificate.SharedKeys.v41792, maskMove334), (EN.Certificate.SharedKeys.v42734,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 248), mark148, mark248, template231, [
       (EN.Certificate.SharedKeys.v41750, maskMove334), (EN.Certificate.SharedKeys.v42688,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 249), mark148, mark249, template231, [
       (EN.Certificate.SharedKeys.v41807, maskMove334), (EN.Certificate.SharedKeys.v42751,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 250), mark148, mark250, template231, [
       (EN.Certificate.SharedKeys.v41813, maskMove334), (EN.Certificate.SharedKeys.v42758,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 251), mark148, mark251, template231, [
       (EN.Certificate.SharedKeys.v41818, maskMove334), (EN.Certificate.SharedKeys.v42764,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 252), mark148, mark252, template231, [
       (EN.Certificate.SharedKeys.v41800, maskMove334), (EN.Certificate.SharedKeys.v42743,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 253), mark148, mark253, template231, [
       (EN.Certificate.SharedKeys.v41819, maskMove334), (EN.Certificate.SharedKeys.v42766,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 254), mark148, mark254, template231, [
       (EN.Certificate.SharedKeys.v41820, maskMove334), (EN.Certificate.SharedKeys.v42767,
       maskMove691)]⟩,
     ⟨(blockIndex 148), (blockIndex 295), mark148, mark295, template232, [
       (EN.Certificate.SharedKeys.v42381, maskMove437), (EN.Certificate.SharedKeys.v43136,
       maskMove826)]⟩,
     ⟨(blockIndex 148), (blockIndex 296), mark148, mark296, template232, [
       (EN.Certificate.SharedKeys.v42345, maskMove437), (EN.Certificate.SharedKeys.v43156,
       maskMove826)]⟩,
     ⟨(blockIndex 148), (blockIndex 298), mark148, mark298, template232, [
       (EN.Certificate.SharedKeys.v42377, maskMove437), (EN.Certificate.SharedKeys.v43164,
       maskMove826)]⟩,
     ⟨(blockIndex 148), (blockIndex 299), mark148, mark299, template232, [
       (EN.Certificate.SharedKeys.v42356, maskMove437), (EN.Certificate.SharedKeys.v43186,
       maskMove826)]⟩,
     ⟨(blockIndex 148), (blockIndex 301), mark148, mark301, template232, [
       (EN.Certificate.SharedKeys.v42386, maskMove437), (EN.Certificate.SharedKeys.v43189,
       maskMove826)]⟩,
     ⟨(blockIndex 148), (blockIndex 302), mark148, mark302, template232, [
       (EN.Certificate.SharedKeys.v42365, maskMove437), (EN.Certificate.SharedKeys.v43177,
       maskMove826)]⟩,
     ⟨(blockIndex 148), (blockIndex 304), mark148, mark304, template232, [
       (EN.Certificate.SharedKeys.v42387, maskMove437), (EN.Certificate.SharedKeys.v43182,
       maskMove826)]⟩,
     ⟨(blockIndex 148), (blockIndex 305), mark148, mark305, template233, [
       (EN.Certificate.SharedKeys.v42878, maskMove443), (EN.Certificate.SharedKeys.v43212,
       maskMove830)]⟩,
     ⟨(blockIndex 148), (blockIndex 306), mark148, mark306, template233, [
       (EN.Certificate.SharedKeys.v42881, maskMove445), (EN.Certificate.SharedKeys.v43232,
       maskMove830)]⟩,
     ⟨(blockIndex 148), (blockIndex 308), mark148, mark308, template233, [
       (EN.Certificate.SharedKeys.v42886, maskMove445), (EN.Certificate.SharedKeys.v43240,
       maskMove830)]⟩,
     ⟨(blockIndex 148), (blockIndex 309), mark148, mark309, template233, [
       (EN.Certificate.SharedKeys.v42880, maskMove444), (EN.Certificate.SharedKeys.v43202,
       maskMove830)]⟩,
     ⟨(blockIndex 148), (blockIndex 310), mark148, mark310, template233, [
       (EN.Certificate.SharedKeys.v42889, maskMove443), (EN.Certificate.SharedKeys.v43262,
       maskMove830)]⟩,
     ⟨(blockIndex 148), (blockIndex 312), mark148, mark312, template233, [
       (EN.Certificate.SharedKeys.v42892, maskMove443), (EN.Certificate.SharedKeys.v43265,
       maskMove830)]⟩,
     ⟨(blockIndex 148), (blockIndex 313), mark148, mark313, template233, [
       (EN.Certificate.SharedKeys.v42891, maskMove444), (EN.Certificate.SharedKeys.v43253,
       maskMove830)]⟩,
     ⟨(blockIndex 148), (blockIndex 315), mark148, mark315, template233, [
       (EN.Certificate.SharedKeys.v42893, maskMove443), (EN.Certificate.SharedKeys.v43258,
       maskMove830)]⟩,
     ⟨(blockIndex 148), (blockIndex 316), mark148, mark316, template234, [
       (EN.Certificate.SharedKeys.v42959, maskMove457), (EN.Certificate.SharedKeys.v43278,
       maskMove841)]⟩,
     ⟨(blockIndex 148), (blockIndex 317), mark148, mark317, template234, [
       (EN.Certificate.SharedKeys.v42978, maskMove457), (EN.Certificate.SharedKeys.v43297,
       maskMove841)]⟩] (by checked_rfl)

end Representatives5344

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5376


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 148), (blockIndex 319), mark148, mark319, template234, [
      (EN.Certificate.SharedKeys.v42987, maskMove457), (EN.Certificate.SharedKeys.v43303,
      maskMove841)]⟩,
     ⟨(blockIndex 148), (blockIndex 320), mark148, mark320, template234, [
       (EN.Certificate.SharedKeys.v42999, maskMove457), (EN.Certificate.SharedKeys.v43307,
       maskMove841)]⟩,
     ⟨(blockIndex 148), (blockIndex 322), mark148, mark322, template234, [
       (EN.Certificate.SharedKeys.v43005, maskMove457), (EN.Certificate.SharedKeys.v43310,
       maskMove841)]⟩,
     ⟨(blockIndex 148), (blockIndex 323), mark148, mark323, template234, [
       (EN.Certificate.SharedKeys.v42993, maskMove457), (EN.Certificate.SharedKeys.v43278,
       maskMove843)]⟩,
     ⟨(blockIndex 148), (blockIndex 324), mark148, mark324, template234, [
       (EN.Certificate.SharedKeys.v43006, maskMove457), (EN.Certificate.SharedKeys.v43297,
       maskMove843)]⟩,
     ⟨(blockIndex 148), (blockIndex 326), mark148, mark326, template234, [
       (EN.Certificate.SharedKeys.v43007, maskMove457), (EN.Certificate.SharedKeys.v43303,
       maskMove843)]⟩,
     ⟨(blockIndex 148), (blockIndex 327), mark148, mark327, template235, [
       (EN.Certificate.SharedKeys.v43025, maskMove466), (EN.Certificate.SharedKeys.v43331,
       maskMove848)]⟩,
     ⟨(blockIndex 148), (blockIndex 328), mark148, mark328, template235, [
       (EN.Certificate.SharedKeys.v43042, maskMove466), (EN.Certificate.SharedKeys.v43350,
       maskMove848)]⟩,
     ⟨(blockIndex 148), (blockIndex 330), mark148, mark330, template235, [
       (EN.Certificate.SharedKeys.v43048, maskMove466), (EN.Certificate.SharedKeys.v43356,
       maskMove848)]⟩,
     ⟨(blockIndex 148), (blockIndex 331), mark148, mark331, template235, [
       (EN.Certificate.SharedKeys.v43027, maskMove468), (EN.Certificate.SharedKeys.v43320,
       maskMove848)]⟩,
     ⟨(blockIndex 148), (blockIndex 332), mark148, mark332, template235, [
       (EN.Certificate.SharedKeys.v43056, maskMove466), (EN.Certificate.SharedKeys.v43360,
       maskMove848)]⟩,
     ⟨(blockIndex 148), (blockIndex 334), mark148, mark334, template235, [
       (EN.Certificate.SharedKeys.v43062, maskMove466), (EN.Certificate.SharedKeys.v43363,
       maskMove848)]⟩,
     ⟨(blockIndex 148), (blockIndex 335), mark148, mark335, template235, [
       (EN.Certificate.SharedKeys.v43052, maskMove466), (EN.Certificate.SharedKeys.v43331,
       maskMove850)]⟩,
     ⟨(blockIndex 148), (blockIndex 336), mark148, mark336, template235, [
       (EN.Certificate.SharedKeys.v43059, maskMove468), (EN.Certificate.SharedKeys.v43350,
       maskMove850)]⟩,
     ⟨(blockIndex 148), (blockIndex 338), mark148, mark338, template235, [
       (EN.Certificate.SharedKeys.v43063, maskMove466), (EN.Certificate.SharedKeys.v43356,
       maskMove850)]⟩,
     ⟨(blockIndex 149), (blockIndex 149), mark149, mark149, template226, [
       (EN.Certificate.SharedKeys.v35858, maskMove268), (EN.Certificate.SharedKeys.v40548,
       maskMove636)]⟩,
     ⟨(blockIndex 149), (blockIndex 150), mark149, mark150, template226, [
       (EN.Certificate.SharedKeys.v35860, maskMove268), (EN.Certificate.SharedKeys.v40549,
       maskMove636)]⟩,
     ⟨(blockIndex 149), (blockIndex 159), mark149, mark159, template227, [
       (EN.Certificate.SharedKeys.v37599, maskMove272), (EN.Certificate.SharedKeys.v40691,
       maskMove640)]⟩,
     ⟨(blockIndex 149), (blockIndex 160), mark149, mark160, template227, [
       (EN.Certificate.SharedKeys.v37601, maskMove273), (EN.Certificate.SharedKeys.v40692,
       maskMove641)]⟩,
     ⟨(blockIndex 149), (blockIndex 161), mark149, mark161, template228, [
       (EN.Certificate.SharedKeys.v37760, maskMove278), (EN.Certificate.SharedKeys.v40768,
       maskMove646)]⟩,
     ⟨(blockIndex 149), (blockIndex 162), mark149, mark162, template228, [
       (EN.Certificate.SharedKeys.v37771, maskMove278), (EN.Certificate.SharedKeys.v40798,
       maskMove646)]⟩,
     ⟨(blockIndex 149), (blockIndex 163), mark149, mark163, template228, [
       (EN.Certificate.SharedKeys.v37773, maskMove279), (EN.Certificate.SharedKeys.v40799,
       maskMove647)]⟩,
     ⟨(blockIndex 149), (blockIndex 164), mark149, mark164, template228, [
       (EN.Certificate.SharedKeys.v37794, maskMove278), (EN.Certificate.SharedKeys.v40806,
       maskMove646)]⟩,
     ⟨(blockIndex 149), (blockIndex 165), mark149, mark165, template228, [
       (EN.Certificate.SharedKeys.v37781, maskMove278), (EN.Certificate.SharedKeys.v40778,
       maskMove646)]⟩,
     ⟨(blockIndex 149), (blockIndex 166), mark149, mark166, template228, [
       (EN.Certificate.SharedKeys.v37800, maskMove278), (EN.Certificate.SharedKeys.v40819,
       maskMove646)]⟩,
     ⟨(blockIndex 149), (blockIndex 167), mark149, mark167, template228, [
       (EN.Certificate.SharedKeys.v37802, maskMove279), (EN.Certificate.SharedKeys.v40820,
       maskMove647)]⟩,
     ⟨(blockIndex 149), (blockIndex 168), mark149, mark168, template228, [
       (EN.Certificate.SharedKeys.v37809, maskMove278), (EN.Certificate.SharedKeys.v40824,
       maskMove646)]⟩,
     ⟨(blockIndex 149), (blockIndex 169), mark149, mark169, template228, [
       (EN.Certificate.SharedKeys.v37806, maskMove278), (EN.Certificate.SharedKeys.v40812,
       maskMove646)]⟩,
     ⟨(blockIndex 149), (blockIndex 170), mark149, mark170, template228, [
       (EN.Certificate.SharedKeys.v37811, maskMove278), (EN.Certificate.SharedKeys.v40830,
       maskMove646)]⟩,
     ⟨(blockIndex 149), (blockIndex 171), mark149, mark171, template228, [
       (EN.Certificate.SharedKeys.v37813, maskMove279), (EN.Certificate.SharedKeys.v40831,
       maskMove647)]⟩,
     ⟨(blockIndex 149), (blockIndex 232), mark149, mark232, template229, [
       (EN.Certificate.SharedKeys.v41484, maskMove327), (EN.Certificate.SharedKeys.v42330,
       maskMove685)]⟩,
     ⟨(blockIndex 149), (blockIndex 233), mark149, mark233, template229, [
       (EN.Certificate.SharedKeys.v41486, maskMove328), (EN.Certificate.SharedKeys.v42331,
       maskMove685)]⟩] (by checked_rfl)

end Representatives5376

namespace Representatives5408


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 149), (blockIndex 242), mark149, mark242, template230, [
      (EN.Certificate.SharedKeys.v41633, maskMove330), (EN.Certificate.SharedKeys.v42556,
      maskMove687)]⟩,
     ⟨(blockIndex 149), (blockIndex 243), mark149, mark243, template230, [
       (EN.Certificate.SharedKeys.v41634, maskMove331), (EN.Certificate.SharedKeys.v42557,
       maskMove688)]⟩,
     ⟨(blockIndex 149), (blockIndex 244), mark149, mark244, template231, [
       (EN.Certificate.SharedKeys.v41740, maskMove334), (EN.Certificate.SharedKeys.v42678,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 245), mark149, mark245, template231, [
       (EN.Certificate.SharedKeys.v41776, maskMove334), (EN.Certificate.SharedKeys.v42717,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 246), mark149, mark246, template231, [
       (EN.Certificate.SharedKeys.v41786, maskMove334), (EN.Certificate.SharedKeys.v42728,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 247), mark149, mark247, template231, [
       (EN.Certificate.SharedKeys.v41795, maskMove334), (EN.Certificate.SharedKeys.v42738,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 248), mark149, mark248, template231, [
       (EN.Certificate.SharedKeys.v41753, maskMove334), (EN.Certificate.SharedKeys.v42692,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 249), mark149, mark249, template231, [
       (EN.Certificate.SharedKeys.v41810, maskMove334), (EN.Certificate.SharedKeys.v42755,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 250), mark149, mark250, template231, [
       (EN.Certificate.SharedKeys.v41816, maskMove334), (EN.Certificate.SharedKeys.v42762,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 251), mark149, mark251, template231, [
       (EN.Certificate.SharedKeys.v41821, maskMove334), (EN.Certificate.SharedKeys.v42768,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 252), mark149, mark252, template231, [
       (EN.Certificate.SharedKeys.v41803, maskMove334), (EN.Certificate.SharedKeys.v42747,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 253), mark149, mark253, template231, [
       (EN.Certificate.SharedKeys.v41825, maskMove334), (EN.Certificate.SharedKeys.v42777,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 254), mark149, mark254, template231, [
       (EN.Certificate.SharedKeys.v41828, maskMove334), (EN.Certificate.SharedKeys.v42780,
       maskMove691)]⟩,
     ⟨(blockIndex 149), (blockIndex 273), mark149, mark273, template236, [
       (EN.Certificate.SharedKeys.v41490, maskMove423), (EN.Certificate.SharedKeys.v42333,
       maskMove813)]⟩,
     ⟨(blockIndex 149), (blockIndex 283), mark149, mark283, template237, [
       (EN.Certificate.SharedKeys.v41636, maskMove426), (EN.Certificate.SharedKeys.v42559,
       maskMove815)]⟩,
     ⟨(blockIndex 149), (blockIndex 284), mark149, mark284, template238, [
       (EN.Certificate.SharedKeys.v41741, maskMove430), (EN.Certificate.SharedKeys.v42679,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 285), mark149, mark285, template238, [
       (EN.Certificate.SharedKeys.v41787, maskMove430), (EN.Certificate.SharedKeys.v42729,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 286), mark149, mark286, template238, [
       (EN.Certificate.SharedKeys.v41777, maskMove430), (EN.Certificate.SharedKeys.v42718,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 287), mark149, mark287, template238, [
       (EN.Certificate.SharedKeys.v41796, maskMove430), (EN.Certificate.SharedKeys.v42739,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 288), mark149, mark288, template238, [
       (EN.Certificate.SharedKeys.v41754, maskMove430), (EN.Certificate.SharedKeys.v42693,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 289), mark149, mark289, template238, [
       (EN.Certificate.SharedKeys.v41817, maskMove430), (EN.Certificate.SharedKeys.v42763,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 290), mark149, mark290, template238, [
       (EN.Certificate.SharedKeys.v41811, maskMove430), (EN.Certificate.SharedKeys.v42756,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 291), mark149, mark291, template238, [
       (EN.Certificate.SharedKeys.v41822, maskMove430), (EN.Certificate.SharedKeys.v42769,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 292), mark149, mark292, template238, [
       (EN.Certificate.SharedKeys.v41804, maskMove430), (EN.Certificate.SharedKeys.v42748,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 293), mark149, mark293, template238, [
       (EN.Certificate.SharedKeys.v41826, maskMove430), (EN.Certificate.SharedKeys.v42778,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 294), mark149, mark294, template238, [
       (EN.Certificate.SharedKeys.v41829, maskMove430), (EN.Certificate.SharedKeys.v42781,
       maskMove819)]⟩,
     ⟨(blockIndex 149), (blockIndex 295), mark149, mark295, template232, [
       (EN.Certificate.SharedKeys.v42370, maskMove437), (EN.Certificate.SharedKeys.v43137,
       maskMove826)]⟩,
     ⟨(blockIndex 149), (blockIndex 296), mark149, mark296, template232, [
       (EN.Certificate.SharedKeys.v42337, maskMove437), (EN.Certificate.SharedKeys.v43157,
       maskMove826)]⟩,
     ⟨(blockIndex 149), (blockIndex 297), mark149, mark297, template232, [
       (EN.Certificate.SharedKeys.v42341, maskMove438), (EN.Certificate.SharedKeys.v43158,
       maskMove827)]⟩,
     ⟨(blockIndex 149), (blockIndex 298), mark149, mark298, template232, [
       (EN.Certificate.SharedKeys.v42369, maskMove437), (EN.Certificate.SharedKeys.v43165,
       maskMove826)]⟩,
     ⟨(blockIndex 149), (blockIndex 299), mark149, mark299, template232, [
       (EN.Certificate.SharedKeys.v42349, maskMove437), (EN.Certificate.SharedKeys.v43187,
       maskMove826)]⟩,
     ⟨(blockIndex 149), (blockIndex 300), mark149, mark300, template232, [
       (EN.Certificate.SharedKeys.v42352, maskMove438), (EN.Certificate.SharedKeys.v43188,
       maskMove827)]⟩] (by checked_rfl)

end Representatives5408

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5440


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 149), (blockIndex 301), mark149, mark301, template232, [
      (EN.Certificate.SharedKeys.v42372, maskMove437), (EN.Certificate.SharedKeys.v43190,
      maskMove826)]⟩,
     ⟨(blockIndex 149), (blockIndex 302), mark149, mark302, template232, [
       (EN.Certificate.SharedKeys.v42359, maskMove437), (EN.Certificate.SharedKeys.v43178,
       maskMove826)]⟩,
     ⟨(blockIndex 149), (blockIndex 303), mark149, mark303, template232, [
       (EN.Certificate.SharedKeys.v42361, maskMove438), (EN.Certificate.SharedKeys.v43179,
       maskMove827)]⟩,
     ⟨(blockIndex 149), (blockIndex 304), mark149, mark304, template232, [
       (EN.Certificate.SharedKeys.v42373, maskMove437), (EN.Certificate.SharedKeys.v43183,
       maskMove826)]⟩,
     ⟨(blockIndex 149), (blockIndex 305), mark149, mark305, template233, [
       (EN.Certificate.SharedKeys.v42881, maskMove443), (EN.Certificate.SharedKeys.v43213,
       maskMove830)]⟩,
     ⟨(blockIndex 149), (blockIndex 306), mark149, mark306, template233, [
       (EN.Certificate.SharedKeys.v42878, maskMove445), (EN.Certificate.SharedKeys.v43233,
       maskMove830)]⟩,
     ⟨(blockIndex 149), (blockIndex 307), mark149, mark307, template233, [
       (EN.Certificate.SharedKeys.v42880, maskMove446), (EN.Certificate.SharedKeys.v43234,
       maskMove831)]⟩,
     ⟨(blockIndex 149), (blockIndex 308), mark149, mark308, template233, [
       (EN.Certificate.SharedKeys.v42885, maskMove445), (EN.Certificate.SharedKeys.v43241,
       maskMove830)]⟩,
     ⟨(blockIndex 149), (blockIndex 309), mark149, mark309, template233, [
       (EN.Certificate.SharedKeys.v42881, maskMove444), (EN.Certificate.SharedKeys.v43203,
       maskMove830)]⟩,
     ⟨(blockIndex 149), (blockIndex 310), mark149, mark310, template233, [
       (EN.Certificate.SharedKeys.v42889, maskMove445), (EN.Certificate.SharedKeys.v43263,
       maskMove830)]⟩,
     ⟨(blockIndex 149), (blockIndex 311), mark149, mark311, template233, [
       (EN.Certificate.SharedKeys.v42891, maskMove446), (EN.Certificate.SharedKeys.v43264,
       maskMove831)]⟩,
     ⟨(blockIndex 149), (blockIndex 312), mark149, mark312, template233, [
       (EN.Certificate.SharedKeys.v42894, maskMove445), (EN.Certificate.SharedKeys.v43266,
       maskMove830)]⟩,
     ⟨(blockIndex 149), (blockIndex 313), mark149, mark313, template233, [
       (EN.Certificate.SharedKeys.v42889, maskMove447), (EN.Certificate.SharedKeys.v43254,
       maskMove830)]⟩,
     ⟨(blockIndex 149), (blockIndex 314), mark149, mark314, template233, [
       (EN.Certificate.SharedKeys.v42891, maskMove448), (EN.Certificate.SharedKeys.v43255,
       maskMove831)]⟩,
     ⟨(blockIndex 149), (blockIndex 315), mark149, mark315, template233, [
       (EN.Certificate.SharedKeys.v42894, maskMove447), (EN.Certificate.SharedKeys.v43259,
       maskMove830)]⟩,
     ⟨(blockIndex 149), (blockIndex 316), mark149, mark316, template234, [
       (EN.Certificate.SharedKeys.v42962, maskMove457), (EN.Certificate.SharedKeys.v43279,
       maskMove841)]⟩,
     ⟨(blockIndex 149), (blockIndex 317), mark149, mark317, template234, [
       (EN.Certificate.SharedKeys.v42982, maskMove457), (EN.Certificate.SharedKeys.v43298,
       maskMove841)]⟩,
     ⟨(blockIndex 149), (blockIndex 318), mark149, mark318, template234, [
       (EN.Certificate.SharedKeys.v42983, maskMove458), (EN.Certificate.SharedKeys.v43299,
       maskMove842)]⟩,
     ⟨(blockIndex 149), (blockIndex 319), mark149, mark319, template234, [
       (EN.Certificate.SharedKeys.v42990, maskMove457), (EN.Certificate.SharedKeys.v43304,
       maskMove841)]⟩,
     ⟨(blockIndex 149), (blockIndex 320), mark149, mark320, template234, [
       (EN.Certificate.SharedKeys.v43003, maskMove457), (EN.Certificate.SharedKeys.v43308,
       maskMove841)]⟩,
     ⟨(blockIndex 149), (blockIndex 321), mark149, mark321, template234, [
       (EN.Certificate.SharedKeys.v43004, maskMove458), (EN.Certificate.SharedKeys.v43309,
       maskMove842)]⟩,
     ⟨(blockIndex 149), (blockIndex 322), mark149, mark322, template234, [
       (EN.Certificate.SharedKeys.v43008, maskMove457), (EN.Certificate.SharedKeys.v43311,
       maskMove841)]⟩,
     ⟨(blockIndex 149), (blockIndex 323), mark149, mark323, template234, [
       (EN.Certificate.SharedKeys.v42996, maskMove457), (EN.Certificate.SharedKeys.v43279,
       maskMove843)]⟩,
     ⟨(blockIndex 149), (blockIndex 324), mark149, mark324, template234, [
       (EN.Certificate.SharedKeys.v43012, maskMove457), (EN.Certificate.SharedKeys.v43298,
       maskMove843)]⟩,
     ⟨(blockIndex 149), (blockIndex 325), mark149, mark325, template234, [
       (EN.Certificate.SharedKeys.v43013, maskMove458), (EN.Certificate.SharedKeys.v43299,
       maskMove844)]⟩,
     ⟨(blockIndex 149), (blockIndex 326), mark149, mark326, template234, [
       (EN.Certificate.SharedKeys.v43015, maskMove457), (EN.Certificate.SharedKeys.v43304,
       maskMove843)]⟩,
     ⟨(blockIndex 149), (blockIndex 327), mark149, mark327, template235, [
       (EN.Certificate.SharedKeys.v43028, maskMove466), (EN.Certificate.SharedKeys.v43332,
       maskMove848)]⟩,
     ⟨(blockIndex 149), (blockIndex 328), mark149, mark328, template235, [
       (EN.Certificate.SharedKeys.v43043, maskMove466), (EN.Certificate.SharedKeys.v43351,
       maskMove848)]⟩,
     ⟨(blockIndex 149), (blockIndex 329), mark149, mark329, template235, [
       (EN.Certificate.SharedKeys.v43044, maskMove467), (EN.Certificate.SharedKeys.v43352,
       maskMove849)]⟩,
     ⟨(blockIndex 149), (blockIndex 330), mark149, mark330, template235, [
       (EN.Certificate.SharedKeys.v43049, maskMove466), (EN.Certificate.SharedKeys.v43357,
       maskMove848)]⟩,
     ⟨(blockIndex 149), (blockIndex 331), mark149, mark331, template235, [
       (EN.Certificate.SharedKeys.v43028, maskMove468), (EN.Certificate.SharedKeys.v43321,
       maskMove848)]⟩,
     ⟨(blockIndex 149), (blockIndex 332), mark149, mark332, template235, [
       (EN.Certificate.SharedKeys.v43060, maskMove466), (EN.Certificate.SharedKeys.v43361,
       maskMove848)]⟩] (by checked_rfl)

end Representatives5440

namespace Representatives5472


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 149), (blockIndex 333), mark149, mark333, template235, [
      (EN.Certificate.SharedKeys.v43061, maskMove467), (EN.Certificate.SharedKeys.v43362,
      maskMove849)]⟩,
     ⟨(blockIndex 149), (blockIndex 334), mark149, mark334, template235, [
       (EN.Certificate.SharedKeys.v43064, maskMove466), (EN.Certificate.SharedKeys.v43364,
       maskMove848)]⟩,
     ⟨(blockIndex 149), (blockIndex 335), mark149, mark335, template235, [
       (EN.Certificate.SharedKeys.v43053, maskMove466), (EN.Certificate.SharedKeys.v43332,
       maskMove850)]⟩,
     ⟨(blockIndex 149), (blockIndex 336), mark149, mark336, template235, [
       (EN.Certificate.SharedKeys.v43060, maskMove468), (EN.Certificate.SharedKeys.v43351,
       maskMove850)]⟩,
     ⟨(blockIndex 149), (blockIndex 337), mark149, mark337, template235, [
       (EN.Certificate.SharedKeys.v43061, maskMove469), (EN.Certificate.SharedKeys.v43352,
       maskMove851)]⟩,
     ⟨(blockIndex 149), (blockIndex 338), mark149, mark338, template235, [
       (EN.Certificate.SharedKeys.v43064, maskMove468), (EN.Certificate.SharedKeys.v43357,
       maskMove850)]⟩,
     ⟨(blockIndex 161), (blockIndex 161), mark161, mark161, template239, [
       (EN.Certificate.SharedKeys.v37832, maskMove280), (EN.Certificate.SharedKeys.v40864,
       maskMove648)]⟩,
     ⟨(blockIndex 161), (blockIndex 162), mark161, mark162, template239, [
       (EN.Certificate.SharedKeys.v37833, maskMove280), (EN.Certificate.SharedKeys.v40866,
       maskMove648)]⟩,
     ⟨(blockIndex 161), (blockIndex 164), mark161, mark164, template239, [
       (EN.Certificate.SharedKeys.v37834, maskMove280), (EN.Certificate.SharedKeys.v40867,
       maskMove648)]⟩,
     ⟨(blockIndex 161), (blockIndex 165), mark161, mark165, template239, [
       (EN.Certificate.SharedKeys.v37833, maskMove283), (EN.Certificate.SharedKeys.v40865,
       maskMove649)]⟩,
     ⟨(blockIndex 161), (blockIndex 170), mark161, mark170, template239, [
       (EN.Certificate.SharedKeys.v37835, maskMove281), (EN.Certificate.SharedKeys.v40869,
       maskMove649)]⟩,
     ⟨(blockIndex 161), (blockIndex 244), mark161, mark244, template240, [
       (EN.Certificate.SharedKeys.v41867, maskMove336), (EN.Certificate.SharedKeys.v42825,
       maskMove693)]⟩,
     ⟨(blockIndex 161), (blockIndex 245), mark161, mark245, template240, [
       (EN.Certificate.SharedKeys.v41869, maskMove336), (EN.Certificate.SharedKeys.v42827,
       maskMove693)]⟩,
     ⟨(blockIndex 161), (blockIndex 246), mark161, mark246, template240, [
       (EN.Certificate.SharedKeys.v41870, maskMove335), (EN.Certificate.SharedKeys.v42828,
       maskMove692)]⟩,
     ⟨(blockIndex 161), (blockIndex 247), mark161, mark247, template240, [
       (EN.Certificate.SharedKeys.v41870, maskMove336), (EN.Certificate.SharedKeys.v42828,
       maskMove693)]⟩,
     ⟨(blockIndex 161), (blockIndex 248), mark161, mark248, template240, [
       (EN.Certificate.SharedKeys.v41868, maskMove335), (EN.Certificate.SharedKeys.v42826,
       maskMove692)]⟩,
     ⟨(blockIndex 161), (blockIndex 253), mark161, mark253, template240, [
       (EN.Certificate.SharedKeys.v41871, maskMove335), (EN.Certificate.SharedKeys.v42830,
       maskMove692)]⟩,
     ⟨(blockIndex 161), (blockIndex 254), mark161, mark254, template240, [
       (EN.Certificate.SharedKeys.v41872, maskMove335), (EN.Certificate.SharedKeys.v42831,
       maskMove692)]⟩,
     ⟨(blockIndex 161), (blockIndex 295), mark161, mark295, template241, [
       (EN.Certificate.SharedKeys.v43087, maskMove449), (EN.Certificate.SharedKeys.v43387,
       maskMove832)]⟩,
     ⟨(blockIndex 161), (blockIndex 296), mark161, mark296, template241, [
       (EN.Certificate.SharedKeys.v43089, maskMove449), (EN.Certificate.SharedKeys.v43389,
       maskMove832)]⟩,
     ⟨(blockIndex 161), (blockIndex 298), mark161, mark298, template241, [
       (EN.Certificate.SharedKeys.v43090, maskMove449), (EN.Certificate.SharedKeys.v43390,
       maskMove832)]⟩,
     ⟨(blockIndex 161), (blockIndex 302), mark161, mark302, template241, [
       (EN.Certificate.SharedKeys.v43091, maskMove449), (EN.Certificate.SharedKeys.v43392,
       maskMove832)]⟩,
     ⟨(blockIndex 161), (blockIndex 304), mark161, mark304, template241, [
       (EN.Certificate.SharedKeys.v43092, maskMove449), (EN.Certificate.SharedKeys.v43393,
       maskMove832)]⟩,
     ⟨(blockIndex 161), (blockIndex 305), mark161, mark305, template242, [
       (EN.Certificate.SharedKeys.v43193, maskMove452), (EN.Certificate.SharedKeys.v43436,
       maskMove835)]⟩,
     ⟨(blockIndex 161), (blockIndex 306), mark161, mark306, template242, [
       (EN.Certificate.SharedKeys.v43196, maskMove452), (EN.Certificate.SharedKeys.v43439,
       maskMove835)]⟩,
     ⟨(blockIndex 161), (blockIndex 308), mark161, mark308, template242, [
       (EN.Certificate.SharedKeys.v43197, maskMove452), (EN.Certificate.SharedKeys.v43440,
       maskMove835)]⟩,
     ⟨(blockIndex 161), (blockIndex 309), mark161, mark309, template242, [
       (EN.Certificate.SharedKeys.v43194, maskMove452), (EN.Certificate.SharedKeys.v43437,
       maskMove835)]⟩,
     ⟨(blockIndex 161), (blockIndex 310), mark161, mark310, template242, [
       (EN.Certificate.SharedKeys.v43199, maskMove452), (EN.Certificate.SharedKeys.v43442,
       maskMove835)]⟩,
     ⟨(blockIndex 161), (blockIndex 312), mark161, mark312, template242, [
       (EN.Certificate.SharedKeys.v43200, maskMove452), (EN.Certificate.SharedKeys.v43443,
       maskMove835)]⟩,
     ⟨(blockIndex 161), (blockIndex 313), mark161, mark313, template242, [
       (EN.Certificate.SharedKeys.v43201, maskMove452), (EN.Certificate.SharedKeys.v43445,
       maskMove835)]⟩,
     ⟨(blockIndex 161), (blockIndex 315), mark161, mark315, template242, [
       (EN.Certificate.SharedKeys.v43202, maskMove452), (EN.Certificate.SharedKeys.v43446,
       maskMove835)]⟩,
     ⟨(blockIndex 161), (blockIndex 327), mark161, mark327, template243, [
       (EN.Certificate.SharedKeys.v43314, maskMove472), (EN.Certificate.SharedKeys.v43489,
       maskMove855)]⟩] (by checked_rfl)

end Representatives5472

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5504


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 328), mark161, mark328, template243, [
      (EN.Certificate.SharedKeys.v43317, maskMove472), (EN.Certificate.SharedKeys.v43492,
      maskMove855)]⟩,
     ⟨(blockIndex 161), (blockIndex 330), mark161, mark330, template243, [
       (EN.Certificate.SharedKeys.v43318, maskMove472), (EN.Certificate.SharedKeys.v43493,
       maskMove855)]⟩,
     ⟨(blockIndex 161), (blockIndex 331), mark161, mark331, template243, [
       (EN.Certificate.SharedKeys.v43315, maskMove472), (EN.Certificate.SharedKeys.v43490,
       maskMove855)]⟩,
     ⟨(blockIndex 161), (blockIndex 336), mark161, mark336, template243, [
       (EN.Certificate.SharedKeys.v43319, maskMove472), (EN.Certificate.SharedKeys.v43495,
       maskMove855)]⟩,
     ⟨(blockIndex 161), (blockIndex 338), mark161, mark338, template243, [
       (EN.Certificate.SharedKeys.v43320, maskMove472), (EN.Certificate.SharedKeys.v43496,
       maskMove855)]⟩,
     ⟨(blockIndex 162), (blockIndex 162), mark162, mark162, template239, [
       (EN.Certificate.SharedKeys.v37836, maskMove280), (EN.Certificate.SharedKeys.v40881,
       maskMove648)]⟩,
     ⟨(blockIndex 162), (blockIndex 163), mark162, mark163, template239, [
       (EN.Certificate.SharedKeys.v37837, maskMove280), (EN.Certificate.SharedKeys.v40882,
       maskMove648)]⟩,
     ⟨(blockIndex 162), (blockIndex 164), mark162, mark164, template239, [
       (EN.Certificate.SharedKeys.v37839, maskMove280), (EN.Certificate.SharedKeys.v40883,
       maskMove648)]⟩,
     ⟨(blockIndex 162), (blockIndex 165), mark162, mark165, template239, [
       (EN.Certificate.SharedKeys.v37838, maskMove281), (EN.Certificate.SharedKeys.v40872,
       maskMove649)]⟩,
     ⟨(blockIndex 162), (blockIndex 166), mark162, mark166, template239, [
       (EN.Certificate.SharedKeys.v37840, maskMove280), (EN.Certificate.SharedKeys.v40884,
       maskMove648)]⟩,
     ⟨(blockIndex 162), (blockIndex 167), mark162, mark167, template239, [
       (EN.Certificate.SharedKeys.v37841, maskMove280), (EN.Certificate.SharedKeys.v40885,
       maskMove648)]⟩,
     ⟨(blockIndex 162), (blockIndex 168), mark162, mark168, template239, [
       (EN.Certificate.SharedKeys.v37843, maskMove280), (EN.Certificate.SharedKeys.v40886,
       maskMove648)]⟩,
     ⟨(blockIndex 162), (blockIndex 169), mark162, mark169, template239, [
       (EN.Certificate.SharedKeys.v37842, maskMove281), (EN.Certificate.SharedKeys.v40876,
       maskMove650)]⟩,
     ⟨(blockIndex 162), (blockIndex 170), mark162, mark170, template239, [
       (EN.Certificate.SharedKeys.v37844, maskMove281), (EN.Certificate.SharedKeys.v40888,
       maskMove649)]⟩,
     ⟨(blockIndex 162), (blockIndex 171), mark162, mark171, template239, [
       (EN.Certificate.SharedKeys.v37845, maskMove281), (EN.Certificate.SharedKeys.v40889,
       maskMove649)]⟩,
     ⟨(blockIndex 162), (blockIndex 245), mark162, mark245, template240, [
       (EN.Certificate.SharedKeys.v41887, maskMove336), (EN.Certificate.SharedKeys.v42847,
       maskMove693)]⟩,
     ⟨(blockIndex 162), (blockIndex 246), mark162, mark246, template240, [
       (EN.Certificate.SharedKeys.v41888, maskMove335), (EN.Certificate.SharedKeys.v42848,
       maskMove692)]⟩,
     ⟨(blockIndex 162), (blockIndex 247), mark162, mark247, template240, [
       (EN.Certificate.SharedKeys.v41888, maskMove336), (EN.Certificate.SharedKeys.v42848,
       maskMove693)]⟩,
     ⟨(blockIndex 162), (blockIndex 248), mark162, mark248, template240, [
       (EN.Certificate.SharedKeys.v41875, maskMove335), (EN.Certificate.SharedKeys.v42834,
       maskMove692)]⟩,
     ⟨(blockIndex 162), (blockIndex 249), mark162, mark249, template240, [
       (EN.Certificate.SharedKeys.v41889, maskMove336), (EN.Certificate.SharedKeys.v42849,
       maskMove693)]⟩,
     ⟨(blockIndex 162), (blockIndex 250), mark162, mark250, template240, [
       (EN.Certificate.SharedKeys.v41890, maskMove335), (EN.Certificate.SharedKeys.v42850,
       maskMove692)]⟩,
     ⟨(blockIndex 162), (blockIndex 251), mark162, mark251, template240, [
       (EN.Certificate.SharedKeys.v41890, maskMove336), (EN.Certificate.SharedKeys.v42850,
       maskMove693)]⟩,
     ⟨(blockIndex 162), (blockIndex 252), mark162, mark252, template240, [
       (EN.Certificate.SharedKeys.v41880, maskMove337), (EN.Certificate.SharedKeys.v42839,
       maskMove694)]⟩,
     ⟨(blockIndex 162), (blockIndex 253), mark162, mark253, template240, [
       (EN.Certificate.SharedKeys.v41891, maskMove335), (EN.Certificate.SharedKeys.v42852,
       maskMove692)]⟩,
     ⟨(blockIndex 162), (blockIndex 254), mark162, mark254, template240, [
       (EN.Certificate.SharedKeys.v41892, maskMove335), (EN.Certificate.SharedKeys.v42853,
       maskMove692)]⟩,
     ⟨(blockIndex 162), (blockIndex 285), mark162, mark285, template244, [
       (EN.Certificate.SharedKeys.v41893, maskMove431), (EN.Certificate.SharedKeys.v42854,
       maskMove820)]⟩,
     ⟨(blockIndex 162), (blockIndex 287), mark162, mark287, template244, [
       (EN.Certificate.SharedKeys.v41894, maskMove432), (EN.Certificate.SharedKeys.v42855,
       maskMove821)]⟩,
     ⟨(blockIndex 162), (blockIndex 288), mark162, mark288, template244, [
       (EN.Certificate.SharedKeys.v41876, maskMove431), (EN.Certificate.SharedKeys.v42835,
       maskMove820)]⟩,
     ⟨(blockIndex 162), (blockIndex 289), mark162, mark289, template244, [
       (EN.Certificate.SharedKeys.v41895, maskMove431), (EN.Certificate.SharedKeys.v42856,
       maskMove820)]⟩,
     ⟨(blockIndex 162), (blockIndex 291), mark162, mark291, template244, [
       (EN.Certificate.SharedKeys.v41896, maskMove431), (EN.Certificate.SharedKeys.v42857,
       maskMove820)]⟩,
     ⟨(blockIndex 162), (blockIndex 292), mark162, mark292, template244, [
       (EN.Certificate.SharedKeys.v41881, maskMove433), (EN.Certificate.SharedKeys.v42840,
       maskMove822)]⟩,
     ⟨(blockIndex 162), (blockIndex 293), mark162, mark293, template244, [
       (EN.Certificate.SharedKeys.v41897, maskMove431), (EN.Certificate.SharedKeys.v42859,
       maskMove820)]⟩] (by checked_rfl)

end Representatives5504

namespace Representatives5536


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 162), (blockIndex 294), mark162, mark294, template244, [
      (EN.Certificate.SharedKeys.v41898, maskMove431), (EN.Certificate.SharedKeys.v42860,
      maskMove820)]⟩,
     ⟨(blockIndex 162), (blockIndex 295), mark162, mark295, template241, [
       (EN.Certificate.SharedKeys.v43089, maskMove449), (EN.Certificate.SharedKeys.v43389,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 296), mark162, mark296, template241, [
       (EN.Certificate.SharedKeys.v43103, maskMove449), (EN.Certificate.SharedKeys.v43405,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 297), mark162, mark297, template241, [
       (EN.Certificate.SharedKeys.v43104, maskMove449), (EN.Certificate.SharedKeys.v43406,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 298), mark162, mark298, template241, [
       (EN.Certificate.SharedKeys.v43105, maskMove449), (EN.Certificate.SharedKeys.v43407,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 299), mark162, mark299, template241, [
       (EN.Certificate.SharedKeys.v43106, maskMove449), (EN.Certificate.SharedKeys.v43408,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 300), mark162, mark300, template241, [
       (EN.Certificate.SharedKeys.v43107, maskMove449), (EN.Certificate.SharedKeys.v43409,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 301), mark162, mark301, template241, [
       (EN.Certificate.SharedKeys.v43108, maskMove449), (EN.Certificate.SharedKeys.v43410,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 302), mark162, mark302, template241, [
       (EN.Certificate.SharedKeys.v43109, maskMove449), (EN.Certificate.SharedKeys.v43412,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 303), mark162, mark303, template241, [
       (EN.Certificate.SharedKeys.v43110, maskMove449), (EN.Certificate.SharedKeys.v43413,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 304), mark162, mark304, template241, [
       (EN.Certificate.SharedKeys.v43111, maskMove449), (EN.Certificate.SharedKeys.v43414,
       maskMove832)]⟩,
     ⟨(blockIndex 162), (blockIndex 305), mark162, mark305, template242, [
       (EN.Certificate.SharedKeys.v43196, maskMove452), (EN.Certificate.SharedKeys.v43439,
       maskMove835)]⟩,
     ⟨(blockIndex 162), (blockIndex 306), mark162, mark306, template242, [
       (EN.Certificate.SharedKeys.v43223, maskMove452), (EN.Certificate.SharedKeys.v43455,
       maskMove835)]⟩,
     ⟨(blockIndex 162), (blockIndex 307), mark162, mark307, template242, [
       (EN.Certificate.SharedKeys.v43224, maskMove452), (EN.Certificate.SharedKeys.v43456,
       maskMove835)]⟩,
     ⟨(blockIndex 162), (blockIndex 308), mark162, mark308, template242, [
       (EN.Certificate.SharedKeys.v43225, maskMove452), (EN.Certificate.SharedKeys.v43457,
       maskMove835)]⟩,
     ⟨(blockIndex 162), (blockIndex 309), mark162, mark309, template242, [
       (EN.Certificate.SharedKeys.v43206, maskMove452), (EN.Certificate.SharedKeys.v43439,
       maskMove837)]⟩,
     ⟨(blockIndex 162), (blockIndex 310), mark162, mark310, template242, [
       (EN.Certificate.SharedKeys.v43227, maskMove452), (EN.Certificate.SharedKeys.v43459,
       maskMove835)]⟩,
     ⟨(blockIndex 162), (blockIndex 311), mark162, mark311, template242, [
       (EN.Certificate.SharedKeys.v43228, maskMove452), (EN.Certificate.SharedKeys.v43460,
       maskMove835)]⟩,
     ⟨(blockIndex 162), (blockIndex 312), mark162, mark312, template242, [
       (EN.Certificate.SharedKeys.v43229, maskMove452), (EN.Certificate.SharedKeys.v43461,
       maskMove835)]⟩,
     ⟨(blockIndex 162), (blockIndex 313), mark162, mark313, template242, [
       (EN.Certificate.SharedKeys.v43230, maskMove452), (EN.Certificate.SharedKeys.v43459,
       maskMove837)]⟩,
     ⟨(blockIndex 162), (blockIndex 314), mark162, mark314, template242, [
       (EN.Certificate.SharedKeys.v43231, maskMove452), (EN.Certificate.SharedKeys.v43460,
       maskMove837)]⟩,
     ⟨(blockIndex 162), (blockIndex 315), mark162, mark315, template242, [
       (EN.Certificate.SharedKeys.v43232, maskMove452), (EN.Certificate.SharedKeys.v43461,
       maskMove837)]⟩,
     ⟨(blockIndex 162), (blockIndex 316), mark162, mark316, template245, [
       (EN.Certificate.SharedKeys.v43199, maskMove470), (EN.Certificate.SharedKeys.v43442,
       maskMove852)]⟩,
     ⟨(blockIndex 162), (blockIndex 317), mark162, mark317, template245, [
       (EN.Certificate.SharedKeys.v43248, maskMove470), (EN.Certificate.SharedKeys.v43476,
       maskMove852)]⟩,
     ⟨(blockIndex 162), (blockIndex 318), mark162, mark318, template245, [
       (EN.Certificate.SharedKeys.v43249, maskMove470), (EN.Certificate.SharedKeys.v43477,
       maskMove852)]⟩,
     ⟨(blockIndex 162), (blockIndex 319), mark162, mark319, template245, [
       (EN.Certificate.SharedKeys.v43250, maskMove470), (EN.Certificate.SharedKeys.v43478,
       maskMove852)]⟩,
     ⟨(blockIndex 162), (blockIndex 320), mark162, mark320, template245, [
       (EN.Certificate.SharedKeys.v43227, maskMove470), (EN.Certificate.SharedKeys.v43459,
       maskMove852)]⟩,
     ⟨(blockIndex 162), (blockIndex 321), mark162, mark321, template245, [
       (EN.Certificate.SharedKeys.v43228, maskMove471), (EN.Certificate.SharedKeys.v43460,
       maskMove853)]⟩,
     ⟨(blockIndex 162), (blockIndex 322), mark162, mark322, template245, [
       (EN.Certificate.SharedKeys.v43237, maskMove470), (EN.Certificate.SharedKeys.v43466,
       maskMove852)]⟩,
     ⟨(blockIndex 162), (blockIndex 323), mark162, mark323, template245, [
       (EN.Certificate.SharedKeys.v43209, maskMove470), (EN.Certificate.SharedKeys.v43445,
       maskMove854)]⟩,
     ⟨(blockIndex 162), (blockIndex 324), mark162, mark324, template245, [
       (EN.Certificate.SharedKeys.v43251, maskMove470), (EN.Certificate.SharedKeys.v43479,
       maskMove852)]⟩,
     ⟨(blockIndex 162), (blockIndex 325), mark162, mark325, template245, [
       (EN.Certificate.SharedKeys.v43252, maskMove470), (EN.Certificate.SharedKeys.v43480,
       maskMove852)]⟩] (by checked_rfl)

end Representatives5536

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5568


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 162), (blockIndex 326), mark162, mark326, template245, [
      (EN.Certificate.SharedKeys.v43253, maskMove470), (EN.Certificate.SharedKeys.v43481,
      maskMove852)]⟩,
     ⟨(blockIndex 162), (blockIndex 327), mark162, mark327, template243, [
       (EN.Certificate.SharedKeys.v43317, maskMove472), (EN.Certificate.SharedKeys.v43492,
       maskMove855)]⟩,
     ⟨(blockIndex 162), (blockIndex 328), mark162, mark328, template243, [
       (EN.Certificate.SharedKeys.v43342, maskMove472), (EN.Certificate.SharedKeys.v43505,
       maskMove855)]⟩,
     ⟨(blockIndex 162), (blockIndex 329), mark162, mark329, template243, [
       (EN.Certificate.SharedKeys.v43343, maskMove472), (EN.Certificate.SharedKeys.v43506,
       maskMove855)]⟩,
     ⟨(blockIndex 162), (blockIndex 330), mark162, mark330, template243, [
       (EN.Certificate.SharedKeys.v43344, maskMove472), (EN.Certificate.SharedKeys.v43507,
       maskMove855)]⟩,
     ⟨(blockIndex 162), (blockIndex 331), mark162, mark331, template243, [
       (EN.Certificate.SharedKeys.v43324, maskMove472), (EN.Certificate.SharedKeys.v43492,
       maskMove857)]⟩,
     ⟨(blockIndex 162), (blockIndex 332), mark162, mark332, template243, [
       (EN.Certificate.SharedKeys.v43345, maskMove472), (EN.Certificate.SharedKeys.v43508,
       maskMove855)]⟩,
     ⟨(blockIndex 162), (blockIndex 333), mark162, mark333, template243, [
       (EN.Certificate.SharedKeys.v43346, maskMove472), (EN.Certificate.SharedKeys.v43509,
       maskMove855)]⟩,
     ⟨(blockIndex 162), (blockIndex 334), mark162, mark334, template243, [
       (EN.Certificate.SharedKeys.v43347, maskMove472), (EN.Certificate.SharedKeys.v43510,
       maskMove855)]⟩,
     ⟨(blockIndex 162), (blockIndex 335), mark162, mark335, template243, [
       (EN.Certificate.SharedKeys.v43328, maskMove474), (EN.Certificate.SharedKeys.v43495,
       maskMove861)]⟩,
     ⟨(blockIndex 162), (blockIndex 336), mark162, mark336, template243, [
       (EN.Certificate.SharedKeys.v43348, maskMove472), (EN.Certificate.SharedKeys.v43508,
       maskMove857)]⟩,
     ⟨(blockIndex 162), (blockIndex 337), mark162, mark337, template243, [
       (EN.Certificate.SharedKeys.v43349, maskMove472), (EN.Certificate.SharedKeys.v43509,
       maskMove857)]⟩,
     ⟨(blockIndex 162), (blockIndex 338), mark162, mark338, template243, [
       (EN.Certificate.SharedKeys.v43350, maskMove472), (EN.Certificate.SharedKeys.v43510,
       maskMove857)]⟩,
     ⟨(blockIndex 164), (blockIndex 164), mark164, mark164, template239, [
       (EN.Certificate.SharedKeys.v37846, maskMove280), (EN.Certificate.SharedKeys.v40890,
       maskMove648)]⟩,
     ⟨(blockIndex 164), (blockIndex 165), mark164, mark165, template239, [
       (EN.Certificate.SharedKeys.v37839, maskMove283), (EN.Certificate.SharedKeys.v40873,
       maskMove649)]⟩,
     ⟨(blockIndex 164), (blockIndex 168), mark164, mark168, template239, [
       (EN.Certificate.SharedKeys.v37847, maskMove280), (EN.Certificate.SharedKeys.v40891,
       maskMove648)]⟩,
     ⟨(blockIndex 164), (blockIndex 169), mark164, mark169, template239, [
       (EN.Certificate.SharedKeys.v37843, maskMove284), (EN.Certificate.SharedKeys.v40877,
       maskMove650)]⟩,
     ⟨(blockIndex 164), (blockIndex 170), mark164, mark170, template239, [
       (EN.Certificate.SharedKeys.v37848, maskMove281), (EN.Certificate.SharedKeys.v40893,
       maskMove649)]⟩,
     ⟨(blockIndex 164), (blockIndex 246), mark164, mark246, template240, [
       (EN.Certificate.SharedKeys.v41894, maskMove336), (EN.Certificate.SharedKeys.v42855,
       maskMove693)]⟩,
     ⟨(blockIndex 164), (blockIndex 248), mark164, mark248, template240, [
       (EN.Certificate.SharedKeys.v41877, maskMove335), (EN.Certificate.SharedKeys.v42836,
       maskMove692)]⟩,
     ⟨(blockIndex 164), (blockIndex 250), mark164, mark250, template240, [
       (EN.Certificate.SharedKeys.v41896, maskMove336), (EN.Certificate.SharedKeys.v42857,
       maskMove693)]⟩,
     ⟨(blockIndex 164), (blockIndex 252), mark164, mark252, template240, [
       (EN.Certificate.SharedKeys.v41882, maskMove337), (EN.Certificate.SharedKeys.v42841,
       maskMove694)]⟩,
     ⟨(blockIndex 164), (blockIndex 253), mark164, mark253, template240, [
       (EN.Certificate.SharedKeys.v41899, maskMove336), (EN.Certificate.SharedKeys.v42861,
       maskMove693)]⟩,
     ⟨(blockIndex 164), (blockIndex 254), mark164, mark254, template240, [
       (EN.Certificate.SharedKeys.v41900, maskMove336), (EN.Certificate.SharedKeys.v42862,
       maskMove693)]⟩,
     ⟨(blockIndex 164), (blockIndex 295), mark164, mark295, template241, [
       (EN.Certificate.SharedKeys.v43090, maskMove449), (EN.Certificate.SharedKeys.v43390,
       maskMove832)]⟩,
     ⟨(blockIndex 164), (blockIndex 296), mark164, mark296, template241, [
       (EN.Certificate.SharedKeys.v43105, maskMove449), (EN.Certificate.SharedKeys.v43407,
       maskMove832)]⟩,
     ⟨(blockIndex 164), (blockIndex 298), mark164, mark298, template241, [
       (EN.Certificate.SharedKeys.v43114, maskMove449), (EN.Certificate.SharedKeys.v43417,
       maskMove832)]⟩,
     ⟨(blockIndex 164), (blockIndex 299), mark164, mark299, template241, [
       (EN.Certificate.SharedKeys.v43108, maskMove451), (EN.Certificate.SharedKeys.v43410,
       maskMove834)]⟩,
     ⟨(blockIndex 164), (blockIndex 301), mark164, mark301, template241, [
       (EN.Certificate.SharedKeys.v43115, maskMove449), (EN.Certificate.SharedKeys.v43418,
       maskMove832)]⟩,
     ⟨(blockIndex 164), (blockIndex 302), mark164, mark302, template241, [
       (EN.Certificate.SharedKeys.v43116, maskMove449), (EN.Certificate.SharedKeys.v43420,
       maskMove832)]⟩,
     ⟨(blockIndex 164), (blockIndex 304), mark164, mark304, template241, [
       (EN.Certificate.SharedKeys.v43117, maskMove449), (EN.Certificate.SharedKeys.v43421,
       maskMove832)]⟩,
     ⟨(blockIndex 164), (blockIndex 305), mark164, mark305, template242, [
       (EN.Certificate.SharedKeys.v43197, maskMove452), (EN.Certificate.SharedKeys.v43440,
       maskMove835)]⟩] (by checked_rfl)

end Representatives5568

namespace Representatives5600


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 164), (blockIndex 306), mark164, mark306, template242, [
      (EN.Certificate.SharedKeys.v43225, maskMove452), (EN.Certificate.SharedKeys.v43457,
      maskMove835)]⟩,
     ⟨(blockIndex 164), (blockIndex 308), mark164, mark308, template242, [
       (EN.Certificate.SharedKeys.v43235, maskMove452), (EN.Certificate.SharedKeys.v43464,
       maskMove835)]⟩,
     ⟨(blockIndex 164), (blockIndex 309), mark164, mark309, template242, [
       (EN.Certificate.SharedKeys.v43207, maskMove452), (EN.Certificate.SharedKeys.v43440,
       maskMove837)]⟩,
     ⟨(blockIndex 164), (blockIndex 310), mark164, mark310, template242, [
       (EN.Certificate.SharedKeys.v43237, maskMove452), (EN.Certificate.SharedKeys.v43466,
       maskMove835)]⟩,
     ⟨(blockIndex 164), (blockIndex 312), mark164, mark312, template242, [
       (EN.Certificate.SharedKeys.v43238, maskMove452), (EN.Certificate.SharedKeys.v43467,
       maskMove835)]⟩,
     ⟨(blockIndex 164), (blockIndex 313), mark164, mark313, template242, [
       (EN.Certificate.SharedKeys.v43239, maskMove452), (EN.Certificate.SharedKeys.v43466,
       maskMove837)]⟩,
     ⟨(blockIndex 164), (blockIndex 315), mark164, mark315, template242, [
       (EN.Certificate.SharedKeys.v43240, maskMove452), (EN.Certificate.SharedKeys.v43467,
       maskMove837)]⟩,
     ⟨(blockIndex 164), (blockIndex 316), mark164, mark316, template245, [
       (EN.Certificate.SharedKeys.v43200, maskMove470), (EN.Certificate.SharedKeys.v43443,
       maskMove852)]⟩,
     ⟨(blockIndex 164), (blockIndex 317), mark164, mark317, template245, [
       (EN.Certificate.SharedKeys.v43250, maskMove470), (EN.Certificate.SharedKeys.v43478,
       maskMove852)]⟩,
     ⟨(blockIndex 164), (blockIndex 319), mark164, mark319, template245, [
       (EN.Certificate.SharedKeys.v43256, maskMove470), (EN.Certificate.SharedKeys.v43484,
       maskMove852)]⟩,
     ⟨(blockIndex 164), (blockIndex 320), mark164, mark320, template245, [
       (EN.Certificate.SharedKeys.v43229, maskMove470), (EN.Certificate.SharedKeys.v43461,
       maskMove852)]⟩,
     ⟨(blockIndex 164), (blockIndex 322), mark164, mark322, template245, [
       (EN.Certificate.SharedKeys.v43238, maskMove470), (EN.Certificate.SharedKeys.v43467,
       maskMove852)]⟩,
     ⟨(blockIndex 164), (blockIndex 323), mark164, mark323, template245, [
       (EN.Certificate.SharedKeys.v43210, maskMove470), (EN.Certificate.SharedKeys.v43446,
       maskMove854)]⟩,
     ⟨(blockIndex 164), (blockIndex 324), mark164, mark324, template245, [
       (EN.Certificate.SharedKeys.v43257, maskMove470), (EN.Certificate.SharedKeys.v43481,
       maskMove854)]⟩,
     ⟨(blockIndex 164), (blockIndex 326), mark164, mark326, template245, [
       (EN.Certificate.SharedKeys.v43258, maskMove470), (EN.Certificate.SharedKeys.v43485,
       maskMove852)]⟩,
     ⟨(blockIndex 164), (blockIndex 327), mark164, mark327, template243, [
       (EN.Certificate.SharedKeys.v43318, maskMove472), (EN.Certificate.SharedKeys.v43493,
       maskMove855)]⟩,
     ⟨(blockIndex 164), (blockIndex 328), mark164, mark328, template243, [
       (EN.Certificate.SharedKeys.v43344, maskMove472), (EN.Certificate.SharedKeys.v43507,
       maskMove855)]⟩,
     ⟨(blockIndex 164), (blockIndex 330), mark164, mark330, template243, [
       (EN.Certificate.SharedKeys.v43353, maskMove472), (EN.Certificate.SharedKeys.v43513,
       maskMove855)]⟩,
     ⟨(blockIndex 164), (blockIndex 331), mark164, mark331, template243, [
       (EN.Certificate.SharedKeys.v43325, maskMove472), (EN.Certificate.SharedKeys.v43493,
       maskMove857)]⟩,
     ⟨(blockIndex 164), (blockIndex 332), mark164, mark332, template243, [
       (EN.Certificate.SharedKeys.v43347, maskMove474), (EN.Certificate.SharedKeys.v43510,
       maskMove858)]⟩,
     ⟨(blockIndex 164), (blockIndex 334), mark164, mark334, template243, [
       (EN.Certificate.SharedKeys.v43354, maskMove472), (EN.Certificate.SharedKeys.v43514,
       maskMove855)]⟩,
     ⟨(blockIndex 164), (blockIndex 335), mark164, mark335, template243, [
       (EN.Certificate.SharedKeys.v43329, maskMove474), (EN.Certificate.SharedKeys.v43496,
       maskMove861)]⟩,
     ⟨(blockIndex 164), (blockIndex 336), mark164, mark336, template243, [
       (EN.Certificate.SharedKeys.v43355, maskMove472), (EN.Certificate.SharedKeys.v43510,
       maskMove859)]⟩,
     ⟨(blockIndex 164), (blockIndex 338), mark164, mark338, template243, [
       (EN.Certificate.SharedKeys.v43356, maskMove472), (EN.Certificate.SharedKeys.v43514,
       maskMove857)]⟩,
     ⟨(blockIndex 165), (blockIndex 165), mark165, mark165, template239, [
       (EN.Certificate.SharedKeys.v37837, maskMove282), (EN.Certificate.SharedKeys.v40871,
       maskMove648)]⟩,
     ⟨(blockIndex 165), (blockIndex 169), mark165, mark169, template239, [
       (EN.Certificate.SharedKeys.v37841, maskMove282), (EN.Certificate.SharedKeys.v40875,
       maskMove648)]⟩,
     ⟨(blockIndex 165), (blockIndex 170), mark165, mark170, template239, [
       (EN.Certificate.SharedKeys.v37845, maskMove282), (EN.Certificate.SharedKeys.v40880,
       maskMove648)]⟩,
     ⟨(blockIndex 165), (blockIndex 248), mark165, mark248, template240, [
       (EN.Certificate.SharedKeys.v41874, maskMove336), (EN.Certificate.SharedKeys.v42833,
       maskMove693)]⟩,
     ⟨(blockIndex 165), (blockIndex 252), mark165, mark252, template240, [
       (EN.Certificate.SharedKeys.v41879, maskMove336), (EN.Certificate.SharedKeys.v42838,
       maskMove693)]⟩,
     ⟨(blockIndex 165), (blockIndex 253), mark165, mark253, template240, [
       (EN.Certificate.SharedKeys.v41885, maskMove336), (EN.Certificate.SharedKeys.v42845,
       maskMove693)]⟩,
     ⟨(blockIndex 165), (blockIndex 254), mark165, mark254, template240, [
       (EN.Certificate.SharedKeys.v41886, maskMove336), (EN.Certificate.SharedKeys.v42846,
       maskMove693)]⟩,
     ⟨(blockIndex 165), (blockIndex 295), mark165, mark295, template241, [
       (EN.Certificate.SharedKeys.v43088, maskMove449), (EN.Certificate.SharedKeys.v43388,
       maskMove832)]⟩] (by checked_rfl)

end Representatives5600

end EN.Certificate.ReplayFlagActions.Block334
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5632


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 296), mark165, mark296, template241, [
      (EN.Certificate.SharedKeys.v43095, maskMove449), (EN.Certificate.SharedKeys.v43396,
      maskMove832)]⟩,
     ⟨(blockIndex 165), (blockIndex 298), mark165, mark298, template241, [
       (EN.Certificate.SharedKeys.v43096, maskMove449), (EN.Certificate.SharedKeys.v43397,
       maskMove832)]⟩,
     ⟨(blockIndex 165), (blockIndex 299), mark165, mark299, template241, [
       (EN.Certificate.SharedKeys.v43098, maskMove449), (EN.Certificate.SharedKeys.v43399,
       maskMove832)]⟩,
     ⟨(blockIndex 165), (blockIndex 301), mark165, mark301, template241, [
       (EN.Certificate.SharedKeys.v43099, maskMove449), (EN.Certificate.SharedKeys.v43400,
       maskMove832)]⟩,
     ⟨(blockIndex 165), (blockIndex 302), mark165, mark302, template241, [
       (EN.Certificate.SharedKeys.v43100, maskMove449), (EN.Certificate.SharedKeys.v43402,
       maskMove832)]⟩,
     ⟨(blockIndex 165), (blockIndex 304), mark165, mark304, template241, [
       (EN.Certificate.SharedKeys.v43101, maskMove449), (EN.Certificate.SharedKeys.v43403,
       maskMove832)]⟩,
     ⟨(blockIndex 165), (blockIndex 305), mark165, mark305, template242, [
       (EN.Certificate.SharedKeys.v43195, maskMove452), (EN.Certificate.SharedKeys.v43438,
       maskMove835)]⟩,
     ⟨(blockIndex 165), (blockIndex 306), mark165, mark306, template242, [
       (EN.Certificate.SharedKeys.v43215, maskMove452), (EN.Certificate.SharedKeys.v43449,
       maskMove835)]⟩,
     ⟨(blockIndex 165), (blockIndex 308), mark165, mark308, template242, [
       (EN.Certificate.SharedKeys.v43216, maskMove452), (EN.Certificate.SharedKeys.v43450,
       maskMove835)]⟩,
     ⟨(blockIndex 165), (blockIndex 309), mark165, mark309, template242, [
       (EN.Certificate.SharedKeys.v43205, maskMove452), (EN.Certificate.SharedKeys.v43438,
       maskMove837)]⟩,
     ⟨(blockIndex 165), (blockIndex 310), mark165, mark310, template242, [
       (EN.Certificate.SharedKeys.v43218, maskMove452), (EN.Certificate.SharedKeys.v43452,
       maskMove835)]⟩,
     ⟨(blockIndex 165), (blockIndex 312), mark165, mark312, template242, [
       (EN.Certificate.SharedKeys.v43219, maskMove452), (EN.Certificate.SharedKeys.v43453,
       maskMove835)]⟩,
     ⟨(blockIndex 165), (blockIndex 313), mark165, mark313, template242, [
       (EN.Certificate.SharedKeys.v43220, maskMove452), (EN.Certificate.SharedKeys.v43452,
       maskMove837)]⟩,
     ⟨(blockIndex 165), (blockIndex 315), mark165, mark315, template242, [
       (EN.Certificate.SharedKeys.v43221, maskMove452), (EN.Certificate.SharedKeys.v43453,
       maskMove837)]⟩,
     ⟨(blockIndex 165), (blockIndex 316), mark165, mark316, template245, [
       (EN.Certificate.SharedKeys.v43198, maskMove470), (EN.Certificate.SharedKeys.v43441,
       maskMove852)]⟩,
     ⟨(blockIndex 165), (blockIndex 317), mark165, mark317, template245, [
       (EN.Certificate.SharedKeys.v43243, maskMove470), (EN.Certificate.SharedKeys.v43470,
       maskMove852)]⟩,
     ⟨(blockIndex 165), (blockIndex 319), mark165, mark319, template245, [
       (EN.Certificate.SharedKeys.v43244, maskMove470), (EN.Certificate.SharedKeys.v43471,
       maskMove852)]⟩,
     ⟨(blockIndex 165), (blockIndex 320), mark165, mark320, template245, [
       (EN.Certificate.SharedKeys.v43226, maskMove470), (EN.Certificate.SharedKeys.v43458,
       maskMove852)]⟩,
     ⟨(blockIndex 165), (blockIndex 322), mark165, mark322, template245, [
       (EN.Certificate.SharedKeys.v43236, maskMove470), (EN.Certificate.SharedKeys.v43465,
       maskMove852)]⟩,
     ⟨(blockIndex 165), (blockIndex 323), mark165, mark323, template245, [
       (EN.Certificate.SharedKeys.v43208, maskMove470), (EN.Certificate.SharedKeys.v43444,
       maskMove854)]⟩,
     ⟨(blockIndex 165), (blockIndex 324), mark165, mark324, template245, [
       (EN.Certificate.SharedKeys.v43245, maskMove470), (EN.Certificate.SharedKeys.v43473,
       maskMove852)]⟩,
     ⟨(blockIndex 165), (blockIndex 326), mark165, mark326, template245, [
       (EN.Certificate.SharedKeys.v43246, maskMove470), (EN.Certificate.SharedKeys.v43474,
       maskMove852)]⟩,
     ⟨(blockIndex 165), (blockIndex 327), mark165, mark327, template243, [
       (EN.Certificate.SharedKeys.v43316, maskMove472), (EN.Certificate.SharedKeys.v43491,
       maskMove855)]⟩,
     ⟨(blockIndex 165), (blockIndex 328), mark165, mark328, template243, [
       (EN.Certificate.SharedKeys.v43334, maskMove472), (EN.Certificate.SharedKeys.v43499,
       maskMove855)]⟩,
     ⟨(blockIndex 165), (blockIndex 330), mark165, mark330, template243, [
       (EN.Certificate.SharedKeys.v43335, maskMove472), (EN.Certificate.SharedKeys.v43500,
       maskMove855)]⟩,
     ⟨(blockIndex 165), (blockIndex 331), mark165, mark331, template243, [
       (EN.Certificate.SharedKeys.v43323, maskMove472), (EN.Certificate.SharedKeys.v43491,
       maskMove857)]⟩,
     ⟨(blockIndex 165), (blockIndex 332), mark165, mark332, template243, [
       (EN.Certificate.SharedKeys.v43337, maskMove472), (EN.Certificate.SharedKeys.v43502,
       maskMove855)]⟩,
     ⟨(blockIndex 165), (blockIndex 334), mark165, mark334, template243, [
       (EN.Certificate.SharedKeys.v43338, maskMove472), (EN.Certificate.SharedKeys.v43503,
       maskMove855)]⟩,
     ⟨(blockIndex 165), (blockIndex 335), mark165, mark335, template243, [
       (EN.Certificate.SharedKeys.v43327, maskMove474), (EN.Certificate.SharedKeys.v43494,
       maskMove861)]⟩,
     ⟨(blockIndex 165), (blockIndex 336), mark165, mark336, template243, [
       (EN.Certificate.SharedKeys.v43339, maskMove472), (EN.Certificate.SharedKeys.v43502,
       maskMove857)]⟩,
     ⟨(blockIndex 165), (blockIndex 338), mark165, mark338, template243, [
       (EN.Certificate.SharedKeys.v43340, maskMove472), (EN.Certificate.SharedKeys.v43503,
       maskMove857)]⟩,
     ⟨(blockIndex 170), (blockIndex 170), mark170, mark170, template239, [
       (EN.Certificate.SharedKeys.v37850, maskMove280), (EN.Certificate.SharedKeys.v40898,
       maskMove648)]⟩] (by checked_rfl)

end Representatives5632

namespace Representatives5664


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 171), mark170, mark171, template239, [
      (EN.Certificate.SharedKeys.v37851, maskMove280), (EN.Certificate.SharedKeys.v40899,
      maskMove648)]⟩,
     ⟨(blockIndex 170), (blockIndex 253), mark170, mark253, template240, [
       (EN.Certificate.SharedKeys.v41903, maskMove336), (EN.Certificate.SharedKeys.v42868,
       maskMove693)]⟩,
     ⟨(blockIndex 170), (blockIndex 254), mark170, mark254, template240, [
       (EN.Certificate.SharedKeys.v41904, maskMove336), (EN.Certificate.SharedKeys.v42869,
       maskMove693)]⟩,
     ⟨(blockIndex 170), (blockIndex 294), mark170, mark294, template244, [
       (EN.Certificate.SharedKeys.v41906, maskMove432), (EN.Certificate.SharedKeys.v42871,
       maskMove821)]⟩,
     ⟨(blockIndex 170), (blockIndex 295), mark170, mark295, template241, [
       (EN.Certificate.SharedKeys.v43093, maskMove449), (EN.Certificate.SharedKeys.v43394,
       maskMove832)]⟩,
     ⟨(blockIndex 170), (blockIndex 296), mark170, mark296, template241, [
       (EN.Certificate.SharedKeys.v43112, maskMove449), (EN.Certificate.SharedKeys.v43415,
       maskMove832)]⟩,
     ⟨(blockIndex 170), (blockIndex 297), mark170, mark297, template241, [
       (EN.Certificate.SharedKeys.v43113, maskMove450), (EN.Certificate.SharedKeys.v43416,
       maskMove833)]⟩,
     ⟨(blockIndex 170), (blockIndex 298), mark170, mark298, template241, [
       (EN.Certificate.SharedKeys.v43118, maskMove449), (EN.Certificate.SharedKeys.v43422,
       maskMove832)]⟩,
     ⟨(blockIndex 170), (blockIndex 302), mark170, mark302, template241, [
       (EN.Certificate.SharedKeys.v43122, maskMove449), (EN.Certificate.SharedKeys.v43430,
       maskMove832)]⟩,
     ⟨(blockIndex 170), (blockIndex 303), mark170, mark303, template241, [
       (EN.Certificate.SharedKeys.v43123, maskMove450), (EN.Certificate.SharedKeys.v43431,
       maskMove833)]⟩,
     ⟨(blockIndex 170), (blockIndex 304), mark170, mark304, template241, [
       (EN.Certificate.SharedKeys.v43125, maskMove449), (EN.Certificate.SharedKeys.v43433,
       maskMove832)]⟩,
     ⟨(blockIndex 170), (blockIndex 305), mark170, mark305, template242, [
       (EN.Certificate.SharedKeys.v43203, maskMove452), (EN.Certificate.SharedKeys.v43447,
       maskMove835)]⟩,
     ⟨(blockIndex 170), (blockIndex 306), mark170, mark306, template242, [
       (EN.Certificate.SharedKeys.v43233, maskMove452), (EN.Certificate.SharedKeys.v43462,
       maskMove835)]⟩,
     ⟨(blockIndex 170), (blockIndex 307), mark170, mark307, template242, [
       (EN.Certificate.SharedKeys.v43234, maskMove453), (EN.Certificate.SharedKeys.v43463,
       maskMove836)]⟩,
     ⟨(blockIndex 170), (blockIndex 308), mark170, mark308, template242, [
       (EN.Certificate.SharedKeys.v43241, maskMove452), (EN.Certificate.SharedKeys.v43468,
       maskMove835)]⟩,
     ⟨(blockIndex 170), (blockIndex 309), mark170, mark309, template242, [
       (EN.Certificate.SharedKeys.v43213, maskMove452), (EN.Certificate.SharedKeys.v43447,
       maskMove837)]⟩,
     ⟨(blockIndex 170), (blockIndex 310), mark170, mark310, template242, [
       (EN.Certificate.SharedKeys.v43254, maskMove452), (EN.Certificate.SharedKeys.v43482,
       maskMove835)]⟩,
     ⟨(blockIndex 170), (blockIndex 311), mark170, mark311, template242, [
       (EN.Certificate.SharedKeys.v43255, maskMove453), (EN.Certificate.SharedKeys.v43483,
       maskMove836)]⟩,
     ⟨(blockIndex 170), (blockIndex 312), mark170, mark312, template242, [
       (EN.Certificate.SharedKeys.v43259, maskMove452), (EN.Certificate.SharedKeys.v43486,
       maskMove835)]⟩,
     ⟨(blockIndex 170), (blockIndex 313), mark170, mark313, template242, [
       (EN.Certificate.SharedKeys.v43263, maskMove452), (EN.Certificate.SharedKeys.v43482,
       maskMove837)]⟩,
     ⟨(blockIndex 170), (blockIndex 314), mark170, mark314, template242, [
       (EN.Certificate.SharedKeys.v43264, maskMove453), (EN.Certificate.SharedKeys.v43483,
       maskMove838)]⟩,
     ⟨(blockIndex 170), (blockIndex 315), mark170, mark315, template242, [
       (EN.Certificate.SharedKeys.v43266, maskMove452), (EN.Certificate.SharedKeys.v43486,
       maskMove837)]⟩,
     ⟨(blockIndex 170), (blockIndex 327), mark170, mark327, template243, [
       (EN.Certificate.SharedKeys.v43321, maskMove472), (EN.Certificate.SharedKeys.v43497,
       maskMove855)]⟩,
     ⟨(blockIndex 170), (blockIndex 328), mark170, mark328, template243, [
       (EN.Certificate.SharedKeys.v43351, maskMove472), (EN.Certificate.SharedKeys.v43511,
       maskMove855)]⟩,
     ⟨(blockIndex 170), (blockIndex 329), mark170, mark329, template243, [
       (EN.Certificate.SharedKeys.v43352, maskMove473), (EN.Certificate.SharedKeys.v43512,
       maskMove856)]⟩,
     ⟨(blockIndex 170), (blockIndex 330), mark170, mark330, template243, [
       (EN.Certificate.SharedKeys.v43357, maskMove472), (EN.Certificate.SharedKeys.v43515,
       maskMove855)]⟩,
     ⟨(blockIndex 170), (blockIndex 331), mark170, mark331, template243, [
       (EN.Certificate.SharedKeys.v43332, maskMove472), (EN.Certificate.SharedKeys.v43497,
       maskMove857)]⟩,
     ⟨(blockIndex 170), (blockIndex 336), mark170, mark336, template243, [
       (EN.Certificate.SharedKeys.v43361, maskMove472), (EN.Certificate.SharedKeys.v43511,
       maskMove859)]⟩,
     ⟨(blockIndex 170), (blockIndex 337), mark170, mark337, template243, [
       (EN.Certificate.SharedKeys.v43362, maskMove473), (EN.Certificate.SharedKeys.v43512,
       maskMove860)]⟩,
     ⟨(blockIndex 170), (blockIndex 338), mark170, mark338, template243, [
       (EN.Certificate.SharedKeys.v43364, maskMove472), (EN.Certificate.SharedKeys.v43515,
       maskMove859)]⟩,
     ⟨(blockIndex 295), (blockIndex 295), mark295, mark295, template246, [
       (EN.Certificate.SharedKeys.v36691, maskMove475), (EN.Certificate.SharedKeys.v43539,
       maskMove862)]⟩,
     ⟨(blockIndex 295), (blockIndex 296), mark295, mark296, template246, [
       (EN.Certificate.SharedKeys.v36685, maskMove475), (EN.Certificate.SharedKeys.v43540,
       maskMove862)]⟩] (by checked_rfl)

end Representatives5664

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5696


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 295), (blockIndex 302), mark295, mark302, template246, [
      (EN.Certificate.SharedKeys.v36690, maskMove476), (EN.Certificate.SharedKeys.v43542,
      maskMove863)]⟩,
     ⟨(blockIndex 295), (blockIndex 305), mark295, mark305, template247, [
       (EN.Certificate.SharedKeys.v43385, maskMove477), (EN.Certificate.SharedKeys.v43553,
       maskMove865)]⟩,
     ⟨(blockIndex 295), (blockIndex 306), mark295, mark306, template247, [
       (EN.Certificate.SharedKeys.v43373, maskMove477), (EN.Certificate.SharedKeys.v43554,
       maskMove865)]⟩,
     ⟨(blockIndex 295), (blockIndex 309), mark295, mark309, template247, [
       (EN.Certificate.SharedKeys.v43386, maskMove477), (EN.Certificate.SharedKeys.v43550,
       maskMove865)]⟩,
     ⟨(blockIndex 295), (blockIndex 310), mark295, mark310, template247, [
       (EN.Certificate.SharedKeys.v43380, maskMove477), (EN.Certificate.SharedKeys.v43558,
       maskMove865)]⟩,
     ⟨(blockIndex 295), (blockIndex 313), mark295, mark313, template247, [
       (EN.Certificate.SharedKeys.v43381, maskMove479), (EN.Certificate.SharedKeys.v43556,
       maskMove865)]⟩,
     ⟨(blockIndex 295), (blockIndex 327), mark295, mark327, template248, [
       (EN.Certificate.SharedKeys.v43526, maskMove496), (EN.Certificate.SharedKeys.v43591,
       maskMove883)]⟩,
     ⟨(blockIndex 295), (blockIndex 328), mark295, mark328, template248, [
       (EN.Certificate.SharedKeys.v43528, maskMove496), (EN.Certificate.SharedKeys.v43592,
       maskMove883)]⟩,
     ⟨(blockIndex 295), (blockIndex 331), mark295, mark331, template248, [
       (EN.Certificate.SharedKeys.v43527, maskMove496), (EN.Certificate.SharedKeys.v43575,
       maskMove883)]⟩,
     ⟨(blockIndex 295), (blockIndex 336), mark295, mark336, template248, [
       (EN.Certificate.SharedKeys.v43529, maskMove496), (EN.Certificate.SharedKeys.v43586,
       maskMove883)]⟩,
     ⟨(blockIndex 296), (blockIndex 296), mark296, mark296, template246, [
       (EN.Certificate.SharedKeys.v36679, maskMove475), (EN.Certificate.SharedKeys.v43543,
       maskMove862)]⟩,
     ⟨(blockIndex 296), (blockIndex 297), mark296, mark297, template246, [
       (EN.Certificate.SharedKeys.v36682, maskMove475), (EN.Certificate.SharedKeys.v43544,
       maskMove862)]⟩,
     ⟨(blockIndex 296), (blockIndex 299), mark296, mark299, template246, [
       (EN.Certificate.SharedKeys.v36680, maskMove475), (EN.Certificate.SharedKeys.v43547,
       maskMove862)]⟩,
     ⟨(blockIndex 296), (blockIndex 300), mark296, mark300, template246, [
       (EN.Certificate.SharedKeys.v36683, maskMove475), (EN.Certificate.SharedKeys.v43548,
       maskMove862)]⟩,
     ⟨(blockIndex 296), (blockIndex 302), mark296, mark302, template246, [
       (EN.Certificate.SharedKeys.v36681, maskMove476), (EN.Certificate.SharedKeys.v43545,
       maskMove863)]⟩,
     ⟨(blockIndex 296), (blockIndex 303), mark296, mark303, template246, [
       (EN.Certificate.SharedKeys.v36684, maskMove476), (EN.Certificate.SharedKeys.v43546,
       maskMove863)]⟩,
     ⟨(blockIndex 296), (blockIndex 305), mark296, mark305, template247, [
       (EN.Certificate.SharedKeys.v43373, maskMove477), (EN.Certificate.SharedKeys.v43554,
       maskMove865)]⟩,
     ⟨(blockIndex 296), (blockIndex 306), mark296, mark306, template247, [
       (EN.Certificate.SharedKeys.v43367, maskMove477), (EN.Certificate.SharedKeys.v43559,
       maskMove865)]⟩,
     ⟨(blockIndex 296), (blockIndex 307), mark296, mark307, template247, [
       (EN.Certificate.SharedKeys.v43370, maskMove477), (EN.Certificate.SharedKeys.v43560,
       maskMove865)]⟩,
     ⟨(blockIndex 296), (blockIndex 309), mark296, mark309, template247, [
       (EN.Certificate.SharedKeys.v43373, maskMove479), (EN.Certificate.SharedKeys.v43551,
       maskMove865)]⟩,
     ⟨(blockIndex 296), (blockIndex 310), mark296, mark310, template247, [
       (EN.Certificate.SharedKeys.v43368, maskMove477), (EN.Certificate.SharedKeys.v43565,
       maskMove865)]⟩,
     ⟨(blockIndex 296), (blockIndex 311), mark296, mark311, template247, [
       (EN.Certificate.SharedKeys.v43371, maskMove477), (EN.Certificate.SharedKeys.v43566,
       maskMove865)]⟩,
     ⟨(blockIndex 296), (blockIndex 313), mark296, mark313, template247, [
       (EN.Certificate.SharedKeys.v43368, maskMove479), (EN.Certificate.SharedKeys.v43561,
       maskMove865)]⟩,
     ⟨(blockIndex 296), (blockIndex 314), mark296, mark314, template247, [
       (EN.Certificate.SharedKeys.v43371, maskMove479), (EN.Certificate.SharedKeys.v43562,
       maskMove865)]⟩,
     ⟨(blockIndex 296), (blockIndex 316), mark296, mark316, template249, [
       (EN.Certificate.SharedKeys.v43380, maskMove491), (EN.Certificate.SharedKeys.v43558,
       maskMove874)]⟩,
     ⟨(blockIndex 296), (blockIndex 317), mark296, mark317, template249, [
       (EN.Certificate.SharedKeys.v43374, maskMove491), (EN.Certificate.SharedKeys.v43567,
       maskMove872)]⟩,
     ⟨(blockIndex 296), (blockIndex 318), mark296, mark318, template249, [
       (EN.Certificate.SharedKeys.v43377, maskMove491), (EN.Certificate.SharedKeys.v43568,
       maskMove872)]⟩,
     ⟨(blockIndex 296), (blockIndex 320), mark296, mark320, template249, [
       (EN.Certificate.SharedKeys.v43368, maskMove491), (EN.Certificate.SharedKeys.v43565,
       maskMove874)]⟩,
     ⟨(blockIndex 296), (blockIndex 321), mark296, mark321, template249, [
       (EN.Certificate.SharedKeys.v43371, maskMove492), (EN.Certificate.SharedKeys.v43566,
       maskMove875)]⟩,
     ⟨(blockIndex 296), (blockIndex 323), mark296, mark323, template249, [
       (EN.Certificate.SharedKeys.v43381, maskMove491), (EN.Certificate.SharedKeys.v43552,
       maskMove872)]⟩,
     ⟨(blockIndex 296), (blockIndex 324), mark296, mark324, template249, [
       (EN.Certificate.SharedKeys.v43375, maskMove491), (EN.Certificate.SharedKeys.v43563,
       maskMove872)]⟩,
     ⟨(blockIndex 296), (blockIndex 325), mark296, mark325, template249, [
       (EN.Certificate.SharedKeys.v43378, maskMove491), (EN.Certificate.SharedKeys.v43564,
       maskMove873)]⟩] (by checked_rfl)

end Representatives5696

namespace Representatives5728


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 296), (blockIndex 327), mark296, mark327, template248, [
      (EN.Certificate.SharedKeys.v43528, maskMove496), (EN.Certificate.SharedKeys.v43592,
      maskMove883)]⟩,
     ⟨(blockIndex 296), (blockIndex 328), mark296, mark328, template248, [
       (EN.Certificate.SharedKeys.v43531, maskMove496), (EN.Certificate.SharedKeys.v43594,
       maskMove883)]⟩,
     ⟨(blockIndex 296), (blockIndex 329), mark296, mark329, template248, [
       (EN.Certificate.SharedKeys.v43532, maskMove496), (EN.Certificate.SharedKeys.v43595,
       maskMove883)]⟩,
     ⟨(blockIndex 296), (blockIndex 331), mark296, mark331, template248, [
       (EN.Certificate.SharedKeys.v43528, maskMove498), (EN.Certificate.SharedKeys.v43576,
       maskMove883)]⟩,
     ⟨(blockIndex 296), (blockIndex 332), mark296, mark332, template248, [
       (EN.Certificate.SharedKeys.v43533, maskMove496), (EN.Certificate.SharedKeys.v43596,
       maskMove883)]⟩,
     ⟨(blockIndex 296), (blockIndex 333), mark296, mark333, template248, [
       (EN.Certificate.SharedKeys.v43534, maskMove496), (EN.Certificate.SharedKeys.v43597,
       maskMove883)]⟩,
     ⟨(blockIndex 296), (blockIndex 335), mark296, mark335, template248, [
       (EN.Certificate.SharedKeys.v43529, maskMove501), (EN.Certificate.SharedKeys.v43577,
       maskMove885)]⟩,
     ⟨(blockIndex 296), (blockIndex 336), mark296, mark336, template248, [
       (EN.Certificate.SharedKeys.v43533, maskMove498), (EN.Certificate.SharedKeys.v43587,
       maskMove883)]⟩,
     ⟨(blockIndex 296), (blockIndex 337), mark296, mark337, template248, [
       (EN.Certificate.SharedKeys.v43534, maskMove498), (EN.Certificate.SharedKeys.v43588,
       maskMove884)]⟩,
     ⟨(blockIndex 302), (blockIndex 302), mark302, mark302, template246, [
       (EN.Certificate.SharedKeys.v36687, maskMove475), (EN.Certificate.SharedKeys.v43547,
       maskMove864)]⟩,
     ⟨(blockIndex 302), (blockIndex 303), mark302, mark303, template246, [
       (EN.Certificate.SharedKeys.v36689, maskMove475), (EN.Certificate.SharedKeys.v43548,
       maskMove864)]⟩,
     ⟨(blockIndex 302), (blockIndex 305), mark302, mark305, template247, [
       (EN.Certificate.SharedKeys.v43384, maskMove477), (EN.Certificate.SharedKeys.v43557,
       maskMove865)]⟩,
     ⟨(blockIndex 302), (blockIndex 306), mark302, mark306, template247, [
       (EN.Certificate.SharedKeys.v43369, maskMove477), (EN.Certificate.SharedKeys.v43563,
       maskMove865)]⟩,
     ⟨(blockIndex 302), (blockIndex 307), mark302, mark307, template247, [
       (EN.Certificate.SharedKeys.v43372, maskMove478), (EN.Certificate.SharedKeys.v43564,
       maskMove866)]⟩,
     ⟨(blockIndex 302), (blockIndex 309), mark302, mark309, template247, [
       (EN.Certificate.SharedKeys.v43384, maskMove479), (EN.Certificate.SharedKeys.v43552,
       maskMove865)]⟩,
     ⟨(blockIndex 302), (blockIndex 310), mark302, mark310, template247, [
       (EN.Certificate.SharedKeys.v43376, maskMove477), (EN.Certificate.SharedKeys.v43569,
       maskMove865)]⟩,
     ⟨(blockIndex 302), (blockIndex 311), mark302, mark311, template247, [
       (EN.Certificate.SharedKeys.v43379, maskMove478), (EN.Certificate.SharedKeys.v43570,
       maskMove865)]⟩,
     ⟨(blockIndex 302), (blockIndex 313), mark302, mark313, template247, [
       (EN.Certificate.SharedKeys.v43376, maskMove479), (EN.Certificate.SharedKeys.v43565,
       maskMove867)]⟩,
     ⟨(blockIndex 302), (blockIndex 314), mark302, mark314, template247, [
       (EN.Certificate.SharedKeys.v43379, maskMove480), (EN.Certificate.SharedKeys.v43566,
       maskMove868)]⟩,
     ⟨(blockIndex 302), (blockIndex 327), mark302, mark327, template248, [
       (EN.Certificate.SharedKeys.v43530, maskMove496), (EN.Certificate.SharedKeys.v43593,
       maskMove883)]⟩,
     ⟨(blockIndex 302), (blockIndex 328), mark302, mark328, template248, [
       (EN.Certificate.SharedKeys.v43535, maskMove496), (EN.Certificate.SharedKeys.v43598,
       maskMove883)]⟩,
     ⟨(blockIndex 302), (blockIndex 329), mark302, mark329, template248, [
       (EN.Certificate.SharedKeys.v43536, maskMove497), (EN.Certificate.SharedKeys.v43599,
       maskMove884)]⟩,
     ⟨(blockIndex 302), (blockIndex 331), mark302, mark331, template248, [
       (EN.Certificate.SharedKeys.v43530, maskMove498), (EN.Certificate.SharedKeys.v43578,
       maskMove883)]⟩,
     ⟨(blockIndex 302), (blockIndex 336), mark302, mark336, template248, [
       (EN.Certificate.SharedKeys.v43535, maskMove499), (EN.Certificate.SharedKeys.v43589,
       maskMove883)]⟩,
     ⟨(blockIndex 302), (blockIndex 337), mark302, mark337, template248, [
       (EN.Certificate.SharedKeys.v43536, maskMove500), (EN.Certificate.SharedKeys.v43590,
       maskMove884)]⟩,
     ⟨(blockIndex 305), (blockIndex 305), mark305, mark305, template250, [
       (EN.Certificate.SharedKeys.v43518, maskMove481), (EN.Certificate.SharedKeys.v43579,
       maskMove869)]⟩,
     ⟨(blockIndex 305), (blockIndex 306), mark305, mark306, template250, [
       (EN.Certificate.SharedKeys.v43520, maskMove486), (EN.Certificate.SharedKeys.v43580,
       maskMove869)]⟩,
     ⟨(blockIndex 305), (blockIndex 309), mark305, mark309, template250, [
       (EN.Certificate.SharedKeys.v43519, maskMove482), (EN.Certificate.SharedKeys.v43573,
       maskMove870)]⟩,
     ⟨(blockIndex 305), (blockIndex 310), mark305, mark310, template250, [
       (EN.Certificate.SharedKeys.v43521, maskMove481), (EN.Certificate.SharedKeys.v43583,
       maskMove869)]⟩,
     ⟨(blockIndex 305), (blockIndex 313), mark305, mark313, template250, [
       (EN.Certificate.SharedKeys.v43522, maskMove482), (EN.Certificate.SharedKeys.v43582,
       maskMove870)]⟩,
     ⟨(blockIndex 305), (blockIndex 316), mark305, mark316, template251, [
       (EN.Certificate.SharedKeys.v43549, maskMove493), (EN.Certificate.SharedKeys.v43602,
       maskMove879)]⟩,
     ⟨(blockIndex 305), (blockIndex 317), mark305, mark317, template251, [
       (EN.Certificate.SharedKeys.v43551, maskMove493), (EN.Certificate.SharedKeys.v43604,
       maskMove876)]⟩] (by checked_rfl)

end Representatives5728

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5760


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 305), (blockIndex 320), mark305, mark320, template251, [
      (EN.Certificate.SharedKeys.v43551, maskMove495), (EN.Certificate.SharedKeys.v43604,
      maskMove879)]⟩,
     ⟨(blockIndex 305), (blockIndex 323), mark305, mark323, template251, [
       (EN.Certificate.SharedKeys.v43550, maskMove495), (EN.Certificate.SharedKeys.v43603,
       maskMove879)]⟩,
     ⟨(blockIndex 305), (blockIndex 324), mark305, mark324, template251, [
       (EN.Certificate.SharedKeys.v43552, maskMove493), (EN.Certificate.SharedKeys.v43606,
       maskMove876)]⟩,
     ⟨(blockIndex 305), (blockIndex 327), mark305, mark327, template252, [
       (EN.Certificate.SharedKeys.v43571, maskMove502), (EN.Certificate.SharedKeys.v43617,
       maskMove886)]⟩,
     ⟨(blockIndex 305), (blockIndex 328), mark305, mark328, template252, [
       (EN.Certificate.SharedKeys.v43574, maskMove502), (EN.Certificate.SharedKeys.v43619,
       maskMove886)]⟩,
     ⟨(blockIndex 305), (blockIndex 331), mark305, mark331, template252, [
       (EN.Certificate.SharedKeys.v43572, maskMove502), (EN.Certificate.SharedKeys.v43614,
       maskMove886)]⟩,
     ⟨(blockIndex 305), (blockIndex 332), mark305, mark332, template252, [
       (EN.Certificate.SharedKeys.v43576, maskMove502), (EN.Certificate.SharedKeys.v43623,
       maskMove886)]⟩,
     ⟨(blockIndex 305), (blockIndex 335), mark305, mark335, template252, [
       (EN.Certificate.SharedKeys.v43575, maskMove502), (EN.Certificate.SharedKeys.v43620,
       maskMove886)]⟩,
     ⟨(blockIndex 305), (blockIndex 336), mark305, mark336, template252, [
       (EN.Certificate.SharedKeys.v43577, maskMove502), (EN.Certificate.SharedKeys.v43622,
       maskMove886)]⟩,
     ⟨(blockIndex 306), (blockIndex 306), mark306, mark306, template250, [
       (EN.Certificate.SharedKeys.v43518, maskMove486), (EN.Certificate.SharedKeys.v43584,
       maskMove869)]⟩,
     ⟨(blockIndex 306), (blockIndex 307), mark306, mark307, template250, [
       (EN.Certificate.SharedKeys.v43519, maskMove486), (EN.Certificate.SharedKeys.v43585,
       maskMove869)]⟩,
     ⟨(blockIndex 306), (blockIndex 309), mark306, mark309, template250, [
       (EN.Certificate.SharedKeys.v43520, maskMove488), (EN.Certificate.SharedKeys.v43574,
       maskMove870)]⟩,
     ⟨(blockIndex 306), (blockIndex 310), mark306, mark310, template250, [
       (EN.Certificate.SharedKeys.v43521, maskMove486), (EN.Certificate.SharedKeys.v43589,
       maskMove869)]⟩,
     ⟨(blockIndex 306), (blockIndex 311), mark306, mark311, template250, [
       (EN.Certificate.SharedKeys.v43522, maskMove486), (EN.Certificate.SharedKeys.v43590,
       maskMove869)]⟩,
     ⟨(blockIndex 306), (blockIndex 313), mark306, mark313, template250, [
       (EN.Certificate.SharedKeys.v43521, maskMove488), (EN.Certificate.SharedKeys.v43587,
       maskMove870)]⟩,
     ⟨(blockIndex 306), (blockIndex 314), mark306, mark314, template250, [
       (EN.Certificate.SharedKeys.v43522, maskMove488), (EN.Certificate.SharedKeys.v43588,
       maskMove870)]⟩,
     ⟨(blockIndex 306), (blockIndex 317), mark306, mark317, template251, [
       (EN.Certificate.SharedKeys.v43559, maskMove493), (EN.Certificate.SharedKeys.v43607,
       maskMove876)]⟩,
     ⟨(blockIndex 306), (blockIndex 318), mark306, mark318, template251, [
       (EN.Certificate.SharedKeys.v43560, maskMove493), (EN.Certificate.SharedKeys.v43608,
       maskMove876)]⟩,
     ⟨(blockIndex 306), (blockIndex 320), mark306, mark320, template251, [
       (EN.Certificate.SharedKeys.v43561, maskMove493), (EN.Certificate.SharedKeys.v43611,
       maskMove879)]⟩,
     ⟨(blockIndex 306), (blockIndex 321), mark306, mark321, template251, [
       (EN.Certificate.SharedKeys.v43562, maskMove493), (EN.Certificate.SharedKeys.v43612,
       maskMove880)]⟩,
     ⟨(blockIndex 306), (blockIndex 323), mark306, mark323, template251, [
       (EN.Certificate.SharedKeys.v43556, maskMove495), (EN.Certificate.SharedKeys.v43606,
       maskMove878)]⟩,
     ⟨(blockIndex 306), (blockIndex 324), mark306, mark324, template251, [
       (EN.Certificate.SharedKeys.v43563, maskMove493), (EN.Certificate.SharedKeys.v43609,
       maskMove876)]⟩,
     ⟨(blockIndex 306), (blockIndex 325), mark306, mark325, template251, [
       (EN.Certificate.SharedKeys.v43564, maskMove493), (EN.Certificate.SharedKeys.v43610,
       maskMove876)]⟩,
     ⟨(blockIndex 306), (blockIndex 327), mark306, mark327, template252, [
       (EN.Certificate.SharedKeys.v43574, maskMove502), (EN.Certificate.SharedKeys.v43619,
       maskMove886)]⟩,
     ⟨(blockIndex 306), (blockIndex 328), mark306, mark328, template252, [
       (EN.Certificate.SharedKeys.v43584, maskMove502), (EN.Certificate.SharedKeys.v43625,
       maskMove886)]⟩,
     ⟨(blockIndex 306), (blockIndex 329), mark306, mark329, template252, [
       (EN.Certificate.SharedKeys.v43585, maskMove502), (EN.Certificate.SharedKeys.v43626,
       maskMove886)]⟩,
     ⟨(blockIndex 306), (blockIndex 331), mark306, mark331, template252, [
       (EN.Certificate.SharedKeys.v43574, maskMove504), (EN.Certificate.SharedKeys.v43615,
       maskMove886)]⟩,
     ⟨(blockIndex 306), (blockIndex 332), mark306, mark332, template252, [
       (EN.Certificate.SharedKeys.v43587, maskMove502), (EN.Certificate.SharedKeys.v43629,
       maskMove886)]⟩,
     ⟨(blockIndex 306), (blockIndex 333), mark306, mark333, template252, [
       (EN.Certificate.SharedKeys.v43588, maskMove502), (EN.Certificate.SharedKeys.v43630,
       maskMove886)]⟩,
     ⟨(blockIndex 306), (blockIndex 335), mark306, mark335, template252, [
       (EN.Certificate.SharedKeys.v43586, maskMove502), (EN.Certificate.SharedKeys.v43622,
       maskMove890)]⟩,
     ⟨(blockIndex 306), (blockIndex 336), mark306, mark336, template252, [
       (EN.Certificate.SharedKeys.v43587, maskMove504), (EN.Certificate.SharedKeys.v43627,
       maskMove886)]⟩,
     ⟨(blockIndex 306), (blockIndex 337), mark306, mark337, template252, [
       (EN.Certificate.SharedKeys.v43588, maskMove504), (EN.Certificate.SharedKeys.v43628,
       maskMove886)]⟩] (by checked_rfl)

end Representatives5760

namespace Representatives5792


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 309), (blockIndex 309), mark309, mark309, template250, [
      (EN.Certificate.SharedKeys.v43519, maskMove485), (EN.Certificate.SharedKeys.v43572,
      maskMove869)]⟩,
     ⟨(blockIndex 309), (blockIndex 310), mark309, mark310, template250, [
       (EN.Certificate.SharedKeys.v43522, maskMove483), (EN.Certificate.SharedKeys.v43578,
       maskMove869)]⟩,
     ⟨(blockIndex 309), (blockIndex 313), mark309, mark313, template250, [
       (EN.Certificate.SharedKeys.v43522, maskMove484), (EN.Certificate.SharedKeys.v43577,
       maskMove869)]⟩,
     ⟨(blockIndex 309), (blockIndex 317), mark309, mark317, template251, [
       (EN.Certificate.SharedKeys.v43554, maskMove493), (EN.Certificate.SharedKeys.v43604,
       maskMove877)]⟩,
     ⟨(blockIndex 309), (blockIndex 323), mark309, mark323, template251, [
       (EN.Certificate.SharedKeys.v43555, maskMove493), (EN.Certificate.SharedKeys.v43605,
       maskMove881)]⟩,
     ⟨(blockIndex 309), (blockIndex 324), mark309, mark324, template251, [
       (EN.Certificate.SharedKeys.v43557, maskMove493), (EN.Certificate.SharedKeys.v43606,
       maskMove877)]⟩,
     ⟨(blockIndex 309), (blockIndex 327), mark309, mark327, template252, [
       (EN.Certificate.SharedKeys.v43573, maskMove502), (EN.Certificate.SharedKeys.v43618,
       maskMove886)]⟩,
     ⟨(blockIndex 309), (blockIndex 328), mark309, mark328, template252, [
       (EN.Certificate.SharedKeys.v43580, maskMove502), (EN.Certificate.SharedKeys.v43619,
       maskMove888)]⟩,
     ⟨(blockIndex 309), (blockIndex 331), mark309, mark331, template252, [
       (EN.Certificate.SharedKeys.v43573, maskMove504), (EN.Certificate.SharedKeys.v43614,
       maskMove888)]⟩,
     ⟨(blockIndex 309), (blockIndex 332), mark309, mark332, template252, [
       (EN.Certificate.SharedKeys.v43582, maskMove502), (EN.Certificate.SharedKeys.v43624,
       maskMove888)]⟩,
     ⟨(blockIndex 309), (blockIndex 335), mark309, mark335, template252, [
       (EN.Certificate.SharedKeys.v43581, maskMove502), (EN.Certificate.SharedKeys.v43621,
       maskMove888)]⟩,
     ⟨(blockIndex 309), (blockIndex 336), mark309, mark336, template252, [
       (EN.Certificate.SharedKeys.v43582, maskMove504), (EN.Certificate.SharedKeys.v43622,
       maskMove888)]⟩,
     ⟨(blockIndex 310), (blockIndex 310), mark310, mark310, template250, [
       (EN.Certificate.SharedKeys.v43523, maskMove486), (EN.Certificate.SharedKeys.v43600,
       maskMove869)]⟩,
     ⟨(blockIndex 310), (blockIndex 311), mark310, mark311, template250, [
       (EN.Certificate.SharedKeys.v43524, maskMove481), (EN.Certificate.SharedKeys.v43601,
       maskMove869)]⟩,
     ⟨(blockIndex 310), (blockIndex 313), mark310, mark313, template250, [
       (EN.Certificate.SharedKeys.v43524, maskMove487), (EN.Certificate.SharedKeys.v43598,
       maskMove870)]⟩,
     ⟨(blockIndex 310), (blockIndex 314), mark310, mark314, template250, [
       (EN.Certificate.SharedKeys.v43525, maskMove487), (EN.Certificate.SharedKeys.v43599,
       maskMove871)]⟩,
     ⟨(blockIndex 310), (blockIndex 317), mark310, mark317, template251, [
       (EN.Certificate.SharedKeys.v43561, maskMove493), (EN.Certificate.SharedKeys.v43611,
       maskMove879)]⟩,
     ⟨(blockIndex 310), (blockIndex 318), mark310, mark318, template251, [
       (EN.Certificate.SharedKeys.v43562, maskMove494), (EN.Certificate.SharedKeys.v43612,
       maskMove879)]⟩,
     ⟨(blockIndex 310), (blockIndex 324), mark310, mark324, template251, [
       (EN.Certificate.SharedKeys.v43565, maskMove495), (EN.Certificate.SharedKeys.v43611,
       maskMove881)]⟩,
     ⟨(blockIndex 310), (blockIndex 325), mark310, mark325, template251, [
       (EN.Certificate.SharedKeys.v43566, maskMove495), (EN.Certificate.SharedKeys.v43612,
       maskMove881)]⟩,
     ⟨(blockIndex 310), (blockIndex 327), mark310, mark327, template252, [
       (EN.Certificate.SharedKeys.v43576, maskMove502), (EN.Certificate.SharedKeys.v43623,
       maskMove886)]⟩,
     ⟨(blockIndex 310), (blockIndex 328), mark310, mark328, template252, [
       (EN.Certificate.SharedKeys.v43587, maskMove502), (EN.Certificate.SharedKeys.v43629,
       maskMove886)]⟩,
     ⟨(blockIndex 310), (blockIndex 329), mark310, mark329, template252, [
       (EN.Certificate.SharedKeys.v43588, maskMove503), (EN.Certificate.SharedKeys.v43630,
       maskMove887)]⟩,
     ⟨(blockIndex 310), (blockIndex 331), mark310, mark331, template252, [
       (EN.Certificate.SharedKeys.v43577, maskMove504), (EN.Certificate.SharedKeys.v43616,
       maskMove886)]⟩,
     ⟨(blockIndex 310), (blockIndex 332), mark310, mark332, template252, [
       (EN.Certificate.SharedKeys.v43594, maskMove502), (EN.Certificate.SharedKeys.v43631,
       maskMove886)]⟩,
     ⟨(blockIndex 310), (blockIndex 333), mark310, mark333, template252, [
       (EN.Certificate.SharedKeys.v43595, maskMove502), (EN.Certificate.SharedKeys.v43632,
       maskMove886)]⟩,
     ⟨(blockIndex 310), (blockIndex 335), mark310, mark335, template252, [
       (EN.Certificate.SharedKeys.v43592, maskMove502), (EN.Certificate.SharedKeys.v43623,
       maskMove890)]⟩,
     ⟨(blockIndex 310), (blockIndex 336), mark310, mark336, template252, [
       (EN.Certificate.SharedKeys.v43596, maskMove502), (EN.Certificate.SharedKeys.v43629,
       maskMove890)]⟩,
     ⟨(blockIndex 310), (blockIndex 337), mark310, mark337, template252, [
       (EN.Certificate.SharedKeys.v43597, maskMove502), (EN.Certificate.SharedKeys.v43630,
       maskMove891)]⟩,
     ⟨(blockIndex 313), (blockIndex 313), mark313, mark313, template250, [
       (EN.Certificate.SharedKeys.v43524, maskMove490), (EN.Certificate.SharedKeys.v43596,
       maskMove869)]⟩,
     ⟨(blockIndex 313), (blockIndex 314), mark313, mark314, template250, [
       (EN.Certificate.SharedKeys.v43525, maskMove489), (EN.Certificate.SharedKeys.v43597,
       maskMove869)]⟩,
     ⟨(blockIndex 313), (blockIndex 324), mark313, mark324, template251, [
       (EN.Certificate.SharedKeys.v43569, maskMove493), (EN.Certificate.SharedKeys.v43611,
       maskMove882)]⟩] (by checked_rfl)

end Representatives5792

end EN.Certificate.ReplayFlagActions.Block334
end

section
namespace EN.Certificate.ReplayFlagActions.Block334

namespace Representatives5824


open EN.Certificate.ReplayGluingRows.Block334

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block334.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block334.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block334.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 313), (blockIndex 325), mark313, mark325, template251, [
      (EN.Certificate.SharedKeys.v43570, maskMove494), (EN.Certificate.SharedKeys.v43612,
      maskMove882)]⟩,
     ⟨(blockIndex 313), (blockIndex 327), mark313, mark327, template252, [
       (EN.Certificate.SharedKeys.v43578, maskMove502), (EN.Certificate.SharedKeys.v43624,
       maskMove886)]⟩,
     ⟨(blockIndex 313), (blockIndex 328), mark313, mark328, template252, [
       (EN.Certificate.SharedKeys.v43589, maskMove502), (EN.Certificate.SharedKeys.v43629,
       maskMove888)]⟩,
     ⟨(blockIndex 313), (blockIndex 329), mark313, mark329, template252, [
       (EN.Certificate.SharedKeys.v43590, maskMove503), (EN.Certificate.SharedKeys.v43630,
       maskMove889)]⟩,
     ⟨(blockIndex 313), (blockIndex 331), mark313, mark331, template252, [
       (EN.Certificate.SharedKeys.v43578, maskMove504), (EN.Certificate.SharedKeys.v43616,
       maskMove888)]⟩,
     ⟨(blockIndex 313), (blockIndex 332), mark313, mark332, template252, [
       (EN.Certificate.SharedKeys.v43598, maskMove502), (EN.Certificate.SharedKeys.v43633,
       maskMove886)]⟩,
     ⟨(blockIndex 313), (blockIndex 333), mark313, mark333, template252, [
       (EN.Certificate.SharedKeys.v43599, maskMove503), (EN.Certificate.SharedKeys.v43634,
       maskMove887)]⟩,
     ⟨(blockIndex 313), (blockIndex 335), mark313, mark335, template252, [
       (EN.Certificate.SharedKeys.v43593, maskMove502), (EN.Certificate.SharedKeys.v43624,
       maskMove890)]⟩,
     ⟨(blockIndex 313), (blockIndex 336), mark313, mark336, template252, [
       (EN.Certificate.SharedKeys.v43598, maskMove504), (EN.Certificate.SharedKeys.v43629,
       maskMove892)]⟩,
     ⟨(blockIndex 313), (blockIndex 337), mark313, mark337, template252, [
       (EN.Certificate.SharedKeys.v43599, maskMove505), (EN.Certificate.SharedKeys.v43630,
       maskMove893)]⟩,
     ⟨(blockIndex 327), (blockIndex 327), mark327, mark327, template253, [
       (EN.Certificate.SharedKeys.v43613, maskMove506), (EN.Certificate.SharedKeys.v43635,
       maskMove894)]⟩,
     ⟨(blockIndex 327), (blockIndex 328), mark327, mark328, template253, [
       (EN.Certificate.SharedKeys.v43615, maskMove506), (EN.Certificate.SharedKeys.v43637,
       maskMove894)]⟩,
     ⟨(blockIndex 327), (blockIndex 331), mark327, mark331, template253, [
       (EN.Certificate.SharedKeys.v43614, maskMove507), (EN.Certificate.SharedKeys.v43636,
       maskMove895)]⟩,
     ⟨(blockIndex 327), (blockIndex 336), mark327, mark336, template253, [
       (EN.Certificate.SharedKeys.v43616, maskMove507), (EN.Certificate.SharedKeys.v43639,
       maskMove895)]⟩,
     ⟨(blockIndex 328), (blockIndex 328), mark328, mark328, template253, [
       (EN.Certificate.SharedKeys.v43625, maskMove506), (EN.Certificate.SharedKeys.v43640,
       maskMove894)]⟩,
     ⟨(blockIndex 328), (blockIndex 329), mark328, mark329, template253, [
       (EN.Certificate.SharedKeys.v43626, maskMove506), (EN.Certificate.SharedKeys.v43641,
       maskMove894)]⟩,
     ⟨(blockIndex 328), (blockIndex 331), mark328, mark331, template253, [
       (EN.Certificate.SharedKeys.v43619, maskMove507), (EN.Certificate.SharedKeys.v43637,
       maskMove897)]⟩,
     ⟨(blockIndex 328), (blockIndex 332), mark328, mark332, template253, [
       (EN.Certificate.SharedKeys.v43627, maskMove506), (EN.Certificate.SharedKeys.v43642,
       maskMove894)]⟩,
     ⟨(blockIndex 328), (blockIndex 333), mark328, mark333, template253, [
       (EN.Certificate.SharedKeys.v43628, maskMove506), (EN.Certificate.SharedKeys.v43643,
       maskMove894)]⟩,
     ⟨(blockIndex 328), (blockIndex 335), mark328, mark335, template253, [
       (EN.Certificate.SharedKeys.v43622, maskMove508), (EN.Certificate.SharedKeys.v43639,
       maskMove900)]⟩,
     ⟨(blockIndex 328), (blockIndex 336), mark328, mark336, template253, [
       (EN.Certificate.SharedKeys.v43629, maskMove507), (EN.Certificate.SharedKeys.v43642,
       maskMove897)]⟩,
     ⟨(blockIndex 328), (blockIndex 337), mark328, mark337, template253, [
       (EN.Certificate.SharedKeys.v43630, maskMove507), (EN.Certificate.SharedKeys.v43643,
       maskMove897)]⟩,
     ⟨(blockIndex 331), (blockIndex 331), mark331, mark331, template253, [
       (EN.Certificate.SharedKeys.v43618, maskMove506), (EN.Certificate.SharedKeys.v43636,
       maskMove899)]⟩,
     ⟨(blockIndex 331), (blockIndex 335), mark331, mark335, template253, [
       (EN.Certificate.SharedKeys.v43621, maskMove506), (EN.Certificate.SharedKeys.v43638,
       maskMove896)]⟩,
     ⟨(blockIndex 331), (blockIndex 336), mark331, mark336, template253, [
       (EN.Certificate.SharedKeys.v43624, maskMove506), (EN.Certificate.SharedKeys.v43639,
       maskMove898)]⟩,
     ⟨(blockIndex 336), (blockIndex 336), mark336, mark336, template253, [
       (EN.Certificate.SharedKeys.v43633, maskMove506), (EN.Certificate.SharedKeys.v43642,
       maskMove901)]⟩,
     ⟨(blockIndex 336), (blockIndex 337), mark336, mark337, template253, [
       (EN.Certificate.SharedKeys.v43634, maskMove506), (EN.Certificate.SharedKeys.v43643,
       maskMove901)]⟩] (by checked_rfl)

end Representatives5824

end EN.Certificate.ReplayFlagActions.Block334
end
end
end
end
