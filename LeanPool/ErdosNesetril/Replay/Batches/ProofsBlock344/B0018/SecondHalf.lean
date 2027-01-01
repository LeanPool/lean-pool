/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock344.B0018.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block344
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14336


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 261), ByShape.mark74, ByShape.mark261, ByShape.template169, [
      (EN.Certificate.SharedKeys.v41342,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
      (EN.Certificate.SharedKeys.v42436,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 74), (blockIndex 262), ByShape.mark74, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 74), (blockIndex 263), ByShape.mark74, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 74), (blockIndex 264), ByShape.mark74, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 74), (blockIndex 265), ByShape.mark74, ByShape.mark265, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 74), (blockIndex 266), ByShape.mark74, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 74), (blockIndex 267), ByShape.mark74, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 74), (blockIndex 268), ByShape.mark74, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 74), (blockIndex 269), ByShape.mark74, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 74), (blockIndex 270), ByShape.mark74, ByShape.mark270, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 74), (blockIndex 271), ByShape.mark74, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 74), (blockIndex 272), ByShape.mark74, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 74), (blockIndex 273), ByShape.mark74, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 74), (blockIndex 274), ByShape.mark74, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 74), (blockIndex 275), ByShape.mark74, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 74), (blockIndex 276), ByShape.mark74, ByShape.mark276, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 74), (blockIndex 277), ByShape.mark74, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 74), (blockIndex 278), ByShape.mark74, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 74), (blockIndex 279), ByShape.mark74, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 74), (blockIndex 280), ByShape.mark74, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 74), (blockIndex 281), ByShape.mark74, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 282), ByShape.mark74, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 283), ByShape.mark74, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 284), ByShape.mark74, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 285), ByShape.mark74, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 286), ByShape.mark74, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 287), ByShape.mark74, ByShape.mark287, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 288), ByShape.mark74, ByShape.mark288, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 289), ByShape.mark74, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 290), ByShape.mark74, ByShape.mark290, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 74), (blockIndex 291), ByShape.mark74, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 292), ByShape.mark74, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14336
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14368


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 293), ByShape.mark74, ByShape.mark293, ByShape.template173, [
      (EN.Certificate.SharedKeys.v42005,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
      (EN.Certificate.SharedKeys.v42767,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 294), ByShape.mark74, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 295), ByShape.mark74, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 296), ByShape.mark74, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 297), ByShape.mark74, ByShape.mark297, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 298), ByShape.mark74, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 299), ByShape.mark74, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 300), ByShape.mark74, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 74), (blockIndex 301), ByShape.mark74, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), ByShape.mark75, ByShape.mark75, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 75), (blockIndex 76), ByShape.mark75, ByShape.mark76, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), ByShape.mark75, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 75), (blockIndex 78), ByShape.mark75, ByShape.mark78, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 79), ByShape.mark75, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 75), (blockIndex 80), ByShape.mark75, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 81), ByShape.mark75, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 75), (blockIndex 82), ByShape.mark75, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 83), ByShape.mark75, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 75), (blockIndex 84), ByShape.mark75, ByShape.mark84, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 85), ByShape.mark75, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 75), (blockIndex 86), ByShape.mark75, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 87), ByShape.mark75, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 75), (blockIndex 88), ByShape.mark75, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 89), ByShape.mark75, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 75), (blockIndex 90), ByShape.mark75, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 75), (blockIndex 91), ByShape.mark75, ByShape.mark91, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 75), (blockIndex 92), ByShape.mark75, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 75), (blockIndex 93), ByShape.mark75, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 75), (blockIndex 94), ByShape.mark75, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 75), (blockIndex 95), ByShape.mark75, ByShape.mark95, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 75), (blockIndex 96), ByShape.mark75, ByShape.mark96, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 75), (blockIndex 97), ByShape.mark75, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14368
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1440


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 229), ByShape.mark7, ByShape.mark229, ByShape.template185, [
      (EN.Certificate.SharedKeys.v25653,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
      (EN.Certificate.SharedKeys.v29706,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 230), ByShape.mark7, ByShape.mark230, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 231), ByShape.mark7, ByShape.mark231, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 232), ByShape.mark7, ByShape.mark232, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 233), ByShape.mark7, ByShape.mark233, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 7), (blockIndex 234), ByShape.mark7, ByShape.mark234, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 235), ByShape.mark7, ByShape.mark235, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 236), ByShape.mark7, ByShape.mark236, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 237), ByShape.mark7, ByShape.mark237, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 238), ByShape.mark7, ByShape.mark238, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 239), ByShape.mark7, ByShape.mark239, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 240), ByShape.mark7, ByShape.mark240, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 241), ByShape.mark7, ByShape.mark241, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 242), ByShape.mark7, ByShape.mark242, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 7), (blockIndex 243), ByShape.mark7, ByShape.mark243, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29904,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 244), ByShape.mark7, ByShape.mark244, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29905,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 245), ByShape.mark7, ByShape.mark245, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29906,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 246), ByShape.mark7, ByShape.mark246, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 247), ByShape.mark7, ByShape.mark247, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 248), ByShape.mark7, ByShape.mark248, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29908,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 249), ByShape.mark7, ByShape.mark249, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 250), ByShape.mark7, ByShape.mark250, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29909,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 251), ByShape.mark7, ByShape.mark251, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29910,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 7), (blockIndex 252), ByShape.mark7, ByShape.mark252, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 253), ByShape.mark7, ByShape.mark253, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 254), ByShape.mark7, ByShape.mark254, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 255), ByShape.mark7, ByShape.mark255, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 256), ByShape.mark7, ByShape.mark256, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 257), ByShape.mark7, ByShape.mark257, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 258), ByShape.mark7, ByShape.mark258, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 259), ByShape.mark7, ByShape.mark259, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 260), ByShape.mark7, ByShape.mark260, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1440
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14400


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 98), ByShape.mark75, ByShape.mark98, ByShape.template147, [
      (EN.Certificate.SharedKeys.v28642,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
      (EN.Certificate.SharedKeys.v37372,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 75), (blockIndex 99), ByShape.mark75, ByShape.mark99, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 75), (blockIndex 100), ByShape.mark75, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 75), (blockIndex 101), ByShape.mark75, ByShape.mark101, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 75), (blockIndex 102), ByShape.mark75, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 75), (blockIndex 103), ByShape.mark75, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 75), (blockIndex 104), ByShape.mark75, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 75), (blockIndex 105), ByShape.mark75, ByShape.mark105, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 75), (blockIndex 106), ByShape.mark75, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 75), (blockIndex 107), ByShape.mark75, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 75), (blockIndex 108), ByShape.mark75, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 75), (blockIndex 109), ByShape.mark75, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 75), (blockIndex 110), ByShape.mark75, ByShape.mark110, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 75), (blockIndex 111), ByShape.mark75, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 75), (blockIndex 112), ByShape.mark75, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 75), (blockIndex 113), ByShape.mark75, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 75), (blockIndex 114), ByShape.mark75, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 75), (blockIndex 115), ByShape.mark75, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 75), (blockIndex 116), ByShape.mark75, ByShape.mark116, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 75), (blockIndex 117), ByShape.mark75, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 75), (blockIndex 118), ByShape.mark75, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 75), (blockIndex 119), ByShape.mark75, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 75), (blockIndex 120), ByShape.mark75, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 75), (blockIndex 121), ByShape.mark75, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 75), (blockIndex 122), ByShape.mark75, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 75), (blockIndex 123), ByShape.mark75, ByShape.mark123, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 75), (blockIndex 124), ByShape.mark75, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32905,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 125), ByShape.mark75, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 126), ByShape.mark75, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 127), ByShape.mark75, ByShape.mark127, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 128), ByShape.mark75, ByShape.mark128, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 129), ByShape.mark75, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14400
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14432


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 130), ByShape.mark75, ByShape.mark130, ByShape.template151, [
      (EN.Certificate.SharedKeys.v32944,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
      (EN.Certificate.SharedKeys.v39581,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 131), ByShape.mark75, ByShape.mark131, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 132), ByShape.mark75, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 75), (blockIndex 133), ByShape.mark75, ByShape.mark133, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 75), (blockIndex 134), ByShape.mark75, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 75), (blockIndex 135), ByShape.mark75, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 75), (blockIndex 136), ByShape.mark75, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), ByShape.mark75, ByShape.mark137, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 75), (blockIndex 138), ByShape.mark75, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 139), ByShape.mark75, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), ByShape.mark75, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), ByShape.mark75, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), ByShape.mark75, ByShape.mark142, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), ByShape.mark75, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), ByShape.mark75, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), ByShape.mark75, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), ByShape.mark75, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), ByShape.mark75, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), ByShape.mark75, ByShape.mark148, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), ByShape.mark75, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), ByShape.mark75, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), ByShape.mark75, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 75), (blockIndex 152), ByShape.mark75, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), ByShape.mark75, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), ByShape.mark75, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), ByShape.mark75, ByShape.mark155, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), ByShape.mark75, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), ByShape.mark75, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 75), (blockIndex 158), ByShape.mark75, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 159), ByShape.mark75, ByShape.mark159, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 75), (blockIndex 160), ByShape.mark75, ByShape.mark160, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 161), ByShape.mark75, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14432
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14464


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 162), ByShape.mark75, ByShape.mark162, ByShape.template154, [
      (EN.Certificate.SharedKeys.v10678,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 163), ByShape.mark75, ByShape.mark163, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 75), (blockIndex 164), ByShape.mark75, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 75), (blockIndex 165), ByShape.mark75, ByShape.mark165, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 75), (blockIndex 166), ByShape.mark75, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 75), (blockIndex 167), ByShape.mark75, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 75), (blockIndex 168), ByShape.mark75, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 75), (blockIndex 169), ByShape.mark75, ByShape.mark169, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 75), (blockIndex 170), ByShape.mark75, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 75), (blockIndex 171), ByShape.mark75, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 75), (blockIndex 172), ByShape.mark75, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 75), (blockIndex 173), ByShape.mark75, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 174), ByShape.mark75, ByShape.mark174, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 175), ByShape.mark75, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 176), ByShape.mark75, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 177), ByShape.mark75, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 178), ByShape.mark75, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 179), ByShape.mark75, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), ByShape.mark75, ByShape.mark180, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 75), (blockIndex 181), ByShape.mark75, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 182), ByShape.mark75, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 183), ByShape.mark75, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 184), ByShape.mark75, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), ByShape.mark75, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 186), ByShape.mark75, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), ByShape.mark75, ByShape.mark187, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 188), ByShape.mark75, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 189), ByShape.mark75, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 75), (blockIndex 190), ByShape.mark75, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 75), (blockIndex 191), ByShape.mark75, ByShape.mark191, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 75), (blockIndex 192), ByShape.mark75, ByShape.mark192, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 75), (blockIndex 193), ByShape.mark75, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14464
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14496


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 194), ByShape.mark75, ByShape.mark194, ByShape.template159, [
      (EN.Certificate.SharedKeys.v29409,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v37639,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 75), (blockIndex 195), ByShape.mark75, ByShape.mark195, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 75), (blockIndex 196), ByShape.mark75, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 75), (blockIndex 197), ByShape.mark75, ByShape.mark197, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 75), (blockIndex 198), ByShape.mark75, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 75), (blockIndex 199), ByShape.mark75, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 75), (blockIndex 200), ByShape.mark75, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 75), (blockIndex 201), ByShape.mark75, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 75), (blockIndex 202), ByShape.mark75, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 75), (blockIndex 203), ByShape.mark75, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 75), (blockIndex 204), ByShape.mark75, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 75), (blockIndex 205), ByShape.mark75, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), ByShape.mark75, ByShape.mark206, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), ByShape.mark75, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), ByShape.mark75, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 209), ByShape.mark75, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), ByShape.mark75, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), ByShape.mark75, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), ByShape.mark75, ByShape.mark212, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), ByShape.mark75, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 214), ByShape.mark75, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 215), ByShape.mark75, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 75), (blockIndex 216), ByShape.mark75, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), ByShape.mark75, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), ByShape.mark75, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), ByShape.mark75, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), ByShape.mark75, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), ByShape.mark75, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), ByShape.mark75, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), ByShape.mark75, ByShape.mark223, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), ByShape.mark75, ByShape.mark224, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), ByShape.mark75, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14496
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14528


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 226), ByShape.mark75, ByShape.mark226, ByShape.template166, [
      (EN.Certificate.SharedKeys.v39175,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
      (EN.Certificate.SharedKeys.v42097,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 75), (blockIndex 227), ByShape.mark75, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 75), (blockIndex 228), ByShape.mark75, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 75), (blockIndex 229), ByShape.mark75, ByShape.mark229, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 75), (blockIndex 230), ByShape.mark75, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 75), (blockIndex 231), ByShape.mark75, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 75), (blockIndex 232), ByShape.mark75, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 75), (blockIndex 233), ByShape.mark75, ByShape.mark233, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 75), (blockIndex 234), ByShape.mark75, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 235), ByShape.mark75, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 236), ByShape.mark75, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 237), ByShape.mark75, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 238), ByShape.mark75, ByShape.mark238, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 239), ByShape.mark75, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 240), ByShape.mark75, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 241), ByShape.mark75, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 242), ByShape.mark75, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 243), ByShape.mark75, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 75), (blockIndex 244), ByShape.mark75, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 75), (blockIndex 245), ByShape.mark75, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 75), (blockIndex 246), ByShape.mark75, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 75), (blockIndex 247), ByShape.mark75, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 75), (blockIndex 248), ByShape.mark75, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 75), (blockIndex 249), ByShape.mark75, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 75), (blockIndex 250), ByShape.mark75, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 75), (blockIndex 251), ByShape.mark75, ByShape.mark251, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 75), (blockIndex 252), ByShape.mark75, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 75), (blockIndex 253), ByShape.mark75, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 75), (blockIndex 254), ByShape.mark75, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 75), (blockIndex 255), ByShape.mark75, ByShape.mark255, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 75), (blockIndex 256), ByShape.mark75, ByShape.mark256, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 75), (blockIndex 257), ByShape.mark75, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14528
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14560


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 258), ByShape.mark75, ByShape.mark258, ByShape.template169, [
      (EN.Certificate.SharedKeys.v41321,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
      (EN.Certificate.SharedKeys.v42408,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 75), (blockIndex 259), ByShape.mark75, ByShape.mark259, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 75), (blockIndex 260), ByShape.mark75, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 75), (blockIndex 261), ByShape.mark75, ByShape.mark261, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 75), (blockIndex 262), ByShape.mark75, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 75), (blockIndex 263), ByShape.mark75, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 75), (blockIndex 264), ByShape.mark75, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 75), (blockIndex 265), ByShape.mark75, ByShape.mark265, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 75), (blockIndex 266), ByShape.mark75, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 75), (blockIndex 267), ByShape.mark75, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 75), (blockIndex 268), ByShape.mark75, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 75), (blockIndex 269), ByShape.mark75, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 75), (blockIndex 270), ByShape.mark75, ByShape.mark270, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 75), (blockIndex 271), ByShape.mark75, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 75), (blockIndex 272), ByShape.mark75, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 75), (blockIndex 273), ByShape.mark75, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 75), (blockIndex 274), ByShape.mark75, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 75), (blockIndex 275), ByShape.mark75, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 75), (blockIndex 276), ByShape.mark75, ByShape.mark276, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 75), (blockIndex 277), ByShape.mark75, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 75), (blockIndex 278), ByShape.mark75, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 75), (blockIndex 279), ByShape.mark75, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 75), (blockIndex 280), ByShape.mark75, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 75), (blockIndex 281), ByShape.mark75, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 282), ByShape.mark75, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 283), ByShape.mark75, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 284), ByShape.mark75, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 285), ByShape.mark75, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 286), ByShape.mark75, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 287), ByShape.mark75, ByShape.mark287, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 288), ByShape.mark75, ByShape.mark288, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 289), ByShape.mark75, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14560
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14592


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 290), ByShape.mark75, ByShape.mark290, ByShape.template172, [
      (EN.Certificate.SharedKeys.v41963,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
      (EN.Certificate.SharedKeys.v42616,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 75), (blockIndex 291), ByShape.mark75, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 292), ByShape.mark75, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 293), ByShape.mark75, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 294), ByShape.mark75, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 295), ByShape.mark75, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 296), ByShape.mark75, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 297), ByShape.mark75, ByShape.mark297, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 298), ByShape.mark75, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 299), ByShape.mark75, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 300), ByShape.mark75, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 75), (blockIndex 301), ByShape.mark75, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 76), ByShape.mark76, ByShape.mark76, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 76), (blockIndex 77), ByShape.mark76, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 76), (blockIndex 78), ByShape.mark76, ByShape.mark78, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 79), ByShape.mark76, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 76), (blockIndex 80), ByShape.mark76, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 81), ByShape.mark76, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 76), (blockIndex 82), ByShape.mark76, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 83), ByShape.mark76, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 76), (blockIndex 84), ByShape.mark76, ByShape.mark84, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 85), ByShape.mark76, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 76), (blockIndex 86), ByShape.mark76, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 87), ByShape.mark76, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 76), (blockIndex 88), ByShape.mark76, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 89), ByShape.mark76, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 76), (blockIndex 90), ByShape.mark76, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 76), (blockIndex 91), ByShape.mark76, ByShape.mark91, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 76), (blockIndex 92), ByShape.mark76, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 76), (blockIndex 93), ByShape.mark76, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 76), (blockIndex 94), ByShape.mark76, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 76), (blockIndex 95), ByShape.mark76, ByShape.mark95, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14592
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14624


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 96), ByShape.mark76, ByShape.mark96, ByShape.template147, [
      (EN.Certificate.SharedKeys.v28645,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
      (EN.Certificate.SharedKeys.v37382,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 76), (blockIndex 97), ByShape.mark76, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 76), (blockIndex 98), ByShape.mark76, ByShape.mark98, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 76), (blockIndex 99), ByShape.mark76, ByShape.mark99, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 76), (blockIndex 100), ByShape.mark76, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 76), (blockIndex 101), ByShape.mark76, ByShape.mark101, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 76), (blockIndex 102), ByShape.mark76, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 76), (blockIndex 103), ByShape.mark76, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 76), (blockIndex 104), ByShape.mark76, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 76), (blockIndex 105), ByShape.mark76, ByShape.mark105, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 76), (blockIndex 106), ByShape.mark76, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 76), (blockIndex 107), ByShape.mark76, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 108), ByShape.mark76, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 109), ByShape.mark76, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 110), ByShape.mark76, ByShape.mark110, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 111), ByShape.mark76, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 76), (blockIndex 112), ByShape.mark76, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 76), (blockIndex 113), ByShape.mark76, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 76), (blockIndex 114), ByShape.mark76, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 115), ByShape.mark76, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 76), (blockIndex 116), ByShape.mark76, ByShape.mark116, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 76), (blockIndex 117), ByShape.mark76, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 76), (blockIndex 118), ByShape.mark76, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 76), (blockIndex 119), ByShape.mark76, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 76), (blockIndex 120), ByShape.mark76, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 76), (blockIndex 121), ByShape.mark76, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 76), (blockIndex 122), ByShape.mark76, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 76), (blockIndex 123), ByShape.mark76, ByShape.mark123, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 76), (blockIndex 124), ByShape.mark76, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 125), ByShape.mark76, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 126), ByShape.mark76, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 127), ByShape.mark76, ByShape.mark127, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14624
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14656


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 128), ByShape.mark76, ByShape.mark128, ByShape.template151, [
      (EN.Certificate.SharedKeys.v32939,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
      (EN.Certificate.SharedKeys.v39574,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 129), ByShape.mark76, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 130), ByShape.mark76, ByShape.mark130, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 131), ByShape.mark76, ByShape.mark131, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 132), ByShape.mark76, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 76), (blockIndex 133), ByShape.mark76, ByShape.mark133, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 76), (blockIndex 134), ByShape.mark76, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 76), (blockIndex 135), ByShape.mark76, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 76), (blockIndex 136), ByShape.mark76, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 76), (blockIndex 137), ByShape.mark76, ByShape.mark137, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 76), (blockIndex 138), ByShape.mark76, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 139), ByShape.mark76, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v40002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 76), (blockIndex 140), ByShape.mark76, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 76), (blockIndex 141), ByShape.mark76, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v40003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 76), (blockIndex 142), ByShape.mark76, ByShape.mark142, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 143), ByShape.mark76, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 144), ByShape.mark76, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 145), ByShape.mark76, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 146), ByShape.mark76, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 147), ByShape.mark76, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 148), ByShape.mark76, ByShape.mark148, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 149), ByShape.mark76, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 150), ByShape.mark76, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 151), ByShape.mark76, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 76), (blockIndex 152), ByShape.mark76, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 153), ByShape.mark76, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 76), (blockIndex 154), ByShape.mark76, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 155), ByShape.mark76, ByShape.mark155, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 76), (blockIndex 156), ByShape.mark76, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 157), ByShape.mark76, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 76), (blockIndex 158), ByShape.mark76, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 159), ByShape.mark76, ByShape.mark159, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14656
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0024 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14688


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 160), ByShape.mark76, ByShape.mark160, ByShape.template154, [
      (EN.Certificate.SharedKeys.v10699,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 161), ByShape.mark76, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 76), (blockIndex 162), ByShape.mark76, ByShape.mark162, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 76), (blockIndex 163), ByShape.mark76, ByShape.mark163, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 76), (blockIndex 164), ByShape.mark76, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 76), (blockIndex 165), ByShape.mark76, ByShape.mark165, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 76), (blockIndex 166), ByShape.mark76, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 76), (blockIndex 167), ByShape.mark76, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 76), (blockIndex 168), ByShape.mark76, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 76), (blockIndex 169), ByShape.mark76, ByShape.mark169, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 76), (blockIndex 170), ByShape.mark76, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 76), (blockIndex 171), ByShape.mark76, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 76), (blockIndex 172), ByShape.mark76, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 76), (blockIndex 173), ByShape.mark76, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 174), ByShape.mark76, ByShape.mark174, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 175), ByShape.mark76, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 176), ByShape.mark76, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 177), ByShape.mark76, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 178), ByShape.mark76, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 179), ByShape.mark76, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 180), ByShape.mark76, ByShape.mark180, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 76), (blockIndex 181), ByShape.mark76, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 182), ByShape.mark76, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 183), ByShape.mark76, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 184), ByShape.mark76, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 185), ByShape.mark76, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 186), ByShape.mark76, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 187), ByShape.mark76, ByShape.mark187, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 188), ByShape.mark76, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 189), ByShape.mark76, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 76), (blockIndex 190), ByShape.mark76, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 76), (blockIndex 191), ByShape.mark76, ByShape.mark191, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14688
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1472


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 261), ByShape.mark7, ByShape.mark261, ByShape.template188, [
      (EN.Certificate.SharedKeys.v26225,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
      (EN.Certificate.SharedKeys.v29956,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 7), (blockIndex 262), ByShape.mark7, ByShape.mark262, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 263), ByShape.mark7, ByShape.mark263, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 264), ByShape.mark7, ByShape.mark264, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 265), ByShape.mark7, ByShape.mark265, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 266), ByShape.mark7, ByShape.mark266, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 267), ByShape.mark7, ByShape.mark267, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 268), ByShape.mark7, ByShape.mark268, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 269), ByShape.mark7, ByShape.mark269, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 270), ByShape.mark7, ByShape.mark270, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 7), (blockIndex 271), ByShape.mark7, ByShape.mark271, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 272), ByShape.mark7, ByShape.mark272, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 273), ByShape.mark7, ByShape.mark273, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 274), ByShape.mark7, ByShape.mark274, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 275), ByShape.mark7, ByShape.mark275, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 276), ByShape.mark7, ByShape.mark276, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 277), ByShape.mark7, ByShape.mark277, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 278), ByShape.mark7, ByShape.mark278, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 279), ByShape.mark7, ByShape.mark279, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 280), ByShape.mark7, ByShape.mark280, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 7), (blockIndex 281), ByShape.mark7, ByShape.mark281, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 282), ByShape.mark7, ByShape.mark282, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 283), ByShape.mark7, ByShape.mark283, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 284), ByShape.mark7, ByShape.mark284, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 285), ByShape.mark7, ByShape.mark285, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 286), ByShape.mark7, ByShape.mark286, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 287), ByShape.mark7, ByShape.mark287, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 288), ByShape.mark7, ByShape.mark288, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 289), ByShape.mark7, ByShape.mark289, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 290), ByShape.mark7, ByShape.mark290, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 7), (blockIndex 291), ByShape.mark7, ByShape.mark291, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 292), ByShape.mark7, ByShape.mark292, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1472
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14720


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 192), ByShape.mark76, ByShape.mark192, ByShape.template159, [
      (EN.Certificate.SharedKeys.v29378,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v37627,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 76), (blockIndex 193), ByShape.mark76, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 76), (blockIndex 194), ByShape.mark76, ByShape.mark194, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 76), (blockIndex 195), ByShape.mark76, ByShape.mark195, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 76), (blockIndex 196), ByShape.mark76, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 76), (blockIndex 197), ByShape.mark76, ByShape.mark197, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 76), (blockIndex 198), ByShape.mark76, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 76), (blockIndex 199), ByShape.mark76, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 76), (blockIndex 200), ByShape.mark76, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 76), (blockIndex 201), ByShape.mark76, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 76), (blockIndex 202), ByShape.mark76, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 76), (blockIndex 203), ByShape.mark76, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 76), (blockIndex 204), ByShape.mark76, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 76), (blockIndex 205), ByShape.mark76, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 76), (blockIndex 206), ByShape.mark76, ByShape.mark206, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 76), (blockIndex 207), ByShape.mark76, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 208), ByShape.mark76, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 209), ByShape.mark76, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 210), ByShape.mark76, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 211), ByShape.mark76, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 212), ByShape.mark76, ByShape.mark212, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 213), ByShape.mark76, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 214), ByShape.mark76, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 215), ByShape.mark76, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 76), (blockIndex 216), ByShape.mark76, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 76), (blockIndex 217), ByShape.mark76, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 76), (blockIndex 218), ByShape.mark76, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 76), (blockIndex 219), ByShape.mark76, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 76), (blockIndex 220), ByShape.mark76, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 76), (blockIndex 221), ByShape.mark76, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 76), (blockIndex 222), ByShape.mark76, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 76), (blockIndex 223), ByShape.mark76, ByShape.mark223, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14720
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14752


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 224), ByShape.mark76, ByShape.mark224, ByShape.template165, [
      (EN.Certificate.SharedKeys.v34260,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
      (EN.Certificate.SharedKeys.v40241,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 76), (blockIndex 225), ByShape.mark76, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 76), (blockIndex 226), ByShape.mark76, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 76), (blockIndex 227), ByShape.mark76, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 76), (blockIndex 228), ByShape.mark76, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 76), (blockIndex 229), ByShape.mark76, ByShape.mark229, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 76), (blockIndex 230), ByShape.mark76, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 76), (blockIndex 231), ByShape.mark76, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 76), (blockIndex 232), ByShape.mark76, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 76), (blockIndex 233), ByShape.mark76, ByShape.mark233, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 76), (blockIndex 234), ByShape.mark76, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 235), ByShape.mark76, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 236), ByShape.mark76, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 237), ByShape.mark76, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 238), ByShape.mark76, ByShape.mark238, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 239), ByShape.mark76, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 240), ByShape.mark76, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 241), ByShape.mark76, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 242), ByShape.mark76, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 243), ByShape.mark76, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 76), (blockIndex 244), ByShape.mark76, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 76), (blockIndex 245), ByShape.mark76, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 76), (blockIndex 246), ByShape.mark76, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 76), (blockIndex 247), ByShape.mark76, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 76), (blockIndex 248), ByShape.mark76, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 76), (blockIndex 249), ByShape.mark76, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 76), (blockIndex 250), ByShape.mark76, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 76), (blockIndex 251), ByShape.mark76, ByShape.mark251, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 76), (blockIndex 252), ByShape.mark76, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 253), ByShape.mark76, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 254), ByShape.mark76, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 255), ByShape.mark76, ByShape.mark255, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14752
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14784


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 256), ByShape.mark76, ByShape.mark256, ByShape.template169, [
      (EN.Certificate.SharedKeys.v41332,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
      (EN.Certificate.SharedKeys.v42443,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 257), ByShape.mark76, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 258), ByShape.mark76, ByShape.mark258, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 76), (blockIndex 259), ByShape.mark76, ByShape.mark259, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 76), (blockIndex 260), ByShape.mark76, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 76), (blockIndex 261), ByShape.mark76, ByShape.mark261, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 76), (blockIndex 262), ByShape.mark76, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 76), (blockIndex 263), ByShape.mark76, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 76), (blockIndex 264), ByShape.mark76, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 76), (blockIndex 265), ByShape.mark76, ByShape.mark265, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 76), (blockIndex 266), ByShape.mark76, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 76), (blockIndex 267), ByShape.mark76, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 76), (blockIndex 268), ByShape.mark76, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 76), (blockIndex 269), ByShape.mark76, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 76), (blockIndex 270), ByShape.mark76, ByShape.mark270, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 76), (blockIndex 271), ByShape.mark76, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 76), (blockIndex 272), ByShape.mark76, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 76), (blockIndex 273), ByShape.mark76, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 76), (blockIndex 274), ByShape.mark76, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 76), (blockIndex 275), ByShape.mark76, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 76), (blockIndex 276), ByShape.mark76, ByShape.mark276, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 76), (blockIndex 277), ByShape.mark76, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 76), (blockIndex 278), ByShape.mark76, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 76), (blockIndex 279), ByShape.mark76, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 76), (blockIndex 280), ByShape.mark76, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 76), (blockIndex 281), ByShape.mark76, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 282), ByShape.mark76, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 283), ByShape.mark76, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 284), ByShape.mark76, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 285), ByShape.mark76, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 286), ByShape.mark76, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 287), ByShape.mark76, ByShape.mark287, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14784
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14816


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 288), ByShape.mark76, ByShape.mark288, ByShape.template172, [
      (EN.Certificate.SharedKeys.v41967,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
      (EN.Certificate.SharedKeys.v42586,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 289), ByShape.mark76, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 290), ByShape.mark76, ByShape.mark290, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 76), (blockIndex 291), ByShape.mark76, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 292), ByShape.mark76, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 293), ByShape.mark76, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 294), ByShape.mark76, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 295), ByShape.mark76, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 296), ByShape.mark76, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 297), ByShape.mark76, ByShape.mark297, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 298), ByShape.mark76, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 299), ByShape.mark76, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 300), ByShape.mark76, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 76), (blockIndex 301), ByShape.mark76, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 77), ByShape.mark77, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 77), (blockIndex 78), ByShape.mark77, ByShape.mark78, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 79), ByShape.mark77, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 77), (blockIndex 80), ByShape.mark77, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 81), ByShape.mark77, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 77), (blockIndex 82), ByShape.mark77, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 83), ByShape.mark77, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 77), (blockIndex 84), ByShape.mark77, ByShape.mark84, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 85), ByShape.mark77, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 77), (blockIndex 86), ByShape.mark77, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 87), ByShape.mark77, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 77), (blockIndex 88), ByShape.mark77, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 89), ByShape.mark77, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 77), (blockIndex 90), ByShape.mark77, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 77), (blockIndex 91), ByShape.mark77, ByShape.mark91, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 77), (blockIndex 92), ByShape.mark77, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 77), (blockIndex 93), ByShape.mark77, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 77), (blockIndex 94), ByShape.mark77, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14816
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14848


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 95), ByShape.mark77, ByShape.mark95, ByShape.template147, [
      (EN.Certificate.SharedKeys.v28638,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
      (EN.Certificate.SharedKeys.v37375,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 77), (blockIndex 96), ByShape.mark77, ByShape.mark96, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 77), (blockIndex 97), ByShape.mark77, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 77), (blockIndex 98), ByShape.mark77, ByShape.mark98, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 77), (blockIndex 99), ByShape.mark77, ByShape.mark99, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 77), (blockIndex 100), ByShape.mark77, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 77), (blockIndex 101), ByShape.mark77, ByShape.mark101, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 77), (blockIndex 102), ByShape.mark77, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 77), (blockIndex 103), ByShape.mark77, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 77), (blockIndex 104), ByShape.mark77, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 77), (blockIndex 105), ByShape.mark77, ByShape.mark105, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 77), (blockIndex 106), ByShape.mark77, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 77), (blockIndex 107), ByShape.mark77, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 77), (blockIndex 108), ByShape.mark77, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 109), ByShape.mark77, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 110), ByShape.mark77, ByShape.mark110, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 111), ByShape.mark77, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 77), (blockIndex 112), ByShape.mark77, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 77), (blockIndex 113), ByShape.mark77, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 77), (blockIndex 114), ByShape.mark77, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 77), (blockIndex 115), ByShape.mark77, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 77), (blockIndex 116), ByShape.mark77, ByShape.mark116, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 77), (blockIndex 117), ByShape.mark77, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 77), (blockIndex 118), ByShape.mark77, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 77), (blockIndex 119), ByShape.mark77, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 77), (blockIndex 120), ByShape.mark77, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 77), (blockIndex 121), ByShape.mark77, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 77), (blockIndex 122), ByShape.mark77, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 77), (blockIndex 123), ByShape.mark77, ByShape.mark123, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 77), (blockIndex 124), ByShape.mark77, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32908,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 125), ByShape.mark77, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 126), ByShape.mark77, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14848
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14880


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 127), ByShape.mark77, ByShape.mark127, ByShape.template151, [
      (EN.Certificate.SharedKeys.v32919,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
      (EN.Certificate.SharedKeys.v39535,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 128), ByShape.mark77, ByShape.mark128, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 129), ByShape.mark77, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 130), ByShape.mark77, ByShape.mark130, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 131), ByShape.mark77, ByShape.mark131, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 132), ByShape.mark77, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 133), ByShape.mark77, ByShape.mark133, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 134), ByShape.mark77, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 135), ByShape.mark77, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 136), ByShape.mark77, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 137), ByShape.mark77, ByShape.mark137, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 138), ByShape.mark77, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 77), (blockIndex 139), ByShape.mark77, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 140), ByShape.mark77, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 141), ByShape.mark77, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v40001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 77), (blockIndex 142), ByShape.mark77, ByShape.mark142, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 143), ByShape.mark77, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 144), ByShape.mark77, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 145), ByShape.mark77, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 146), ByShape.mark77, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 147), ByShape.mark77, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 148), ByShape.mark77, ByShape.mark148, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 149), ByShape.mark77, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 150), ByShape.mark77, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 151), ByShape.mark77, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 77), (blockIndex 152), ByShape.mark77, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 153), ByShape.mark77, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 77), (blockIndex 154), ByShape.mark77, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 155), ByShape.mark77, ByShape.mark155, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 77), (blockIndex 156), ByShape.mark77, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 157), ByShape.mark77, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 77), (blockIndex 158), ByShape.mark77, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14880
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14912


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 159), ByShape.mark77, ByShape.mark159, ByShape.template155, [
      (EN.Certificate.SharedKeys.v28170,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
      (EN.Certificate.SharedKeys.v37105,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 77), (blockIndex 160), ByShape.mark77, ByShape.mark160, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 161), ByShape.mark77, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 77), (blockIndex 162), ByShape.mark77, ByShape.mark162, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 77), (blockIndex 163), ByShape.mark77, ByShape.mark163, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 77), (blockIndex 164), ByShape.mark77, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 77), (blockIndex 165), ByShape.mark77, ByShape.mark165, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 77), (blockIndex 166), ByShape.mark77, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 77), (blockIndex 167), ByShape.mark77, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 77), (blockIndex 168), ByShape.mark77, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 77), (blockIndex 169), ByShape.mark77, ByShape.mark169, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 77), (blockIndex 170), ByShape.mark77, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 77), (blockIndex 171), ByShape.mark77, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 77), (blockIndex 172), ByShape.mark77, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 77), (blockIndex 173), ByShape.mark77, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 77), (blockIndex 174), ByShape.mark77, ByShape.mark174, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 77), (blockIndex 175), ByShape.mark77, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 77), (blockIndex 176), ByShape.mark77, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 77), (blockIndex 177), ByShape.mark77, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 77), (blockIndex 178), ByShape.mark77, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32756,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 77), (blockIndex 179), ByShape.mark77, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 77), (blockIndex 180), ByShape.mark77, ByShape.mark180, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 77), (blockIndex 181), ByShape.mark77, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 182), ByShape.mark77, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 183), ByShape.mark77, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 184), ByShape.mark77, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 185), ByShape.mark77, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 186), ByShape.mark77, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 187), ByShape.mark77, ByShape.mark187, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 188), ByShape.mark77, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 189), ByShape.mark77, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v33004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 77), (blockIndex 190), ByShape.mark77, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14912
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14944


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 191), ByShape.mark77, ByShape.mark191, ByShape.template159, [
      (EN.Certificate.SharedKeys.v29364,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v37609,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 77), (blockIndex 192), ByShape.mark77, ByShape.mark192, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 77), (blockIndex 193), ByShape.mark77, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 77), (blockIndex 194), ByShape.mark77, ByShape.mark194, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 77), (blockIndex 195), ByShape.mark77, ByShape.mark195, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 77), (blockIndex 196), ByShape.mark77, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 77), (blockIndex 197), ByShape.mark77, ByShape.mark197, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 77), (blockIndex 198), ByShape.mark77, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 77), (blockIndex 199), ByShape.mark77, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 77), (blockIndex 200), ByShape.mark77, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 77), (blockIndex 201), ByShape.mark77, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 77), (blockIndex 202), ByShape.mark77, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 77), (blockIndex 203), ByShape.mark77, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 77), (blockIndex 204), ByShape.mark77, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 77), (blockIndex 205), ByShape.mark77, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 77), (blockIndex 206), ByShape.mark77, ByShape.mark206, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove910)]⟩,
     ⟨(blockIndex 77), (blockIndex 207), ByShape.mark77, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 208), ByShape.mark77, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 209), ByShape.mark77, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 210), ByShape.mark77, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 211), ByShape.mark77, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 212), ByShape.mark77, ByShape.mark212, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 213), ByShape.mark77, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 214), ByShape.mark77, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 215), ByShape.mark77, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v40073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 77), (blockIndex 216), ByShape.mark77, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 77), (blockIndex 217), ByShape.mark77, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 77), (blockIndex 218), ByShape.mark77, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 77), (blockIndex 219), ByShape.mark77, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 77), (blockIndex 220), ByShape.mark77, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 77), (blockIndex 221), ByShape.mark77, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 77), (blockIndex 222), ByShape.mark77, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14944
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives14976


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 223), ByShape.mark77, ByShape.mark223, ByShape.template165, [
      (EN.Certificate.SharedKeys.v34266,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
      (EN.Certificate.SharedKeys.v40248,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 77), (blockIndex 224), ByShape.mark77, ByShape.mark224, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 77), (blockIndex 225), ByShape.mark77, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 77), (blockIndex 226), ByShape.mark77, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 77), (blockIndex 227), ByShape.mark77, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 77), (blockIndex 228), ByShape.mark77, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 77), (blockIndex 229), ByShape.mark77, ByShape.mark229, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 77), (blockIndex 230), ByShape.mark77, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 77), (blockIndex 231), ByShape.mark77, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 77), (blockIndex 232), ByShape.mark77, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 77), (blockIndex 233), ByShape.mark77, ByShape.mark233, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove999)]⟩,
     ⟨(blockIndex 77), (blockIndex 234), ByShape.mark77, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 235), ByShape.mark77, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 236), ByShape.mark77, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 237), ByShape.mark77, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 238), ByShape.mark77, ByShape.mark238, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 239), ByShape.mark77, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 240), ByShape.mark77, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 241), ByShape.mark77, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 242), ByShape.mark77, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 243), ByShape.mark77, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 77), (blockIndex 244), ByShape.mark77, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 77), (blockIndex 245), ByShape.mark77, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 77), (blockIndex 246), ByShape.mark77, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 77), (blockIndex 247), ByShape.mark77, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 77), (blockIndex 248), ByShape.mark77, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 77), (blockIndex 249), ByShape.mark77, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 77), (blockIndex 250), ByShape.mark77, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 77), (blockIndex 251), ByShape.mark77, ByShape.mark251, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1015)]⟩,
     ⟨(blockIndex 77), (blockIndex 252), ByShape.mark77, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 253), ByShape.mark77, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 254), ByShape.mark77, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives14976
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15008


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 255), ByShape.mark77, ByShape.mark255, ByShape.template169, [
      (EN.Certificate.SharedKeys.v41288,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
      (EN.Certificate.SharedKeys.v42397,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 256), ByShape.mark77, ByShape.mark256, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 257), ByShape.mark77, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 258), ByShape.mark77, ByShape.mark258, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 77), (blockIndex 259), ByShape.mark77, ByShape.mark259, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 77), (blockIndex 260), ByShape.mark77, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 77), (blockIndex 261), ByShape.mark77, ByShape.mark261, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1018)]⟩,
     ⟨(blockIndex 77), (blockIndex 262), ByShape.mark77, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 77), (blockIndex 263), ByShape.mark77, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 77), (blockIndex 264), ByShape.mark77, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 77), (blockIndex 265), ByShape.mark77, ByShape.mark265, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 77), (blockIndex 266), ByShape.mark77, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 77), (blockIndex 267), ByShape.mark77, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 77), (blockIndex 268), ByShape.mark77, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 77), (blockIndex 269), ByShape.mark77, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 77), (blockIndex 270), ByShape.mark77, ByShape.mark270, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1048)]⟩,
     ⟨(blockIndex 77), (blockIndex 271), ByShape.mark77, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 77), (blockIndex 272), ByShape.mark77, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 77), (blockIndex 273), ByShape.mark77, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 77), (blockIndex 274), ByShape.mark77, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 77), (blockIndex 275), ByShape.mark77, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 77), (blockIndex 276), ByShape.mark77, ByShape.mark276, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 77), (blockIndex 277), ByShape.mark77, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 77), (blockIndex 278), ByShape.mark77, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 77), (blockIndex 279), ByShape.mark77, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 77), (blockIndex 280), ByShape.mark77, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v42549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1052)]⟩,
     ⟨(blockIndex 77), (blockIndex 281), ByShape.mark77, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 282), ByShape.mark77, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 283), ByShape.mark77, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 284), ByShape.mark77, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 285), ByShape.mark77, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 286), ByShape.mark77, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15008
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1504


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 293), ByShape.mark7, ByShape.mark293, ByShape.template192, [
      (EN.Certificate.SharedKeys.v27132,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
      (EN.Certificate.SharedKeys.v30210,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 294), ByShape.mark7, ByShape.mark294, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 295), ByShape.mark7, ByShape.mark295, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 296), ByShape.mark7, ByShape.mark296, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 297), ByShape.mark7, ByShape.mark297, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 298), ByShape.mark7, ByShape.mark298, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 299), ByShape.mark7, ByShape.mark299, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 300), ByShape.mark7, ByShape.mark300, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 7), (blockIndex 301), ByShape.mark7, ByShape.mark301, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 8), (blockIndex 8), ByShape.mark8, ByShape.mark8, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 9), ByShape.mark8, ByShape.mark9, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 10), ByShape.mark8, ByShape.mark10, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 11), ByShape.mark8, ByShape.mark11, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 12), ByShape.mark8, ByShape.mark12, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 13), ByShape.mark8, ByShape.mark13, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 8), (blockIndex 14), ByShape.mark8, ByShape.mark14, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 15), ByShape.mark8, ByShape.mark15, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 16), ByShape.mark8, ByShape.mark16, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 17), ByShape.mark8, ByShape.mark17, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 18), ByShape.mark8, ByShape.mark18, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 8), (blockIndex 19), ByShape.mark8, ByShape.mark19, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 20), ByShape.mark8, ByShape.mark20, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 21), ByShape.mark8, ByShape.mark21, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 22), ByShape.mark8, ByShape.mark22, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 23), ByShape.mark8, ByShape.mark23, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 24), ByShape.mark8, ByShape.mark24, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 25), ByShape.mark8, ByShape.mark25, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 26), ByShape.mark8, ByShape.mark26, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 27), ByShape.mark8, ByShape.mark27, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 28), ByShape.mark8, ByShape.mark28, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 29), ByShape.mark8, ByShape.mark29, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 30), ByShape.mark8, ByShape.mark30, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1504
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15040


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 287), ByShape.mark77, ByShape.mark287, ByShape.template172, [
      (EN.Certificate.SharedKeys.v41970,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
      (EN.Certificate.SharedKeys.v42663,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 288), ByShape.mark77, ByShape.mark288, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 289), ByShape.mark77, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 290), ByShape.mark77, ByShape.mark290, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 77), (blockIndex 291), ByShape.mark77, ByShape.mark291, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 292), ByShape.mark77, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 293), ByShape.mark77, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 294), ByShape.mark77, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 295), ByShape.mark77, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 296), ByShape.mark77, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 297), ByShape.mark77, ByShape.mark297, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 298), ByShape.mark77, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 299), ByShape.mark77, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 300), ByShape.mark77, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 77), (blockIndex 301), ByShape.mark77, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v42028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v42738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 80), (blockIndex 84), ByShape.mark80, ByShape.mark84, ByShape.template193, [
       (EN.Certificate.SharedKeys.v02667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 80), (blockIndex 85), ByShape.mark80, ByShape.mark85, ByShape.template194, [
       (EN.Certificate.SharedKeys.v06248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 80), (blockIndex 86), ByShape.mark80, ByShape.mark86, ByShape.template193, [
       (EN.Certificate.SharedKeys.v02680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 80), (blockIndex 87), ByShape.mark80, ByShape.mark87, ByShape.template194, [
       (EN.Certificate.SharedKeys.v06241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 81), (blockIndex 84), ByShape.mark81, ByShape.mark84, ByShape.template195, [
       (EN.Certificate.SharedKeys.v06248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 81), (blockIndex 85), ByShape.mark81, ByShape.mark85, ByShape.template196, [
       (EN.Certificate.SharedKeys.v16555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 81), (blockIndex 86), ByShape.mark81, ByShape.mark86, ByShape.template195, [
       (EN.Certificate.SharedKeys.v06241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 81), (blockIndex 87), ByShape.mark81, ByShape.mark87, ByShape.template196, [
       (EN.Certificate.SharedKeys.v16554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 82), (blockIndex 84), ByShape.mark82, ByShape.mark84, ByShape.template193, [
       (EN.Certificate.SharedKeys.v02684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 82), (blockIndex 85), ByShape.mark82, ByShape.mark85, ByShape.template194, [
       (EN.Certificate.SharedKeys.v06395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 82), (blockIndex 86), ByShape.mark82, ByShape.mark86, ByShape.template193, [
       (EN.Certificate.SharedKeys.v02743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 82), (blockIndex 87), ByShape.mark82, ByShape.mark87, ByShape.template194, [
       (EN.Certificate.SharedKeys.v06381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 83), (blockIndex 84), ByShape.mark83, ByShape.mark84, ByShape.template195, [
       (EN.Certificate.SharedKeys.v06395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 83), (blockIndex 85), ByShape.mark83, ByShape.mark85, ByShape.template196, [
       (EN.Certificate.SharedKeys.v16577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 83), (blockIndex 86), ByShape.mark83, ByShape.mark86, ByShape.template195, [
       (EN.Certificate.SharedKeys.v06381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 83), (blockIndex 87), ByShape.mark83, ByShape.mark87, ByShape.template196, [
       (EN.Certificate.SharedKeys.v16575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 91), (blockIndex 99), ByShape.mark91, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15040
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15072


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 91), (blockIndex 100), ByShape.mark91, ByShape.mark100, ByShape.template197, [
      (EN.Certificate.SharedKeys.v20417,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
      (EN.Certificate.SharedKeys.v29207,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 91), (blockIndex 101), ByShape.mark91, ByShape.mark101, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 91), (blockIndex 102), ByShape.mark91, ByShape.mark102, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 91), (blockIndex 103), ByShape.mark91, ByShape.mark103, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 91), (blockIndex 104), ByShape.mark91, ByShape.mark104, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v29204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 91), (blockIndex 105), ByShape.mark91, ByShape.mark105, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 91), (blockIndex 106), ByShape.mark91, ByShape.mark106, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v29209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 92), (blockIndex 95), ByShape.mark92, ByShape.mark95, ByShape.template198, [
       (EN.Certificate.SharedKeys.v20172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v31661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 92), (blockIndex 96), ByShape.mark92, ByShape.mark96, ByShape.template198, [
       (EN.Certificate.SharedKeys.v20173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v31668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 92), (blockIndex 99), ByShape.mark92, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 92), (blockIndex 100), ByShape.mark92, ByShape.mark100, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 92), (blockIndex 101), ByShape.mark92, ByShape.mark101, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 92), (blockIndex 102), ByShape.mark92, ByShape.mark102, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 92), (blockIndex 103), ByShape.mark92, ByShape.mark103, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 92), (blockIndex 104), ByShape.mark92, ByShape.mark104, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v29217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 92), (blockIndex 105), ByShape.mark92, ByShape.mark105, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 92), (blockIndex 106), ByShape.mark92, ByShape.mark106, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v29243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 93), (blockIndex 95), ByShape.mark93, ByShape.mark95, ByShape.template198, [
       (EN.Certificate.SharedKeys.v20185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v31663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 93), (blockIndex 96), ByShape.mark93, ByShape.mark96, ByShape.template198, [
       (EN.Certificate.SharedKeys.v20186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v31670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 93), (blockIndex 99), ByShape.mark93, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 93), (blockIndex 100), ByShape.mark93, ByShape.mark100, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 93), (blockIndex 101), ByShape.mark93, ByShape.mark101, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 93), (blockIndex 102), ByShape.mark93, ByShape.mark102, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 93), (blockIndex 103), ByShape.mark93, ByShape.mark103, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 93), (blockIndex 104), ByShape.mark93, ByShape.mark104, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 93), (blockIndex 105), ByShape.mark93, ByShape.mark105, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 93), (blockIndex 106), ByShape.mark93, ByShape.mark106, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v29257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 94), (blockIndex 95), ByShape.mark94, ByShape.mark95, ByShape.template198, [
       (EN.Certificate.SharedKeys.v20192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v31662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 94), (blockIndex 96), ByShape.mark94, ByShape.mark96, ByShape.template198, [
       (EN.Certificate.SharedKeys.v20193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove801)]⟩,
     ⟨(blockIndex 94), (blockIndex 99), ByShape.mark94, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 94), (blockIndex 100), ByShape.mark94, ByShape.mark100, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 94), (blockIndex 101), ByShape.mark94, ByShape.mark101, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15072
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15104


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 94), (blockIndex 102), ByShape.mark94, ByShape.mark102, ByShape.template197, [
      (EN.Certificate.SharedKeys.v20432,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
      (EN.Certificate.SharedKeys.v29238,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 94), (blockIndex 103), ByShape.mark94, ByShape.mark103, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 94), (blockIndex 104), ByShape.mark94, ByShape.mark104, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v29221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 94), (blockIndex 105), ByShape.mark94, ByShape.mark105, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 94), (blockIndex 106), ByShape.mark94, ByShape.mark106, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v29256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 95), (blockIndex 99), ByShape.mark95, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 95), (blockIndex 100), ByShape.mark95, ByShape.mark100, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 95), (blockIndex 101), ByShape.mark95, ByShape.mark101, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 95), (blockIndex 102), ByShape.mark95, ByShape.mark102, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 95), (blockIndex 103), ByShape.mark95, ByShape.mark103, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 95), (blockIndex 104), ByShape.mark95, ByShape.mark104, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 95), (blockIndex 105), ByShape.mark95, ByShape.mark105, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 95), (blockIndex 106), ByShape.mark95, ByShape.mark106, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 96), (blockIndex 99), ByShape.mark96, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 96), (blockIndex 100), ByShape.mark96, ByShape.mark100, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 96), (blockIndex 101), ByShape.mark96, ByShape.mark101, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 96), (blockIndex 102), ByShape.mark96, ByShape.mark102, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 96), (blockIndex 103), ByShape.mark96, ByShape.mark103, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 96), (blockIndex 104), ByShape.mark96, ByShape.mark104, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 96), (blockIndex 105), ByShape.mark96, ByShape.mark105, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 96), (blockIndex 106), ByShape.mark96, ByShape.mark106, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 97), (blockIndex 99), ByShape.mark97, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 97), (blockIndex 100), ByShape.mark97, ByShape.mark100, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 97), (blockIndex 101), ByShape.mark97, ByShape.mark101, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 97), (blockIndex 102), ByShape.mark97, ByShape.mark102, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 97), (blockIndex 103), ByShape.mark97, ByShape.mark103, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 97), (blockIndex 104), ByShape.mark97, ByShape.mark104, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v29220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 97), (blockIndex 105), ByShape.mark97, ByShape.mark105, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 97), (blockIndex 106), ByShape.mark97, ByShape.mark106, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 98), (blockIndex 99), ByShape.mark98, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 98), (blockIndex 100), ByShape.mark98, ByShape.mark100, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 98), (blockIndex 101), ByShape.mark98, ByShape.mark101, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15104
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15136


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 98), (blockIndex 102), ByShape.mark98, ByShape.mark102, ByShape.template197, [
      (EN.Certificate.SharedKeys.v20425,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
      (EN.Certificate.SharedKeys.v29235,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 98), (blockIndex 103), ByShape.mark98, ByShape.mark103, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v29227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 98), (blockIndex 104), ByShape.mark98, ByShape.mark104, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v29218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 98), (blockIndex 105), ByShape.mark98, ByShape.mark105, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v29250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 98), (blockIndex 106), ByShape.mark98, ByShape.mark106, ByShape.template197, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v29249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove802)]⟩,
     ⟨(blockIndex 100), (blockIndex 102), ByShape.mark100, ByShape.mark102, ByShape.template199,
       [(EN.Certificate.SharedKeys.v17581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v25507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 100), (blockIndex 103), ByShape.mark100, ByShape.mark103, ByShape.template199,
       [(EN.Certificate.SharedKeys.v17576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v25501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 100), (blockIndex 104), ByShape.mark100, ByShape.mark104, ByShape.template199,
       [(EN.Certificate.SharedKeys.v17581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 101), (blockIndex 102), ByShape.mark101, ByShape.mark102, ByShape.template199,
       [(EN.Certificate.SharedKeys.v17584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 101), (blockIndex 103), ByShape.mark101, ByShape.mark103, ByShape.template199,
       [(EN.Certificate.SharedKeys.v17578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 101), (blockIndex 104), ByShape.mark101, ByShape.mark104, ByShape.template199,
       [(EN.Certificate.SharedKeys.v17584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 108), (blockIndex 111), ByShape.mark108, ByShape.mark111, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v31953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 108), (blockIndex 112), ByShape.mark108, ByShape.mark112, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v31960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 108), (blockIndex 113), ByShape.mark108, ByShape.mark113, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v31943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 109), (blockIndex 111), ByShape.mark109, ByShape.mark111, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v31955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 109), (blockIndex 112), ByShape.mark109, ByShape.mark112, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v31962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 109), (blockIndex 113), ByShape.mark109, ByShape.mark113, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v31946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 110), (blockIndex 111), ByShape.mark110, ByShape.mark111, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v31954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 110), (blockIndex 112), ByShape.mark110, ByShape.mark112, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v31961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 110), (blockIndex 113), ByShape.mark110, ByShape.mark113, ByShape.template200,
       [(EN.Certificate.SharedKeys.v21315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v31945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 116), (blockIndex 116), ByShape.mark116, ByShape.mark116, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v43834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 116), (blockIndex 117), ByShape.mark116, ByShape.mark117, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v43835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 116), (blockIndex 118), ByShape.mark116, ByShape.mark118, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v43836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 116), (blockIndex 121), ByShape.mark116, ByShape.mark121, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v43837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 116), (blockIndex 122), ByShape.mark116, ByShape.mark122, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v43838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 116), (blockIndex 124), ByShape.mark116, ByShape.mark124, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 125), ByShape.mark116, ByShape.mark125, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 126), ByShape.mark116, ByShape.mark126, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 127), ByShape.mark116, ByShape.mark127, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 116), (blockIndex 128), ByShape.mark116, ByShape.mark128, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 129), ByShape.mark116, ByShape.mark129, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 130), ByShape.mark116, ByShape.mark130, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15136
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15168


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 131), ByShape.mark116, ByShape.mark131, ByShape.template202,
      [(EN.Certificate.SharedKeys.v32668,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
      (EN.Certificate.SharedKeys.v43926,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 116), (blockIndex 132), ByShape.mark116, ByShape.mark132, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 142), ByShape.mark116, ByShape.mark142, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 116), (blockIndex 143), ByShape.mark116, ByShape.mark143, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 116), (blockIndex 144), ByShape.mark116, ByShape.mark144, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 116), (blockIndex 145), ByShape.mark116, ByShape.mark145, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 116), (blockIndex 149), ByShape.mark116, ByShape.mark149, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 116), (blockIndex 150), ByShape.mark116, ByShape.mark150, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 116), (blockIndex 152), ByShape.mark116, ByShape.mark152, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 116), (blockIndex 153), ByShape.mark116, ByShape.mark153, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25864,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v37220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 116), (blockIndex 154), ByShape.mark116, ByShape.mark154, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 116), (blockIndex 155), ByShape.mark116, ByShape.mark155, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v37221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 116), (blockIndex 156), ByShape.mark116, ByShape.mark156, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 116), (blockIndex 157), ByShape.mark116, ByShape.mark157, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v37214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 116), (blockIndex 162), ByShape.mark116, ByShape.mark162, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 116), (blockIndex 163), ByShape.mark116, ByShape.mark163, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v37222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 116), (blockIndex 164), ByShape.mark116, ByShape.mark164, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v37219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 116), (blockIndex 165), ByShape.mark116, ByShape.mark165, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 116), (blockIndex 166), ByShape.mark116, ByShape.mark166, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 116), (blockIndex 167), ByShape.mark116, ByShape.mark167, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 116), (blockIndex 168), ByShape.mark116, ByShape.mark168, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 116), (blockIndex 169), ByShape.mark116, ByShape.mark169, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 116), (blockIndex 170), ByShape.mark116, ByShape.mark170, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 116), (blockIndex 171), ByShape.mark116, ByShape.mark171, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 116), (blockIndex 172), ByShape.mark116, ByShape.mark172, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 116), (blockIndex 181), ByShape.mark116, ByShape.mark181, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v45108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 116), (blockIndex 182), ByShape.mark116, ByShape.mark182, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v45110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 116), (blockIndex 183), ByShape.mark116, ByShape.mark183, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v45111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 116), (blockIndex 184), ByShape.mark116, ByShape.mark184, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove338),
       (EN.Certificate.SharedKeys.v45109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 116), (blockIndex 188), ByShape.mark116, ByShape.mark188, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v45115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 116), (blockIndex 189), ByShape.mark116, ByShape.mark189, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v45113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 116), (blockIndex 190), ByShape.mark116, ByShape.mark190, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15168
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15200


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 191), ByShape.mark116, ByShape.mark191, ByShape.template208,
      [(EN.Certificate.SharedKeys.v28584,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
      (EN.Certificate.SharedKeys.v40981,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 116), (blockIndex 192), ByShape.mark116, ByShape.mark192, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 116), (blockIndex 193), ByShape.mark116, ByShape.mark193, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 116), (blockIndex 194), ByShape.mark116, ByShape.mark194, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 116), (blockIndex 195), ByShape.mark116, ByShape.mark195, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 116), (blockIndex 196), ByShape.mark116, ByShape.mark196, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 116), (blockIndex 197), ByShape.mark116, ByShape.mark197, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 116), (blockIndex 198), ByShape.mark116, ByShape.mark198, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 116), (blockIndex 199), ByShape.mark116, ByShape.mark199, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 116), (blockIndex 200), ByShape.mark116, ByShape.mark200, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 116), (blockIndex 201), ByShape.mark116, ByShape.mark201, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 116), (blockIndex 202), ByShape.mark116, ByShape.mark202, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 116), (blockIndex 203), ByShape.mark116, ByShape.mark203, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 116), (blockIndex 204), ByShape.mark116, ByShape.mark204, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 116), (blockIndex 205), ByShape.mark116, ByShape.mark205, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove354),
       (EN.Certificate.SharedKeys.v41563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 116), (blockIndex 206), ByShape.mark116, ByShape.mark206, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 116), (blockIndex 207), ByShape.mark116, ByShape.mark207, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 116), (blockIndex 208), ByShape.mark116, ByShape.mark208, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 116), (blockIndex 209), ByShape.mark116, ByShape.mark209, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 116), (blockIndex 210), ByShape.mark116, ByShape.mark210, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 116), (blockIndex 211), ByShape.mark116, ByShape.mark211, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 116), (blockIndex 212), ByShape.mark116, ByShape.mark212, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 116), (blockIndex 213), ByShape.mark116, ByShape.mark213, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 116), (blockIndex 214), ByShape.mark116, ByShape.mark214, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 116), (blockIndex 215), ByShape.mark116, ByShape.mark215, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 116), (blockIndex 216), ByShape.mark116, ByShape.mark216, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 217), ByShape.mark116, ByShape.mark217, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 218), ByShape.mark116, ByShape.mark218, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 219), ByShape.mark116, ByShape.mark219, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 220), ByShape.mark116, ByShape.mark220, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 221), ByShape.mark116, ByShape.mark221, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 222), ByShape.mark116, ByShape.mark222, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15200
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15232


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 223), ByShape.mark116, ByShape.mark223, ByShape.template211,
      [(EN.Certificate.SharedKeys.v43926,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
      (EN.Certificate.SharedKeys.v45231,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 224), ByShape.mark116, ByShape.mark224, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove367),
       (EN.Certificate.SharedKeys.v45199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 225), ByShape.mark116, ByShape.mark225, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 116), (blockIndex 262), ByShape.mark116, ByShape.mark262, ByShape.template212,
       [(EN.Certificate.SharedKeys.v33373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v45126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1092)]⟩,
     ⟨(blockIndex 116), (blockIndex 263), ByShape.mark116, ByShape.mark263, ByShape.template212,
       [(EN.Certificate.SharedKeys.v33352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove461),
       (EN.Certificate.SharedKeys.v45121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1096)]⟩,
     ⟨(blockIndex 116), (blockIndex 264), ByShape.mark116, ByShape.mark264, ByShape.template212,
       [(EN.Certificate.SharedKeys.v33370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v45127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1093)]⟩,
     ⟨(blockIndex 116), (blockIndex 267), ByShape.mark116, ByShape.mark267, ByShape.template212,
       [(EN.Certificate.SharedKeys.v33342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v45115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 116), (blockIndex 268), ByShape.mark116, ByShape.mark268, ByShape.template212,
       [(EN.Certificate.SharedKeys.v33360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v45114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1092)]⟩,
     ⟨(blockIndex 116), (blockIndex 270), ByShape.mark116, ByShape.mark270, ByShape.template212,
       [(EN.Certificate.SharedKeys.v33372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove460),
       (EN.Certificate.SharedKeys.v45120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1092)]⟩,
     ⟨(blockIndex 116), (blockIndex 271), ByShape.mark116, ByShape.mark271, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 272), ByShape.mark116, ByShape.mark272, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 273), ByShape.mark116, ByShape.mark273, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 274), ByShape.mark116, ByShape.mark274, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 275), ByShape.mark116, ByShape.mark275, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 276), ByShape.mark116, ByShape.mark276, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 277), ByShape.mark116, ByShape.mark277, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 278), ByShape.mark116, ByShape.mark278, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 279), ByShape.mark116, ByShape.mark279, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 280), ByShape.mark116, ByShape.mark280, ByShape.template213,
       [(EN.Certificate.SharedKeys.v39262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove463),
       (EN.Certificate.SharedKeys.v45214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 116), (blockIndex 291), ByShape.mark116, ByShape.mark291, ByShape.template214,
       [(EN.Certificate.SharedKeys.v44225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v45283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 116), (blockIndex 292), ByShape.mark116, ByShape.mark292, ByShape.template214,
       [(EN.Certificate.SharedKeys.v44205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove475),
       (EN.Certificate.SharedKeys.v45284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 116), (blockIndex 293), ByShape.mark116, ByShape.mark293, ByShape.template214,
       [(EN.Certificate.SharedKeys.v44226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v45285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 116), (blockIndex 294), ByShape.mark116, ByShape.mark294, ByShape.template214,
       [(EN.Certificate.SharedKeys.v44219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v45268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 116), (blockIndex 298), ByShape.mark116, ByShape.mark298, ByShape.template214,
       [(EN.Certificate.SharedKeys.v44184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v45286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 116), (blockIndex 299), ByShape.mark116, ByShape.mark299, ByShape.template214,
       [(EN.Certificate.SharedKeys.v44195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v45273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1113)]⟩,
     ⟨(blockIndex 116), (blockIndex 301), ByShape.mark116, ByShape.mark301, ByShape.template214,
       [(EN.Certificate.SharedKeys.v44223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove474),
       (EN.Certificate.SharedKeys.v45281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1113)]⟩,
     ⟨(blockIndex 117), (blockIndex 117), ByShape.mark117, ByShape.mark117, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v43840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 117), (blockIndex 118), ByShape.mark117, ByShape.mark118, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v43841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 117), (blockIndex 119), ByShape.mark117, ByShape.mark119, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v43842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 117), (blockIndex 120), ByShape.mark117, ByShape.mark120, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v43843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 117), (blockIndex 121), ByShape.mark117, ByShape.mark121, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove226),
       (EN.Certificate.SharedKeys.v43844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 117), (blockIndex 122), ByShape.mark117, ByShape.mark122, ByShape.template201,
       [(EN.Certificate.SharedKeys.v23674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v43845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove808)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15232
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15264


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 123), ByShape.mark117, ByShape.mark123, ByShape.template201,
      [(EN.Certificate.SharedKeys.v23672,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove227),
      (EN.Certificate.SharedKeys.v43846,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 117), (blockIndex 124), ByShape.mark117, ByShape.mark124, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 125), ByShape.mark117, ByShape.mark125, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 126), ByShape.mark117, ByShape.mark126, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 127), ByShape.mark117, ByShape.mark127, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 128), ByShape.mark117, ByShape.mark128, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 129), ByShape.mark117, ByShape.mark129, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 130), ByShape.mark117, ByShape.mark130, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 131), ByShape.mark117, ByShape.mark131, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 132), ByShape.mark117, ByShape.mark132, ByShape.template202,
       [(EN.Certificate.SharedKeys.v32681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove228),
       (EN.Certificate.SharedKeys.v43938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 117), (blockIndex 133), ByShape.mark117, ByShape.mark133, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 117), (blockIndex 134), ByShape.mark117, ByShape.mark134, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 117), (blockIndex 135), ByShape.mark117, ByShape.mark135, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 117), (blockIndex 136), ByShape.mark117, ByShape.mark136, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 117), (blockIndex 137), ByShape.mark117, ByShape.mark137, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 117), (blockIndex 138), ByShape.mark117, ByShape.mark138, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 117), (blockIndex 139), ByShape.mark117, ByShape.mark139, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 117), (blockIndex 140), ByShape.mark117, ByShape.mark140, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 117), (blockIndex 141), ByShape.mark117, ByShape.mark141, ByShape.template215,
       [(EN.Certificate.SharedKeys.v32654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v43950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove819)]⟩,
     ⟨(blockIndex 117), (blockIndex 142), ByShape.mark117, ByShape.mark142, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 143), ByShape.mark117, ByShape.mark143, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 144), ByShape.mark117, ByShape.mark144, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 145), ByShape.mark117, ByShape.mark145, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 146), ByShape.mark117, ByShape.mark146, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 147), ByShape.mark117, ByShape.mark147, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 148), ByShape.mark117, ByShape.mark148, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v44190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove829)]⟩,
     ⟨(blockIndex 117), (blockIndex 149), ByShape.mark117, ByShape.mark149, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v44205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 150), ByShape.mark117, ByShape.mark150, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v44202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 151), ByShape.mark117, ByShape.mark151, ByShape.template203,
       [(EN.Certificate.SharedKeys.v38730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v44203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 117), (blockIndex 152), ByShape.mark117, ByShape.mark152, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 117), (blockIndex 153), ByShape.mark117, ByShape.mark153, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v37221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 117), (blockIndex 154), ByShape.mark117, ByShape.mark154, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15264
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15296


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 155), ByShape.mark117, ByShape.mark155, ByShape.template205,
      [(EN.Certificate.SharedKeys.v25856,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove325),
      (EN.Certificate.SharedKeys.v37223,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 117), (blockIndex 156), ByShape.mark117, ByShape.mark156, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 117), (blockIndex 157), ByShape.mark117, ByShape.mark157, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v37213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove924)]⟩,
     ⟨(blockIndex 117), (blockIndex 158), ByShape.mark117, ByShape.mark158, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 117), (blockIndex 159), ByShape.mark117, ByShape.mark159, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25858,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v37224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove923)]⟩,
     ⟨(blockIndex 117), (blockIndex 160), ByShape.mark117, ByShape.mark160, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 117), (blockIndex 161), ByShape.mark117, ByShape.mark161, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v37212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 117), (blockIndex 162), ByShape.mark117, ByShape.mark162, ByShape.template204,
       [(EN.Certificate.SharedKeys.v12523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 117), (blockIndex 163), ByShape.mark117, ByShape.mark163, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v37221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 117), (blockIndex 164), ByShape.mark117, ByShape.mark164, ByShape.template205,
       [(EN.Certificate.SharedKeys.v25849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v37218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 117), (blockIndex 165), ByShape.mark117, ByShape.mark165, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 117), (blockIndex 166), ByShape.mark117, ByShape.mark166, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 117), (blockIndex 167), ByShape.mark117, ByShape.mark167, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 117), (blockIndex 168), ByShape.mark117, ByShape.mark168, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 117), (blockIndex 169), ByShape.mark117, ByShape.mark169, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 117), (blockIndex 170), ByShape.mark117, ByShape.mark170, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 117), (blockIndex 171), ByShape.mark117, ByShape.mark171, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 117), (blockIndex 172), ByShape.mark117, ByShape.mark172, ByShape.template206,
       [(EN.Certificate.SharedKeys.v32169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove328),
       (EN.Certificate.SharedKeys.v40975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 117), (blockIndex 173), ByShape.mark117, ByShape.mark173, ByShape.template216,
       [(EN.Certificate.SharedKeys.v32180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v40967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 117), (blockIndex 174), ByShape.mark117, ByShape.mark174, ByShape.template216,
       [(EN.Certificate.SharedKeys.v32207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v40980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 117), (blockIndex 175), ByShape.mark117, ByShape.mark175, ByShape.template216,
       [(EN.Certificate.SharedKeys.v32193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v40985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 117), (blockIndex 176), ByShape.mark117, ByShape.mark176, ByShape.template216,
       [(EN.Certificate.SharedKeys.v32172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v40973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 117), (blockIndex 177), ByShape.mark117, ByShape.mark177, ByShape.template216,
       [(EN.Certificate.SharedKeys.v32163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v40958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 117), (blockIndex 178), ByShape.mark117, ByShape.mark178, ByShape.template216,
       [(EN.Certificate.SharedKeys.v32187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v40965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 117), (blockIndex 179), ByShape.mark117, ByShape.mark179, ByShape.template216,
       [(EN.Certificate.SharedKeys.v32202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v40981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 117), (blockIndex 180), ByShape.mark117, ByShape.mark180, ByShape.template216,
       [(EN.Certificate.SharedKeys.v32198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove334),
       (EN.Certificate.SharedKeys.v40984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 117), (blockIndex 181), ByShape.mark117, ByShape.mark181, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v45110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 117), (blockIndex 182), ByShape.mark117, ByShape.mark182, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v45116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 117), (blockIndex 183), ByShape.mark117, ByShape.mark183, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v45117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 117), (blockIndex 184), ByShape.mark117, ByShape.mark184, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove340),
       (EN.Certificate.SharedKeys.v45110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 117), (blockIndex 185), ByShape.mark117, ByShape.mark185, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove337),
       (EN.Certificate.SharedKeys.v45118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 117), (blockIndex 186), ByShape.mark117, ByShape.mark186, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v45119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove938)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15296
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives15328


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 187), ByShape.mark117, ByShape.mark187, ByShape.template207,
      [(EN.Certificate.SharedKeys.v43845,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove340),
      (EN.Certificate.SharedKeys.v45112,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove942)]⟩,
     ⟨(blockIndex 117), (blockIndex 188), ByShape.mark117, ByShape.mark188, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v45121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 117), (blockIndex 189), ByShape.mark117, ByShape.mark189, ByShape.template207,
       [(EN.Certificate.SharedKeys.v43847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove339),
       (EN.Certificate.SharedKeys.v45119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 117), (blockIndex 190), ByShape.mark117, ByShape.mark190, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 117), (blockIndex 191), ByShape.mark117, ByShape.mark191, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 117), (blockIndex 192), ByShape.mark117, ByShape.mark192, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 117), (blockIndex 193), ByShape.mark117, ByShape.mark193, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 117), (blockIndex 194), ByShape.mark117, ByShape.mark194, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 117), (blockIndex 195), ByShape.mark117, ByShape.mark195, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 117), (blockIndex 196), ByShape.mark117, ByShape.mark196, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 117), (blockIndex 197), ByShape.mark117, ByShape.mark197, ByShape.template208,
       [(EN.Certificate.SharedKeys.v28579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove350),
       (EN.Certificate.SharedKeys.v40982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 117), (blockIndex 198), ByShape.mark117, ByShape.mark198, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 117), (blockIndex 199), ByShape.mark117, ByShape.mark199, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 117), (blockIndex 200), ByShape.mark117, ByShape.mark200, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 117), (blockIndex 201), ByShape.mark117, ByShape.mark201, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove354),
       (EN.Certificate.SharedKeys.v41560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 117), (blockIndex 202), ByShape.mark117, ByShape.mark202, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 117), (blockIndex 203), ByShape.mark117, ByShape.mark203, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 117), (blockIndex 204), ByShape.mark117, ByShape.mark204, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove353),
       (EN.Certificate.SharedKeys.v41570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 117), (blockIndex 205), ByShape.mark117, ByShape.mark205, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove354),
       (EN.Certificate.SharedKeys.v41562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove952)]⟩,
     ⟨(blockIndex 117), (blockIndex 206), ByShape.mark117, ByShape.mark206, ByShape.template209,
       [(EN.Certificate.SharedKeys.v35281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove354),
       (EN.Certificate.SharedKeys.v41580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove951)]⟩,
     ⟨(blockIndex 117), (blockIndex 207), ByShape.mark117, ByShape.mark207, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 117), (blockIndex 208), ByShape.mark117, ByShape.mark208, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 117), (blockIndex 209), ByShape.mark117, ByShape.mark209, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 117), (blockIndex 210), ByShape.mark117, ByShape.mark210, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 117), (blockIndex 211), ByShape.mark117, ByShape.mark211, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 117), (blockIndex 212), ByShape.mark117, ByShape.mark212, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove957)]⟩,
     ⟨(blockIndex 117), (blockIndex 213), ByShape.mark117, ByShape.mark213, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 117), (blockIndex 214), ByShape.mark117, ByShape.mark214, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 117), (blockIndex 215), ByShape.mark117, ByShape.mark215, ByShape.template210,
       [(EN.Certificate.SharedKeys.v38331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove361),
       (EN.Certificate.SharedKeys.v45143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove958)]⟩,
     ⟨(blockIndex 117), (blockIndex 216), ByShape.mark117, ByShape.mark216, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 117), (blockIndex 217), ByShape.mark117, ByShape.mark217, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩,
     ⟨(blockIndex 117), (blockIndex 218), ByShape.mark117, ByShape.mark218, ByShape.template211,
       [(EN.Certificate.SharedKeys.v43951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove366),
       (EN.Certificate.SharedKeys.v45235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove961)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives15328
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1536


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 31), ByShape.mark8, ByShape.mark31, ByShape.template40, [
      (EN.Certificate.SharedKeys.v05663,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 8), (blockIndex 32), ByShape.mark8, ByShape.mark32, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 8), (blockIndex 33), ByShape.mark8, ByShape.mark33, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 8), (blockIndex 34), ByShape.mark8, ByShape.mark34, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 8), (blockIndex 35), ByShape.mark8, ByShape.mark35, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 8), (blockIndex 36), ByShape.mark8, ByShape.mark36, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 8), (blockIndex 37), ByShape.mark8, ByShape.mark37, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 8), (blockIndex 38), ByShape.mark8, ByShape.mark38, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 8), (blockIndex 39), ByShape.mark8, ByShape.mark39, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 8), (blockIndex 40), ByShape.mark8, ByShape.mark40, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 41), ByShape.mark8, ByShape.mark41, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 42), ByShape.mark8, ByShape.mark42, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 43), ByShape.mark8, ByShape.mark43, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 44), ByShape.mark8, ByShape.mark44, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 45), ByShape.mark8, ByShape.mark45, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 46), ByShape.mark8, ByShape.mark46, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 8), (blockIndex 47), ByShape.mark8, ByShape.mark47, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 48), ByShape.mark8, ByShape.mark48, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 49), ByShape.mark8, ByShape.mark49, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 50), ByShape.mark8, ByShape.mark50, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 51), ByShape.mark8, ByShape.mark51, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 52), ByShape.mark8, ByShape.mark52, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 8), (blockIndex 53), ByShape.mark8, ByShape.mark53, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 54), ByShape.mark8, ByShape.mark54, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 55), ByShape.mark8, ByShape.mark55, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 56), ByShape.mark8, ByShape.mark56, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 57), ByShape.mark8, ByShape.mark57, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 58), ByShape.mark8, ByShape.mark58, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 59), ByShape.mark8, ByShape.mark59, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 60), ByShape.mark8, ByShape.mark60, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 8), (blockIndex 61), ByShape.mark8, ByShape.mark61, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 8), (blockIndex 62), ByShape.mark8, ByShape.mark62, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1536
end
end
end
